//! Compiler branch of run.mjs:844–942. Copyright 2026 The Omega Institute.
//! Apache-2.0. Translated from the-omega-institute/trureturing at
//! 22368a348c494f2659568ee1ad264788e1609cbf.
//! A host supplies the pinned command, JSON and file operations. The workflow
//! retains its separate publisher check. Paths below are relative to RUNNER_TEMP.
#[path = "plan/module_promotion.rs"]
pub mod module_promotion;
#[path = "plan/module_publication.rs"]
pub mod module_publication;

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Command errors preserve the observed status. The which result is trimmed,
/// as in planPublisher. JSON decoding provides the original args array and
/// checkout === true, or the saved plan's shard and lane counts.
pub trait PlanPublisher {
    fn which(&mut self, profile: &str) -> Result<String, i32>;
    fn module_request(&mut self, tool: &str, operation: &str) -> Result<(Vec<String>, bool), i32>;
    fn replay_compiler_plan(&mut self, tool: &str, kind: &str, max_buffer: usize) -> Result<Vec<u8>, i32>;
    fn parse(&mut self, bytes: &[u8]) -> Result<(usize, usize), i32>;
    fn write_file(&mut self, name: &str, data: &[u8]) -> Result<(), i32>;
    fn rename(&mut self, from: &str, to: &str) -> Result<(), i32>;
    fn plan_compiler_checkout(&mut self, tool: &str, kind: &str, actions_cache: &str) -> Result<(), i32>;
    fn plan(&mut self, args: &[String], actions_cache: &str) -> Result<(), i32>;
}

fn plan_publisher(resolved: Result<String, i32>) -> (result: Result<String, i32>)
    ensures result == match resolved {
        Err(code) => Err::<String, i32>(code),
        Ok(path) => if vstd::utf8::encode_utf8(path@).len() > 0 && vstd::utf8::encode_utf8(path@)[0] == 47 { Ok(path) } else { Err(1i32) },
    },
{
    let path = resolved?;
    if path.as_str().as_bytes().len() == 0 || path.as_str().as_bytes()[0] != b'/' {
        return Err(1);
    }
    Ok(path)
}

fn replay_compiler_plan(output: Result<Vec<u8>, i32>) -> (result: Result<Option<Vec<u8>>, i32>)
    ensures result == match output {
        Err(3) => Ok(None),
        Err(code) => Err(code),
        Ok(data) => if data@.len() > 134217728 { Err(1i32) } else { Ok(Some(data)) },
    },
{
    match output {
        Err(3) => Ok(None),
        Err(code) => Err(code),
        Ok(data) if data.len() > 128 * 1024 * 1024 => Err(1),
        Ok(data) => Ok(Some(data)),
    }
}

// Keep the original bytes, including whitespace and JSON field order.
fn single_lf(mut data: Vec<u8>) -> (out: Vec<u8>)
    requires data@.len() <= 134217728,
    ensures
        0 < out@.len() <= data@.len() + 1,
        out@.last() == 10,
        out@.drop_last() == data@.take(out@.len() - 1),
        out@.len() > 1 ==> out@[out@.len()-2] != 10 && out@[out@.len()-2] != 13,
        forall|i:int| out@.len() - 1 <= i < data@.len() ==>
            #[trigger] data@[i] == 10 || data@[i] == 13,
{
    let ghost input = data@;
    while data.len() > 0 && (data[data.len()-1] == 10 || data[data.len()-1] == 13)
        invariant
            data@.len() <= input.len() <= 134217728,
            data@ == input.take(data@.len() as int),
            forall|i:int| data@.len() <= i < input.len() ==>
                #[trigger] input[i] == 10 || input[i] == 13,
        decreases data@.len(),
    {
        data.pop();
        proof { vstd::assert_seqs_equal!(data@, input.take(data@.len() as int)); }
    }
    assert(data@.len() == 0 || (data@.last() != 10 && data@.last() != 13));
    data.push(10);
    proof { vstd::assert_seqs_equal!(data@.drop_last(), input.take(data@.len() - 1)); }
    data
}

/// A replay returns the logged counts. A successful cold plan returns None.
/// Only replay-compiler-plan has a nonfatal exit status of three.
pub fn run_module_cache<P: PlanPublisher>(
    io: &mut P, kind: &str,
) -> (result: Result<Option<(usize, usize)>, i32>)
    ensures
        kind@ != ""@ && kind@ != "compiler"@ ==> result == Err::<Option<(usize, usize)>, i32>(1),
        result.is_ok() ==> kind@ == ""@ || kind@ == "compiler"@,
{
    if kind != "" && kind != "compiler" {
        return Err(1);
    }
    let tool = plan_publisher(io.which("module-plan"))?;
    let (args, checkout) = io.module_request(tool.as_str(), "module-plan")?;
    if args.len() == 0 || args[0].as_str() != "plan" {
        return Err(1);
    }
    let output = io.replay_compiler_plan(tool.as_str(), "compiler", 128 * 1024 * 1024);
    if let Some(data) = replay_compiler_plan(output)? {
        let counts = io.parse(data.as_slice())?;
        let saved = single_lf(data);
        io.write_file("module-plan.json.partial", saved.as_slice())?;
        io.rename("module-plan.json.partial", "module-plan.json")?;
        return Ok(Some(counts));
    }
    if checkout {
        io.plan_compiler_checkout(tool.as_str(), "compiler", "1")?;
    } else {
        io.plan(args.as_slice(), "1")?;
    }
    Ok(None)
}

}
