//! Select the protected module planner and publish the compiler plan for the checked-out source.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (source@==selected@ && same_environment && !historical)
))]
fn current(source: &[u8], selected: &[u8], same_environment: bool, historical: bool) -> bool {
    same_environment && !historical && equal_bytes(source, selected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workers>0 && lanes<=workers && lanes<=shards)
))]
fn valid_lanes(lanes: usize, workers: usize, shards: usize) -> bool {
    workers > 0 && lanes <= workers && lanes <= shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!baseline && count>0)
))]
fn needs_history(baseline: bool, count: usize) -> bool {
    !baseline && count > 0
}

enum Planner {
    Compiler,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Compiler) == (kind@ == "compiler".spec_bytes()),
    (result is Refuse) == (kind@ != "compiler".spec_bytes()),
))]
fn planner(kind: &[u8]) -> Planner {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("compiler");
        vstd::string::is_ascii_spec_bytes("compiler");
    }
    if equal_bytes(kind, "compiler".as_bytes()) {
        Planner::Compiler
    } else {
        Planner::Refuse
    }
}

enum CompilerPlan<S, T, E> {
    Saved(S, T),
    Checkout(S),
    Unsupported,
    Failed(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match observed {
        Err(error) => result == CompilerPlan::<S, T, E>::Failed(error),
        Ok((source, Some(saved))) => result == CompilerPlan::<S, T, E>::Saved(source, saved),
        Ok((source, None)) => if supported {
            result == CompilerPlan::<S, T, E>::Checkout(source)
        } else { result is Unsupported },
    },
))]
fn compiler_plan<S, T, E>(
    observed: Result<(S, Option<T>), E>,
    supported: bool,
) -> CompilerPlan<S, T, E> {
    match observed {
        Err(error) => CompilerPlan::Failed(error),
        Ok((source, Some(saved))) => CompilerPlan::Saved(source, saved),
        Ok((source, None)) if supported => CompilerPlan::Checkout(source),
        Ok((_, None)) => CompilerPlan::Unsupported,
    }
}

// The host appends one LF and preserves every other byte, including spaces.
#[cfg_attr(verus_keep_ghost, verus_spec(end => ensures
    end <= bytes.len(),
    end > 0 ==> bytes@[end - 1] != 10 && bytes@[end - 1] != 13,
    forall|i: int| end <= i < bytes.len() ==> #[trigger] bytes@[i] == 10 || bytes@[i] == 13,
))]
fn saved_end(bytes: &[u8]) -> usize {
    let mut end = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant end <= bytes.len(),
            forall|i: int| end <= i < bytes.len() ==> #[trigger] bytes@[i] == 10 || bytes@[i] == 13,
        decreases end,
    ))]
    while end > 0 {
        if !matches!(bytes[end - 1], 10 | 13) {
            return end;
        }
        end -= 1;
    }
    end
}

// Retain the entire Release payload except for terminal CR/LF. The local
// publisher appends one LF outside the Release byte budget.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.len() <= data.len(),
    out@ == data@.take(out.len() as int),
    out.len() > 0 ==> out@[out.len()-1] != 10 && out@[out.len()-1] != 13,
    forall|i:int| out.len() <= i < data.len() ==> #[trigger] data@[i] == 10 || data@[i] == 13,
    data.len() <= crate::publication_policy::MAX_COMPILER_PLAN_BYTES ==> out.len() + 1 <= 1_073_741_825,
))]
fn replay_payload(mut data: Vec<u8>) -> Vec<u8> {
    let end = saved_end(data.as_slice());
    data.truncate(end);
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    data
}

// Follow the source observed by the reader through either branch. A failed
// observation never authorizes checkout, even if its exit status was three.
#[cfg(verus_keep_ghost)]
verus! {
enum Selection<T, S, E> {
    Read(bool, Result<(String, Option<T>), E>),
    Cold(String, S),
    Replay(String, T, Result<S, E>),
}

trait PlanReader {
    type Saved;
    type Status;
    type Error;
    spec fn log(&self) -> Seq<Selection<Self::Saved, Self::Status, Self::Error>>;
    fn read(&mut self) -> (r: (bool, Result<(String, Option<Self::Saved>), Self::Error>))
        ensures final(self).log() == old(self).log().push(Selection::Read(r.0, r.1));
    fn cold(&mut self, source: String) -> (r: Self::Status)
        ensures final(self).log() == old(self).log().push(Selection::Cold(source, r));
    fn replay(&mut self, source: String, saved: Self::Saved) -> (r: Result<Self::Status, Self::Error>)
        ensures final(self).log() == old(self).log().push(Selection::Replay(source, saved, r));
    fn error(&self, message: &'static str) -> Self::Error;
}

spec fn selected<T, S, E>(kind: &[u8], log: Seq<Selection<T, S, E>>, at: int, out: Result<S, E>) -> bool {
    let n = log.len() - at;
    if kind@ != "compiler".spec_bytes() {
        n == 0 && out.is_err()
    } else {
        n >= 1 && match log[at] {
            Selection::Read(_, Err(error)) => n == 1 && out == Err(error),
            Selection::Read(false, Ok((_, None))) => n == 1 && out.is_err(),
            Selection::Read(true, Ok((source, None))) =>
                n == 2 && out is Ok && log.last() == Selection::Cold(source, out->Ok_0),
            Selection::Read(_, Ok((source, Some(saved)))) =>
                n == 2 && log.last() == Selection::Replay(source, saved, out),
            _ => false,
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanReader {
    type Saved;
    type Status;
    type Error;
    fn read(&mut self) -> (bool, Result<(String, Option<Self::Saved>), Self::Error>);
    fn cold(&mut self, source: String) -> Self::Status;
    fn replay(&mut self, source: String, saved: Self::Saved) -> Result<Self::Status, Self::Error>;
    fn error(&self, message: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    selected(kind, final(io).log(), old(io).log().len() as int, out),
))]
fn select_plan<I: PlanReader>(io: &mut I, kind: &[u8]) -> Result<I::Status, I::Error> {
    match planner(kind) {
        Planner::Refuse => return Err(io.error("expected compiler checkout")),
        Planner::Compiler => {}
    }
    let (supported, observation) = io.read();
    match compiler_plan(observation, supported) {
        CompilerPlan::Failed(error) => Err(error),
        CompilerPlan::Unsupported => {
            Err(io.error("compiler checkout planning unavailable after replay miss"))
        }
        CompilerPlan::Checkout(source) => Ok(io.cold(source)),
        CompilerPlan::Saved(source, plan) => io.replay(source, plan),
    }
}

// #1116 publishes both regenerated and saved plans through the same sequence.
// As in the original action, output errors after rename leave the plan in place.
#[cfg(verus_keep_ghost)]
verus! {
enum Call<F, E> {
    Create(Result<F, E>),
    Produce(Result<Vec<u8>, E>),
    Write(F, Seq<u8>, Result<(), E>),
    Verify(Seq<char>, Result<(), E>),
    Rename(Result<(), E>),
    Discard,
    Outputs(usize, Result<(), E>),
}

trait PlanPublisher<P> {
    type File;
    type Error;
    spec fn calls(&self) -> Seq<Call<Self::File, Self::Error>>;
    fn create(&mut self) -> (r: Result<Self::File, Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Create(r));
    fn produce(&mut self, producer: P) -> (r: Result<Vec<u8>, Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Produce(r));
    fn write(&mut self, file: Self::File, data: &[u8], last: u8) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Write(file, data@.push(last), r));
    fn verify(&mut self, source: &str) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Verify(source@, r));
    fn rename(&mut self) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Rename(r));
    fn discard(&mut self)
        ensures final(self).calls() == old(self).calls().push(Call::Discard);
    fn outputs(&mut self, lanes: usize) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Outputs(lanes, r));
}

spec fn stored<F, E>(log: Seq<Call<F, E>>, at: int, file: F, source: &str, out: Result<(), E>) -> bool {
    let n = log.len() - at;
    n >= 1 && match log[at] {
        Call::Produce(Err(e)) => n == 1 && out == Err(e),
        Call::Produce(Ok(bytes)) => n >= 2 && match log[at + 1] {
            Call::Write(f, data, r) => f == file && data == bytes@.push(10u8)
                && (bytes.len() <= crate::publication_policy::MAX_COMPILER_PLAN_BYTES ==>
                    data.len() <= 1_073_741_825 && data.last() == 10)
                && match r {
                Err(e) => n == 2 && out == Err(e),
                Ok(()) => n >= 3 && match log[at + 2] {
                    Call::Verify(s, check) => s == source@ && match check {
                        Err(e) => n == 3 && out == Err(e),
                        Ok(()) => n == 4 && log[at + 3] == Call::Rename(out),
                    },
                    _ => false,
                },
            },
            _ => false,
        },
        _ => false,
    }
}

spec fn published<F, E>(log: Seq<Call<F, E>>, at: int, source: &str, lanes: usize, out: Result<(), E>) -> bool {
    log.len() > at && match log[at] {
        Call::Create(Err(e)) => log.len() == at + 1 && out == Err(e),
        Call::Create(Ok(file)) => log.len() > at + 1 && match log.last() {
            Call::Discard => out.is_err() && stored(log.drop_last(), at + 1, file, source, out),
            Call::Outputs(n, r) => n == lanes && r == out && stored(log.drop_last(), at + 1, file, source, Ok(())),
            _ => false,
        },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanPublisher<P> {
    type File;
    type Error;
    fn create(&mut self) -> Result<Self::File, Self::Error>;
    fn produce(&mut self, producer: P) -> Result<Vec<u8>, Self::Error>;
    fn write(&mut self, file: Self::File, data: &[u8], last: u8) -> Result<(), Self::Error>;
    fn verify(&mut self, source: &str) -> Result<(), Self::Error>;
    fn rename(&mut self) -> Result<(), Self::Error>;
    fn discard(&mut self);
    fn outputs(&mut self, lanes: usize) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    stored(final(io).calls(), old(io).calls().len() as int, file, source, out),
    final(io).calls().len() > old(io).calls().len(),
    old(io).calls().len() > 0 ==> final(io).calls()[old(io).calls().len() - 1] == old(io).calls().last(),
))]
fn store<P, I: PlanPublisher<P>>(
    io: &mut I,
    file: I::File,
    source: &str,
    produce: P,
) -> Result<(), I::Error> {
    let data = io.produce(produce)?;
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    io.write(file, data.as_slice(), b'\n')?;
    io.verify(source)?;
    io.rename()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    published(final(io).calls(), old(io).calls().len() as int, source, lanes, out),
))]
fn publish<P, I: PlanPublisher<P>>(
    io: &mut I,
    source: &str,
    lanes: usize,
    produce: P,
) -> Result<(), I::Error> {
    let file = io.create()?;
    let result = store(io, file, source, produce);
    #[cfg(verus_keep_ghost)]
    proof! {
        let calls = io.calls();
        assert forall|step: Call<I::File, I::Error>| #[trigger] calls.push(step).drop_last() == calls by {
            vstd::assert_seqs_equal!(calls.push(step).drop_last(), calls);
        }
    }
    if result.is_err() {
        io.discard();
    }
    result?;
    io.outputs(lanes)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{
        baseline, compiler_outputs, publication_source, saved_compiler_plan, verify_checkout,
    };
    use serde_json::{Value, json};
    use std::{env, fs, io::Write, path::PathBuf, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // verus-boundary 624402d62dc3f416a0f0905d60fd1fc5fd147780098b6e8d1fb1a1d3a6c0588a Resolve RUNNER_TEMP and check its OS path and directory metadata before opening files.
    fn plan_directory() -> Result<PathBuf> {
        let dir = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?);
        if !dir.is_absolute() || !dir.is_dir() {
            return Err("expected an absolute runner temp directory".into());
        }
        Ok(dir)
    }

    fn checkout(missed: Option<String>) -> Result<Value> {
        let (capacity, workers) = crate::module_publication::runtime::compiler_limits()?;
        let source = match missed {
            Some(source) => {
                verify_checkout(&source)?;
                source
            }
            None => publication_source(false)?,
        };
        let dir = plan_directory()?;
        let (mathlib, version) =
            crate::module_page::runtime::publication_lock(true)?.ok_or("missing mathlib manifest")?;
        let (mut keys, interface) = crate::compiler_keys::runtime::checkout_targets()?;
        let base = match baseline(&["compiler".into()])? {
            Some(bytes) => serde_json::from_slice(&bytes)?,
            None => Value::Null,
        };
        // A successful empty lookup is part of the saved plan. A failed
        // lookup must leave the plan independent of all historical rows.
        let legacy = if needs_history(
            !base.is_null(),
            keys["targets"].as_object().ok_or("missing targets")?.len(),
        ) {
            let observed =
                crate::legacy_keys::runtime::derive(&keys, &interface).and_then(|mut req| {
                    req["modules"] = keys["modules"].clone();
                    req["source"] = json!(source);
                    crate::legacy_discovery::runtime::discover(req)
                });
            observed.unwrap_or_else(|error| {
                eprintln!("Compiler checkpoints unavailable; continuing with Lake: {error}");
                Value::Null
            })
        } else {
            Value::Null
        };
        let modules = keys["modules"].take();
        drop(keys["graph"].take());
        drop(keys["external"].take());
        let mut request = crate::compiler_layout::runtime::layout(json!({
            "source":source,"mathlib":mathlib,"mathlib_version":version,"capacity":capacity,
            "targets":keys["targets"].take(),"base":base,"legacy":legacy
        }))?;
        if request["plan"]["historical_index"] == true {
            return Err("historical compiler index requires its original planner".into());
        }
        // Selection can invalidate an inherited shard after reading its imports.
        // The writer must see that filtered plan, not the original allocation.
        let selection = crate::compiler_selection::runtime::selection(
            request["plan"].take(),
            request["base"].clone(),
            &modules,
        )?;
        let plan = selection["plan"].clone();
        let schedule = crate::compiler_schedule::runtime::scheduled(selection, &modules, workers)?;
        let recovered =
            crate::compiler_recovery::runtime::recover(json!({"plan":plan,"schedule":schedule}))?;
        let snapshot = crate::compiler_workers::runtime::capture(
            json!({"plan":plan,"schedule":recovered,"modules":modules}),
        )?;
        if !current(
            source.as_bytes(),
            plan["source"]
                .as_str()
                .ok_or("missing planned source")?
                .as_bytes(),
            snapshot["environment"] == keys["environment"],
            plan["historical_index"] == true,
        ) {
            return Err("compiler source or environment changed".into());
        }
        request["workers"] = json!(workers);
        request["plan"] = plan;
        request["schedule"] = snapshot;
        let (result, layout) = crate::compiler_writer::runtime::compose(request)?;
        let lanes = result["lanes"]
            .as_array()
            .ok_or("missing compiler lanes")?
            .len();
        let shards = result["shards"]
            .as_object()
            .ok_or("missing compiler shards")?
            .len();
        if !valid_lanes(lanes, workers, shards) {
            return Err("invalid compiler lane count".into());
        }
        publish(&dir, &source, lanes, || {
            crate::compiler_writer::runtime::persist(&result, layout.as_deref(), true)?
                .ok_or_else(|| "missing compiler plan".into())
        })?;
        Ok(json!({"lanes":lanes,"shards":shards}))
    }

    struct PlanFile<'a> {
        dir: &'a std::path::Path,
        partial: PathBuf,
    }

    impl<P: FnOnce() -> Result<Vec<u8>>> PlanPublisher<P> for PlanFile<'_> {
        type File = fs::File;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 7630c9fbceb767200c588ca50d61e235db344f93544f95a5c2f1742bd2e9d953 Ask the OS to open a new, exclusive temporary plan file.
        fn create(&mut self) -> Result<fs::File> {
            Ok(fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&self.partial)?)
        }

        // verus-boundary 4e565ad87e9871c9f3cf9dd594a2610a6257231bb2b97b8b62e6a7a603146513 Invoke the original one-shot Release writer or forward the previously read bytes.
        fn produce(&mut self, producer: P) -> Result<Vec<u8>> {
            producer()
        }

        // verus-boundary 2d4e051c2c659477b839c4f05448b38af420111e91e90ec9799a758b0f82b964 Write both slices supplied by store, sync the file and close it on return. The verified caller supplies the LF.
        fn write(&mut self, mut file: fs::File, data: &[u8], last: u8) -> Result<()> {
            file.write_all(data)?;
            file.write_all(&[last])?;
            file.sync_all()?;
            Ok(())
        }

        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Forward the pinned source to the Git checkout reader and return its result.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }

        // verus-boundary 052f79847f295aeea232e85f37a08da64a2e4aa1369f97339ac2eba63f486537 Rename the closed temporary file to module-plan.json in the same runner directory.
        fn rename(&mut self) -> Result<()> {
            Ok(fs::rename(
                &self.partial,
                self.dir.join("module-plan.json"),
            )?)
        }

        // verus-boundary 9a6814decdd1f630b89d970edf70a5cb3286ddeebbff5811344a281a2128b214 Attempt removal of the partial file without masking the original I/O error.
        fn discard(&mut self) {
            let _ = fs::remove_file(&self.partial);
        }

        // verus-boundary d7a87106ccf70a70cee5553d13b64e57cc31b775974dfb06a2e676724f15bb48 Forward the lane count to the original Actions output writer.
        fn outputs(&mut self, lanes: usize) -> Result<()> {
            compiler_outputs(lanes)
        }
    }

    // verus-boundary 1ffa96027b998e6564053cdcfbe266f1d410d5675752c988613a3e973f343c90 Supply the runner directory and process-specific temporary path to the verified publish sequence.
    fn publish(
        dir: &std::path::Path,
        source: &str,
        lanes: usize,
        produce: impl FnOnce() -> Result<Vec<u8>>,
    ) -> Result<()> {
        let partial = dir.join(format!("module-plan.{}.partial", std::process::id()));
        super::publish(&mut PlanFile { dir, partial }, source, lanes, produce)
    }

    struct Reader;

    impl PlanReader for Reader {
        type Saved = crate::module_promotion::runtime::SavedPlan;
        type Status = ExitCode;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary fae0e661ef3dfae830ebd328a39f563d8f509a607e33df2d00d4d8d94485cd2f Return checkout support and the original authenticated Release reader's result to select_plan.
        fn read(&mut self) -> (bool, Result<(String, Option<Self::Saved>)>) {
            let supported =
                crate::module_publication::runtime::checkout_supported("compiler", "module-plan");
            (supported, saved_compiler_plan())
        }

        // verus-boundary cd6af29705c6933f34e32b1fa598437e347762574fabb2ef5ebf88c3552d0f0f Forward the source of the confirmed miss to the checkout CLI handler.
        fn cold(&mut self, source: String) -> ExitCode {
            compiler_job(Some(source))
        }

        // verus-boundary 74de1572f613e0f67692abe6226cf79e77885bf26b59cc2b1437dd1c7ab5dbf1 Forward replay_payload to the verified publisher with the runner directory and print the original JSON summary.
        fn replay(&mut self, source: String, plan: Self::Saved) -> Result<ExitCode> {
            let bytes = replay_payload(plan.data);
            publish(&plan_directory()?, &source, plan.lanes, || Ok(bytes))?;
            writeln!(
                std::io::stdout().lock(),
                "{{\"shards\":{},\"lanes\":{}}}",
                plan.shards,
                plan.lanes
            )?;
            Ok(ExitCode::SUCCESS)
        }

        // verus-boundary b024095c53276ff83830ce79771091f3a5f47337d8eb89122dc9436a127f9b3b Box the static CLI diagnostic for std::error::Error.
        fn error(&self, message: &'static str) -> Self::Error {
            message.into()
        }
    }

    // verus-boundary 25526e9e3dc98080d9e2a4e46a9114e2b4902a76c4fef67392fec413160d6d48 Forward the required INPUT_KIND environment variable to select_plan.
    fn select_plan() -> Result<ExitCode> {
        super::select_plan(&mut Reader, env::var("INPUT_KIND")?.as_bytes())
    }

    // verus-boundary 3e70daf0493fe2b66989078d7579f8ceed29bb1474c17b11287c38ba6eca916d Convert the module-plan result to a process status and stderr diagnostic.
    pub fn plan_action() -> ExitCode {
        select_plan().unwrap_or_else(|error| {
            eprintln!("module plan: {error}");
            ExitCode::FAILURE
        })
    }

    // verus-boundary 25dc15ddb971901c621d4f5f8a514e789c042d8af42de390e0046a3f3bea3664 Forward the standalone plan-compiler-checkout command without a replay observation.
    pub fn job() -> ExitCode {
        compiler_job(None)
    }

    // verus-boundary 9dbcff95ee6c0830d477f66024f388bdce095c56475b3a1e09dc559aa79c748d Write the original checkout JSON or diagnostic and exit status for this CLI call.
    fn compiler_job(missed: Option<String>) -> ExitCode {
        match checkout(missed) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler checkout: {e}");
                ExitCode::FAILURE
            }
        }
    }
}

// Retain the compiler action cases from test-generation.mjs:944-1012 and
// 1032-1069 on #1116's in-process path. The installed tests additionally
// exercise the real argument, JSON, clean checkout and metadata readers.
#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod plan_action {
    use super::*;

    #[derive(Default)]
    struct Mock {
        fail: &'static str,
        calls: Vec<&'static str>,
        partial: Option<Vec<u8>>,
        plan: Option<Vec<u8>>,
    }

    impl Mock {
        fn step(&mut self, name: &'static str) -> Result<(), &'static str> {
            self.calls.push(name);
            if self.fail == name { Err(name) } else { Ok(()) }
        }
    }

    impl PlanPublisher<Vec<u8>> for Mock {
        type File = u8;
        type Error = &'static str;

        fn create(&mut self) -> Result<u8, Self::Error> {
            self.step("create")?;
            self.partial = Some(Vec::new());
            Ok(17)
        }

        fn produce(&mut self, bytes: Vec<u8>) -> Result<Vec<u8>, Self::Error> {
            self.step("produce")?;
            Ok(bytes)
        }

        fn write(&mut self, file: u8, bytes: &[u8], last: u8) -> Result<(), Self::Error> {
            assert_eq!(file, 17);
            let partial = self.partial.as_mut().unwrap();
            partial.extend_from_slice(bytes);
            partial.push(last);
            self.step("write")
        }

        fn verify(&mut self, source: &str) -> Result<(), Self::Error> {
            assert_eq!(source, "pinned");
            self.step("verify")
        }

        fn rename(&mut self) -> Result<(), Self::Error> {
            self.step("rename")?;
            self.plan = self.partial.take();
            Ok(())
        }

        fn discard(&mut self) {
            self.calls.push("discard");
            self.partial.take().unwrap();
        }

        fn outputs(&mut self, lanes: usize) -> Result<(), Self::Error> {
            assert_eq!(lanes, 2);
            self.step("outputs")
        }
    }

    #[test]
    fn replay_normalizes_only_the_final_line_ending_before_rename() {
        let plan = b"  {\"lanes\":[[1],[2]], \"shards\":{}} \t";
        for ending in [b"\n".as_slice(), b"\r\n\n\r", b"", b"\r\n"] {
            let data = replay_payload([plan.as_slice(), ending].concat());
            let mut io = Mock::default();
            publish(&mut io, "pinned", 2, data).unwrap();
            assert_eq!(
                io.calls,
                ["create", "produce", "write", "verify", "rename", "outputs"]
            );
            assert_eq!(io.plan.unwrap(), [plan.as_slice(), b"\n"].concat());
            assert!(io.partial.is_none());
        }
    }

    struct Lookup {
        supported: bool,
        result: Result<Option<u8>, i32>,
        calls: Vec<&'static str>,
    }

    impl PlanReader for Lookup {
        type Saved = u8;
        type Status = &'static str;
        type Error = i32;

        fn read(&mut self) -> (bool, Result<(String, Option<u8>), i32>) {
            self.calls.push("read");
            (
                self.supported,
                self.result.map(|row| ("pinned".into(), row)),
            )
        }

        fn cold(&mut self, source: String) -> Self::Status {
            self.calls.push("cold");
            assert_eq!(source, "pinned");
            "cold"
        }

        fn replay(&mut self, source: String, plan: u8) -> Result<Self::Status, i32> {
            self.calls.push("replay");
            assert_eq!((source.as_str(), plan), ("pinned", 7));
            Ok("replay")
        }

        fn error(&self, _: &'static str) -> i32 {
            1
        }
    }

    #[test]
    fn only_a_replay_miss_runs_the_requested_planner() {
        let mut io = Lookup {
            supported: true,
            result: Ok(None),
            calls: Vec::new(),
        };
        for kind in ["", "report", "compiler "] {
            assert_eq!(select_plan(&mut io, kind.as_bytes()), Err(1));
            assert!(io.calls.is_empty());
        }
        assert_eq!(select_plan(&mut io, b"compiler"), Ok("cold"));
        assert_eq!(io.calls, ["read", "cold"]);
        io.calls.clear();
        io.supported = false;
        assert_eq!(select_plan(&mut io, b"compiler"), Err(1));
        assert_eq!(io.calls, ["read"]);
        for supported in [false, true] {
            io.supported = supported;
            for code in [1, 2, 3] {
                io.calls.clear();
                io.result = Err(code);
                assert_eq!(select_plan(&mut io, b"compiler"), Err(code));
                assert_eq!(io.calls, ["read"]);
            }
            io.calls.clear();
            io.result = Ok(Some(7));
            assert_eq!(select_plan(&mut io, b"compiler"), Ok("replay"));
            assert_eq!(io.calls, ["read", "replay"]);
        }
    }

    #[test]
    fn failure_never_publishes_a_partial_or_falls_back_to_a_different_planner() {
        let order = ["create", "produce", "write", "verify", "rename"];
        for (i, fail) in order.into_iter().enumerate() {
            let mut io = Mock {
                fail,
                plan: Some(b"old".to_vec()),
                ..Mock::default()
            };
            assert_eq!(publish(&mut io, "pinned", 2, b"new".to_vec()), Err(fail));
            let mut expected = order[..=i].to_vec();
            if i != 0 {
                expected.push("discard");
            }
            assert_eq!(io.calls, expected);
            assert_eq!(io.plan.unwrap(), b"old");
            assert!(io.partial.is_none());
        }
    }

    #[test]
    fn replay_reports_counts_only_after_verified_rename() {
        let mut io = Mock {
            fail: "outputs",
            ..Mock::default()
        };
        assert_eq!(
            publish(&mut io, "pinned", 2, b"saved".to_vec()),
            Err("outputs")
        );
        assert_eq!(
            io.calls,
            ["create", "produce", "write", "verify", "rename", "outputs"]
        );
        assert_eq!(io.plan.unwrap(), b"saved\n");
        assert!(io.partial.is_none());
    }
}
