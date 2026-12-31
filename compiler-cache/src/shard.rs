#[cfg(not(verus_keep_ghost))]
use crate::{Index, read};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Stdio};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Member {
    build: String,
    paths: Vec<String>,
    #[serde(default)]
    extra_builds: Vec<String>,
    #[serde(default)]
    plugin_input: bool,
    #[serde(default)]
    report: bool,
    compiler_assembly: Option<Value>,
}

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
#[cfg(not(verus_keep_ghost))]
struct Native;

const MISSING_INPUT: &str = "missing Chrono stdin";
type Answer<S, T> = std::result::Result<T, <S as Cache>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Cache:Sized {
    type Path;
    type Arg;
    type Fault;
    type Json;
    type Child;
    type Pipe;
    type Status;
    spec fn error(reason:Seq<char>)->Self::Fault;
    spec fn started(self,program:Self::Path,args:Seq<&Self::Arg>)->(Self,Answer<Self,(Self::Child,Option<Self::Pipe>)>);
    spec fn encoded(request:Self::Json)->Answer<Self,Vec<u8>>;
    spec fn written(self,pipe:Self::Pipe,bytes:Seq<u8>)->(Self,Answer<Self,()>);
    spec fn waited(self,child:Self::Child)->(Self,Answer<Self,(Self::Status,Vec<u8>)>);
    spec fn succeeded(status:Self::Status)->bool;
    spec fn failed(status:Self::Status)->Self::Fault;
    spec fn decoded(bytes:Seq<u8>)->Answer<Self,Self::Json>;
    fn fail(reason:&'static str)->(e:Self::Fault) ensures e==Self::error(reason@);
    fn start(&mut self,program:&Self::Path,args:&[&Self::Arg])->(r:Answer<Self,(Self::Child,Option<Self::Pipe>)>)
        ensures (*final(self),r)==old(self).started(*program,args@);
    fn encode(request:&Self::Json)->(r:Answer<Self,Vec<u8>>) ensures r==Self::encoded(*request);
    fn write(&mut self,pipe:Self::Pipe,bytes:&[u8])->(r:Answer<Self,()>) ensures (*final(self),r)==old(self).written(pipe,bytes@);
    fn wait(&mut self,child:Self::Child)->(r:Answer<Self,(Self::Status,Vec<u8>)>) ensures (*final(self),r)==old(self).waited(child);
    fn success(status:&Self::Status)->(ok:bool) ensures ok==Self::succeeded(*status);
    fn status_error(status:Self::Status)->(e:Self::Fault) ensures e==Self::failed(status);
    fn decode(bytes:&[u8])->(r:Answer<Self,Self::Json>) ensures r==Self::decoded(bytes@);
}
spec fn exchange<S:Cache>(s:S,p:S::Path,args:Seq<&S::Arg>,req:S::Json)->(S,Answer<S,S::Json>){
    let (started,launch)=s.started(p,args);
    match launch{
        Err(e)=>(started,Err(e)),
        Ok((child,None))=>(started,Err(S::error(MISSING_INPUT@))),
        Ok((child,Some(pipe)))=>match S::encoded(req){
            Err(e)=>(started,Err(e)),
            Ok(data)=>{
                let (sent,write)=started.written(pipe,data@);
                let (end,reply)=sent.waited(child);
                (end,match reply {
                    Err(e)=>Err(e),
                    Ok((status,bytes))=>match write{
                        Err(e)=>Err(e),
                        Ok(())=>if S::succeeded(status){S::decoded(bytes@)}else{Err(S::failed(status))},
                    },
                })
            },
        },
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Cache: Sized {
    type Path: ?Sized;
    type Arg: ?Sized;
    type Fault;
    type Json;
    type Child;
    type Pipe;
    type Status;
    fn fail(reason: &'static str) -> Self::Fault;
    fn start(
        &mut self,
        program: &Self::Path,
        args: &[&Self::Arg],
    ) -> Answer<Self, (Self::Child, Option<Self::Pipe>)>;
    fn encode(request: &Self::Json) -> Answer<Self, Vec<u8>>;
    fn write(&mut self, pipe: Self::Pipe, bytes: &[u8]) -> Answer<Self, ()>;
    fn wait(&mut self, child: Self::Child) -> Answer<Self, (Self::Status, Vec<u8>)>;
    fn success(status: &Self::Status) -> bool;
    fn status_error(status: Self::Status) -> Self::Fault;
    fn decode(bytes: &[u8]) -> Answer<Self, Self::Json>;
}
#[cfg(not(verus_keep_ghost))]
impl Cache for Native {
    type Path = Path;
    type Arg = std::ffi::OsStr;
    type Fault = Box<dyn Error>;
    type Json = Value;
    type Child = std::process::Child;
    type Pipe = std::process::ChildStdin;
    type Status = std::process::ExitStatus;
    // verus-boundary 9fd886fee9feb27908a4fdef04dbc8f849a3354ee70ba0dd59fb661f350d12d6 Convert a static diagnostic into the CLI error type.
    fn fail(reason: &'static str) -> Self::Fault {
        reason.into()
    }
    // verus-boundary d9aea5016bf24815bd885d00396bd3199d87277f80807a971c703c77a4a4fb7a Start the supplied executable with native arguments, inherit stderr and transfer ownership of its pipe.
    fn start(
        &mut self,
        program: &Path,
        args: &[&Self::Arg],
    ) -> Result<(Self::Child, Option<Self::Pipe>)> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let pipe = child.stdin.take();
        Ok((child, pipe))
    }
    // verus-boundary c87c6a97b735dfa7c38506bc1cfece668391d92b0ceed4b978c0c17310f0b207 Serialize the request as compact JSON bytes with no newline.
    fn encode(request: &Value) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(request)?)
    }
    // verus-boundary c4e5f6e72e1ada9c4e963cfbdf65464052e172b786a004f2a93a45f2072f8e5d Transfer the complete request and release the owned stdin on either result.
    fn write(&mut self, mut pipe: Self::Pipe, bytes: &[u8]) -> Result<()> {
        Ok(pipe.write_all(bytes)?)
    }
    // verus-boundary 556858e4e590e94e9d015ef9b14fb28fd508907826c48e14c54d51fe014df11b Collect the child exit status and raw stdout from the operating system.
    fn wait(&mut self, child: Self::Child) -> Result<(Self::Status, Vec<u8>)> {
        let out = child.wait_with_output()?;
        Ok((out.status, out.stdout))
    }
    // verus-boundary 64fef21b7be616e7bd2e4d5325966c6d5d903b2029a80b22a5951348191a41f3 Observe the native process exit status.
    fn success(status: &Self::Status) -> bool {
        status.success()
    }
    // verus-boundary 97e7d0a006c816378db177cf48b2abd31a816180bb0ab185c5a849ce0747bbcb Render the platform status using its original diagnostic format.
    fn status_error(status: Self::Status) -> Self::Fault {
        format!("Chrono cache exited with {status}").into()
    }
    // verus-boundary 07a39e68e1a0ceb73fb031b977ffbe6e75c6fc15590f8a5a0b7a4985b9d5432a Deserialize one complete JSON response from stdout.
    fn decode(bytes: &[u8]) -> Result<Value> {
        Ok(serde_json::from_slice(bytes)?)
    }
}

// Release stdin before waiting, even on a partial write. A failed wait has
// precedence over that write, which in turn precedes status and reply errors.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==exchange(*old(io),*program,args@,request),))]
fn chrono<S: Cache>(
    io: &mut S,
    program: &S::Path,
    args: &[&S::Arg],
    request: S::Json,
) -> Answer<S, S::Json> {
    let (child, input) = io.start(program, args)?;
    let Some(pipe) = input else {
        return Err(S::fail(MISSING_INPUT));
    };
    let data = S::encode(&request)?;
    let write = io.write(pipe, data.as_slice());
    let (status, bytes) = io.wait(child)?;
    write?;
    if !S::success(&status) {
        return Err(S::status_error(status));
    }
    S::decode(bytes.as_slice())
}

#[cfg(not(verus_keep_ghost))]
fn ordinary_paths(name: &str, row: &Member, stage: &Path) -> Result<()> {
    if name.split('.').any(|part| {
        part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    }) || row.build != "."
        || !row.extra_builds.is_empty()
        || row.plugin_input
        || row.report
    {
        return Err("unsupported compiler module layout".into());
    }
    let relative = name.replace('.', "/");
    let trace = format!("lib/lean/{relative}.trace");
    let data: Value = read(&stage.join(&trace))?;
    let outputs = &data["outputs"];
    let oleans = outputs["o"]
        .as_array()
        .ok_or("missing Lake olean outputs")?;
    let module_format = outputs["m"] == true;
    let names = ["olean", "olean.server", "olean.private"];
    if oleans.len() != if module_format { 3 } else { 1 } {
        return Err("invalid Lake olean outputs".into());
    }
    let mut products: Vec<_> = names.iter().copied().zip(oleans).collect();
    products.extend([("ilean", &outputs["i"]), ("c", &outputs["c"])]);
    for (suffix, field) in [("ir.sig", "rs"), ("ir", "r"), ("bc", "b")] {
        if let Some(output) = outputs.get(field) {
            products.push((suffix, output));
        }
    }
    let mut expected = BTreeSet::from([trace]);
    for (suffix, description) in products {
        let dir = if matches!(suffix, "c" | "bc") {
            "ir"
        } else {
            "lib/lean"
        };
        let path = format!("{dir}/{relative}.{suffix}");
        let sidecar = format!("{path}.hash");
        let hash = description
            .as_str()
            .and_then(|s| s.strip_suffix(&format!(".{suffix}")))
            .filter(|s| {
                s.len() == 16
                    && s.bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })
            .ok_or("invalid compiler output in Lake trace")?;
        if std::fs::read(stage.join(&sidecar))? != hash.as_bytes() || !stage.join(&path).is_file() {
            return Err("compiler product differs from its Lake trace".into());
        }
        expected.extend([path, sidecar]);
    }
    if row.paths.len() != expected.len() || row.paths.iter().any(|path| !expected.remove(path)) {
        return Err("archive owner paths differ from the Lake module outputs".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn install(
    index: &Index,
    name: &str,
    archive: &Path,
    stage: &Path,
    destination: &Path,
    executable: &Path,
) -> Result<()> {
    let target = index
        .targets
        .get(name)
        .ok_or("module missing from compiler index")?;
    let shard = index
        .shards
        .get(&target.shard)
        .ok_or("shard missing from compiler index")?;
    if index.publication.kind != "compiler"
        || shard.artifact_kind != "compiler"
        || !crate::digest(&shard.sha256)
    {
        return Err("invalid compiler shard identity".into());
    }
    let unpacked = chrono(
        &mut Native,
        executable,
        &[
            "unpack-files".as_ref(),
            "--archive".as_ref(),
            archive.as_os_str(),
            "--output".as_ref(),
            stage.as_os_str(),
        ],
        json!({
            "bytes":shard.bytes, "sha256":shard.sha256, "manifest_path":"shard-members.json", "manifest_max_bytes":128*1024*1024
        }),
    )?;
    let members: BTreeMap<String, Member> = read(&stage.join("shard-members.json"))?;
    let indexed: BTreeSet<_> = shard.members.iter().collect();
    if indexed.len() != shard.members.len() || indexed != members.keys().collect() {
        return Err("physical shard members differ from compiler index".into());
    }
    if let Some(origins) = &shard.origins {
        let expected = json!({"group":shard.group.as_ref().ok_or("missing compiler assembly group")?,"origins":origins});
        if members
            .first_key_value()
            .and_then(|(_, member)| member.compiler_assembly.as_ref())
            != Some(&expected)
        {
            return Err("physical compiler assembly differs from index".into());
        }
    }
    let member = members.get(name).ok_or("module absent from shard")?;
    ordinary_paths(name, member, stage)?;
    let mut paths = BTreeSet::from(["shard-members.json"]);
    for row in members.values() {
        for name in &row.paths {
            let path = Path::new(name);
            if name.split('/').any(|part| matches!(part, "" | "." | ".."))
                || !paths.insert(name)
                || !stage.join(path).is_file()
            {
                return Err("duplicate, missing or unsafe compiler archive member".into());
            }
        }
    }
    if unpacked["members"].as_u64() != Some(paths.len() as u64) {
        return Err("archive contents differ from indexed compiler paths".into());
    }
    let result = chrono(
        &mut Native,
        executable,
        &[
            "install-groups".as_ref(),
            "--stage".as_ref(),
            stage.as_os_str(),
            "--host-root".as_ref(),
            destination.as_os_str(),
        ],
        json!({"groups":[{"id":name,"paths":member.paths}]}),
    )?;
    if result["restored"] != json!([name]) {
        return Err("local compiler products conflict with the publication".into());
    }
    Ok(())
}
#[cfg(test)]
fn install_fixtures() -> &'static str {
    include_str!("../tests/install.py")
}

#[cfg(test)]
#[test]
fn binds_products_to_the_lake_trace_from_the_command_suite() {
    use std::fs;

    let outputs: Value = crate::fixture_json(install_fixtures(), "INSTALL_OUTPUTS = ");
    let stage = std::env::temp_dir().join(format!("lean-cache-shard-{}", std::process::id()));
    fs::create_dir(&stage).unwrap();
    let result = (|| {
        fs::create_dir_all(stage.join("lib/lean/D5")).unwrap();
        fs::create_dir_all(stage.join("ir/D5")).unwrap();
        let trace = "lib/lean/D5/Example.trace";
        fs::write(stage.join(trace), json!({"outputs": outputs}).to_string()).unwrap();
        let mut paths = vec![trace.to_owned()];
        for (suffix, output) in [
            ("olean", &outputs["o"][0]),
            ("ilean", &outputs["i"]),
            ("c", &outputs["c"]),
        ] {
            let directory = if suffix == "c" { "ir" } else { "lib/lean" };
            let product = format!("{directory}/D5/Example.{suffix}");
            let sidecar = format!("{product}.hash");
            let (hash, _) = output.as_str().unwrap().split_once('.').unwrap();
            fs::write(stage.join(&product), b"Lean product").unwrap();
            fs::write(stage.join(&sidecar), hash).unwrap();
            paths.extend([product, sidecar]);
        }
        let member: Member = serde_json::from_value(json!({"build": ".", "paths": paths})).unwrap();
        let admitted = ordinary_paths("D5.Example", &member, &stage);
        fs::write(stage.join("ir/D5/Example.c.hash"), b"0000000000000000").unwrap();
        (admitted, ordinary_paths("D5.Example", &member, &stage))
    })();
    fs::remove_dir_all(stage).unwrap();
    assert!(result.0.is_ok(), "{:?}", result.0);
    assert_eq!(
        result.1.unwrap_err().to_string(),
        "compiler product differs from its Lake trace"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::collections::VecDeque;
    use std::ffi::{OsStr, OsString};
    use std::path::PathBuf;

    #[derive(Default)]
    struct Calls {
        fail: Option<&'static str>,
        argv: Vec<(PathBuf, Vec<OsString>)>,
        requests: Vec<Vec<u8>>,
        waits: usize,
        replies: VecDeque<(bool, Vec<u8>)>,
    }
    struct Input(std::rc::Rc<()>);
    impl Cache for Calls {
        type Path = Path;
        type Arg = OsStr;
        type Json = Value;
        type Fault = Box<dyn Error>;
        type Pipe = Input;
        type Child = std::rc::Weak<()>;
        type Status = bool;
        fn fail(reason: &'static str) -> Self::Fault {
            reason.into()
        }
        fn start(
            &mut self,
            program: &Path,
            args: &[&OsStr],
        ) -> Result<(Self::Child, Option<Input>)> {
            self.argv.push((
                program.to_owned(),
                args.iter().map(|a| a.to_os_string()).collect(),
            ));
            if self.fail == Some("spawn") {
                return Err("spawn".into());
            }
            let pipe = Input(std::rc::Rc::new(()));
            Ok((
                std::rc::Rc::downgrade(&pipe.0),
                (self.fail != Some("pipe")).then_some(pipe),
            ))
        }
        fn encode(v: &Value) -> Result<Vec<u8>> {
            if v == "fail encoding" {
                return Err("encode".into());
            }
            Native::encode(v)
        }
        fn write(&mut self, _pipe: Input, bytes: &[u8]) -> Result<()> {
            self.requests.push(bytes.to_owned());
            if matches!(self.fail, Some("write" | "both")) {
                return Err("write".into());
            }
            Ok(())
        }
        fn wait(&mut self, child: Self::Child) -> Result<(bool, Vec<u8>)> {
            assert!(child.upgrade().is_none(), "stdin must close before wait");
            self.waits += 1;
            if matches!(self.fail, Some("wait" | "both")) {
                return Err("wait".into());
            }
            Ok(self.replies.pop_front().expect("unexpected wait"))
        }
        fn success(status: &bool) -> bool {
            *status
        }
        fn status_error(_: bool) -> Self::Fault {
            "status".into()
        }
        fn decode(bytes: &[u8]) -> Result<Value> {
            Native::decode(bytes)
        }
    }
    #[test]
    fn chrono_forwards_native_arguments_exact_json_and_closes_stdin_before_wait() {
        use std::os::unix::ffi::OsStrExt;
        let mut io = Calls::default();
        let p = Path::new(OsStr::from_bytes(b"chrono \xff"));
        let path = OsStr::from_bytes(b"dest\xfd");
        io.replies.push_back((true, br#"{"done":true}"#.to_vec()));
        let v = chrono(
            &mut io,
            p,
            &["install-groups".as_ref(), path],
            json!({"id":"x\n"}),
        )
        .unwrap();
        assert_eq!(
            io.argv,
            [(
                p.to_owned(),
                vec![OsString::from("install-groups"), path.to_owned()]
            )]
        );
        assert_eq!(io.requests, [br#"{"id":"x\n"}"#.to_vec()]);
        assert_eq!(io.waits, 1);
        assert_eq!(v, json!({"done":true}));
    }
    #[test]
    fn chrono_stops_before_wait_on_spawn_pipe_or_encoding_failure() {
        for (fail, want) in [
            ("spawn", "spawn"),
            ("pipe", "missing Chrono stdin"),
            ("encode", "encode"),
        ] {
            let mut io = Calls {
                fail: Some(fail),
                ..Default::default()
            };
            let err =
                chrono(&mut io, Path::new("chrono"), &[], json!("fail encoding")).unwrap_err();
            assert_eq!(err.to_string(), want);
            assert_eq!(io.argv.len(), 1);
            assert!(io.requests.is_empty());
            assert_eq!(io.waits, 0);
        }
    }
    #[test]
    fn chrono_prefers_wait_then_write_then_status_over_invalid_json() {
        for (fail, want) in [
            ("both", "wait"),
            ("wait", "wait"),
            ("write", "write"),
            ("nonzero", "status"),
        ] {
            let mut io = Calls {
                fail: Some(fail),
                ..Default::default()
            };
            io.replies.push_back((false, vec![0xff]));
            let err = chrono(&mut io, Path::new("c"), &[], Value::Null).unwrap_err();
            assert_eq!(err.to_string(), want);
            assert_eq!(io.requests, [b"null".to_vec()]);
            assert_eq!(io.waits, 1);
        }
    }
    #[test]
    fn chrono_decodes_the_whole_response_only_after_success() {
        use std::os::unix::process::ExitStatusExt;
        let exit = std::process::ExitStatus::from_raw(7 << 8);
        assert!(!Native::success(&exit));
        assert_eq!(
            Native::status_error(exit).to_string(),
            format!("Chrono cache exited with {exit}")
        );
        for bytes in [b"true false".to_vec(), vec![0xff], vec![]] {
            let mut io = Calls::default();
            io.replies.push_back((true, bytes));
            assert!(
                chrono(&mut io, Path::new("c"), &[], Value::Null)
                    .unwrap_err()
                    .is::<serde_json::Error>()
            );
            assert_eq!(io.waits, 1);
        }
    }
}
