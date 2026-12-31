#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod leaf;
mod legacy_seed;
mod module_settings;
mod observer_io;
mod policy;
mod shard;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg(test)]
fn admission_fixtures() -> &'static str {
    include_str!("../tests/admission.py")
}

#[cfg(test)]
fn fixture_json<T: serde::de::DeserializeOwned>(suite: &str, name: &str) -> T {
    let value = suite
        .lines()
        .find_map(|line| line.strip_prefix(name))
        .expect("missing command fixture");
    serde_json::from_str(value.trim_matches('\'')).expect("invalid command fixture")
}

#[cfg(test)]
#[test]
fn rejects_changed_archive_readings_from_command_suite() {
    use sha2::{Digest, Sha256};

    let [original, modified, empty]: [String; 3] =
        fixture_json(admission_fixtures(), "ADMISSION_ARCHIVES = ");
    let identity = policy::Identity {
        module: b"D5.Example".to_vec(),
        environment: b"lean".to_vec(),
        input: b"compiler input".to_vec(),
    };
    let members = [identity.module.clone()];
    let required_sha = format!("{:x}", Sha256::digest(&original));
    for (archive, accepted) in [(original.clone(), true), (modified, false), (empty, false)] {
        let sha = format!("{:x}", Sha256::digest(&archive));
        assert_eq!(
            policy::allow_restore(
                &identity,
                &identity,
                &members,
                required_sha.as_bytes(),
                sha.as_bytes(),
                original.len() as u64,
                archive.len() as u64,
            ),
            accepted
        );
    }
}

#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fs::File;
#[cfg(not(verus_keep_ghost))]
use std::io::BufReader;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

type Environment = (String, Vec<String>, String);

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Request {
    module: String,
    environment: Environment,
    compiler_input: String,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Codec {
    type Fault;
    spec fn encoded(env:Environment)->Result<Vec<u8>, Self::Fault>;
    fn encode(env:&Environment)->(out:Result<Vec<u8>,Self::Fault>)
        ensures out==Self::encoded(*env);
    fn bytes(text:String)->(out:Vec<u8>)
        ensures out@==vstd::utf8::encode_utf8(text@);
}
spec fn identity_result<C:Codec>(q:Request,r:Result<policy::Identity,C::Fault>)->bool{
    match C::encoded(q.environment) {
        Err(e)=>r==Err(e),
        Ok(env)=>r matches Ok(id) && id.module@==vstd::utf8::encode_utf8(q.module@)
            && id.environment==env && id.input@==vstd::utf8::encode_utf8(q.compiler_input@),
    }
}
spec fn digest_bytes(b:Seq<u8>)->bool{
    b.len()==64 && forall|i:int|0<=i<b.len()==>(48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
}
#[cfg(not(verus_keep_ghost))]
trait Codec {
    type Fault;
    fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault>;
    fn bytes(text: String) -> Vec<u8>;
}

#[cfg(not(verus_keep_ghost))]
struct Native;
#[cfg(not(verus_keep_ghost))]
impl Codec for Native {
    type Fault = Box<dyn Error>;
    // verus-boundary 352251e12bd8e6aa4bf6bca2bbf6732031e360b933b437a6d41be9e0953fb62d Serialize the original three-part environment using compact serde JSON.
    fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault> {
        Ok(serde_json::to_vec(env)?)
    }
    // verus-boundary 0280137bd931355d4d1a6966ee5cb617b66431cf03704e2e3824161d3201669a Transfer the original UTF-8 buffer without re-encoding the string.
    fn bytes(text: String) -> Vec<u8> {
        text.into_bytes()
    }
}
impl Request {
    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures identity_result::<C>(self,r)))]
    fn identity<C: Codec>(self) -> Result<policy::Identity, C::Fault> {
        Ok(policy::Identity {
            module: C::bytes(self.module),
            environment: C::encode(&self.environment)?,
            input: C::bytes(self.compiler_input),
        })
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, PartialEq)]
struct Publication {
    schema: String,
    kind: String,
    version: String,
    source: String,
    mathlib: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Target {
    key: String,
    compiler_input: Option<String>,
    shard: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Shard {
    artifact_kind: String,
    members: Vec<String>,
    origins: Option<serde_json::Value>,
    group: Option<String>,
    bytes: u64,
    sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Index {
    #[serde(flatten)]
    publication: Publication,
    targets: BTreeMap<String, Target>,
    shards: BTreeMap<String, Shard>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerDag {
    environment: (String, Vec<String>, String),
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerPlan {
    #[serde(flatten)]
    publication: Publication,
    compiler_dag: CompilerDag,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct FileInput {
    kind: String,
    path: String,
    presence: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Observation {
    presence: String,
    sha256: String,
    length: u64,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct MeasuredFile {
    declaration: FileInput,
    observation: Observation,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CachePlan {
    schema: String,
    consumer: String,
    inputs: BTreeMap<String, serde_json::Value>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8cd4f4b03ebefc62793f73d8a82ca70c2bf41a0504986900cac84475cfac7797 Open the native path and deserialize a single JSON document through a buffered reader.
fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, Box<dyn Error>> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==digest_bytes(text.spec_bytes())))]
fn digest(text: &str) -> bool {
    let b = text.as_bytes();
    if b.len() != 64 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant b@==text.spec_bytes(),i<=b.len(),b.len()==64,
            forall |j:int|0<=j<i==>(48<=#[trigger] b@[j]<=57 || 97<=b@[j]<=102),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        let c = b[i];
        if !((b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f')) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!digest_bytes(b@));}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
fn admit(
    req: &Path,
    index: &Path,
    plan: &Path,
    observation: &Path,
) -> Result<(String, Index), Box<dyn Error>> {
    let request: Request = read(req)?;
    let index: Index = read(index)?;
    let compiler: CompilerPlan = read(plan)?;
    let cache: CachePlan = read(observation)?;
    if index.publication != compiler.publication
        || index.publication.schema != "lean-module-shards-v1"
        || index.publication.kind != "compiler"
        || index.publication.version.is_empty()
        || request.module.is_empty()
        || request.environment.0.is_empty()
        || !digest(&request.compiler_input)
    {
        return Err("invalid compiler publication or current module inputs".into());
    }
    if cache.schema != "chrono-cache-plan/v2" || cache.consumer != "lean.restore" {
        return Err("wrong Chrono cache plan".into());
    }
    let measured: MeasuredFile = serde_json::from_value(
        cache
            .inputs
            .get("shard")
            .ok_or("missing shard reading")?
            .clone(),
    )?;
    if measured.declaration.kind != "file"
        || measured.declaration.path != "shard.tar.gz"
        || measured.declaration.presence != "present"
        || measured.observation.presence != "present"
    {
        return Err("shard reading does not identify the staged archive".into());
    }
    let (module, target) = index
        .targets
        .get_key_value(&request.module)
        .ok_or("module missing from index")?;
    let shard = index
        .shards
        .get(&target.shard)
        .ok_or("shard missing from index")?;
    if shard.artifact_kind != "compiler" || !digest(&shard.sha256) {
        return Err("invalid compiler shard descriptor".into());
    }
    let published = Request {
        module: module.clone(),
        environment: compiler.compiler_dag.environment,
        compiler_input: target
            .compiler_input
            .as_ref()
            .unwrap_or(&target.key)
            .clone(),
    };
    let members: Vec<_> = shard
        .members
        .iter()
        .map(|s| s.as_bytes().to_vec())
        .collect();
    let module = request.module.clone();
    if !policy::allow_restore(
        &request.identity::<Native>()?,
        &published.identity::<Native>()?,
        &members,
        shard.sha256.as_bytes(),
        measured.observation.sha256.as_bytes(),
        shard.bytes,
        measured.observation.length,
    ) {
        return Err("compiler inputs, member or physical shard differ".into());
    }
    Ok((module, index))
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let paths: Vec<_> = std::env::args_os()
        .skip(1)
        .map(std::path::PathBuf::from)
        .collect();
    let result = match paths.as_slice() {
        [command, root, state, args @ ..]
            if matches!(
                command.to_str(),
                Some("actions-shard-restore-plan" | "actions-shard-install")
            ) =>
        {
            if !matches!(state.to_str(), Some("complete" | "resume")) {
                eprintln!("expected complete or resume shard state");
                return std::process::ExitCode::from(2);
            }
            let result = if command.as_os_str() == "actions-shard-install" {
                legacy_seed::runtime::checkout_install(root, state, args)
            } else {
                legacy_seed::runtime::checkout_plan(root, state, args)
            };
            match result {
                Ok(status) => return status,
                Err(error) => {
                    eprintln!("Actions shard {}: {error}", command.display());
                    return std::process::ExitCode::FAILURE;
                }
            }
        }
        [command, root, state] if command.as_os_str() == "actions-shard-identity" => {
            if !matches!(state.to_str(), Some("complete" | "resume")) {
                eprintln!("expected complete or resume shard state");
                return std::process::ExitCode::from(2);
            }
            match legacy_seed::runtime::checkout_identity(root, state) {
                Ok(identity) => println!("{identity}"),
                Err(error) => {
                    eprintln!("Actions shard identity: {error}");
                    return std::process::ExitCode::FAILURE;
                }
            }
            Ok(())
        }
        [command, index] if command.as_os_str() == "legacy-seed-key" => {
            match legacy_seed::runtime::validate(index) {
                Ok(key) => println!("{key}"),
                Err(error) => {
                    eprintln!("legacy seed: {error}");
                    return std::process::ExitCode::FAILURE;
                }
            }
            Ok(())
        }
        [command, root, name] if command.as_os_str() == "leaf-input" => {
            let resolved = serde_json::from_reader(std::io::stdin().lock())
                .map_err(Box::<dyn Error>::from)
                .and_then(|environment| {
                    leaf::input(root, name.to_str().ok_or("non-UTF8 module")?, &environment)
                });
            return match resolved {
                Ok(value) => {
                    println!("{value}");
                    std::process::ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("compiler input: {error}");
                    if error.is::<leaf::HeaderObservationError>() {
                        std::process::ExitCode::FAILURE
                    } else {
                        std::process::ExitCode::from(2)
                    }
                }
            };
        }
        [req, index, plan, observation] => admit(req, index, plan, observation).map(|_| ()),
        [
            command,
            req,
            index,
            plan,
            observation,
            archive,
            stage,
            destination,
            chrono,
        ] if command.as_os_str() == "install" => {
            admit(req, index, plan, observation).and_then(|(name, index)| {
                shard::install(&index, &name, archive, stage, destination, chrono)
            })
        }
        _ => {
            Err("usage: trureturing-compiler-cache REQUEST INDEX COMPILER_PLAN CHRONO_PLAN".into())
        }
    };
    match result {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("compiler restore: {error}");
            std::process::ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod admission_tests {
    use super::*;

    #[test]
    fn identity_binds_module_compact_environment_and_input_without_normalization() {
        let q = Request {
            module: "A.δ ".into(),
            environment: ("λ".into(), vec!["a\n".into(), "b".into()], "\"".into()),
            compiler_input: "x\0".into(),
        };
        let id = q.identity::<Native>().unwrap();
        assert_eq!(id.module, "A.δ ".as_bytes());
        assert_eq!(id.environment, r#"["λ",["a\n","b"],"\""]"#.as_bytes());
        assert_eq!(id.input, b"x\0");
    }

    #[test]
    fn identity_keeps_the_first_environment_encoding_error() {
        struct Broken;
        impl Codec for Broken {
            type Fault = &'static str;
            fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault> {
                assert_eq!(env.0, "lean");
                Err("encode")
            }
            fn bytes(s: String) -> Vec<u8> {
                assert_eq!(s, "A");
                s.into_bytes()
            }
        }
        let q = Request {
            module: "A".into(),
            environment: ("lean".into(), vec![], String::new()),
            compiler_input: "input".into(),
        };
        assert_eq!(q.identity::<Broken>().err(), Some("encode"));
    }
    #[test]
    fn digest_requires_exactly_sixty_four_lower_hex_bytes() {
        for n in [0, 1, 63, 64, 65, 128] {
            assert_eq!(digest(&"f".repeat(n)), n == 64);
        }
        assert!(!digest(&"é".repeat(32)));
        for i in 0..64 {
            let mut b = [b'0'; 64];
            for c in 0..=127 {
                b[i] = c;
                assert_eq!(
                    digest(std::str::from_utf8(&b).unwrap()),
                    b"0123456789abcdef".contains(&c),
                    "{i} {c}"
                );
            }
        }
    }
    #[test]
    fn read_preserves_open_and_json_errors_and_requires_the_original_environment_shape() {
        let dir = std::env::temp_dir().join(format!("lean-cache-admission-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let path = dir.join("request");
        assert_eq!(
            read::<Request>(&path)
                .err()
                .unwrap()
                .downcast_ref::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::NotFound
        );
        for body in [
            r#"{"module":"D","environment":["x",[]],"compiler_input":"y"}"#,
            r#"{"module":"D","environment":["x",[],""],"compiler_input":"y"} {}"#,
        ] {
            std::fs::write(&path, body).unwrap();
            assert!(
                read::<Request>(&path)
                    .err()
                    .unwrap()
                    .is::<serde_json::Error>()
            );
        }
        std::fs::write(
            &path,
            br#"{"module":"D","environment":["x",[],""],"compiler_input":"y"}"#,
        )
        .unwrap();
        let q: Request = read(&path).unwrap();
        assert_eq!((q.module, q.compiler_input), ("D".into(), "y".into()));
        std::fs::remove_file(&path).unwrap();
        std::fs::remove_dir(&dir).unwrap();
    }
}
