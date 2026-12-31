#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(test)]
fn header_fixtures() -> &'static str {
    include_str!("../tests/leaf.py")
}

#[cfg(test)]
#[test]
fn accepts_only_the_ordinary_header_from_the_command_suite() {
    let mut imports: Vec<Import> = crate::fixture_json(header_fixtures(), "IMPLICIT_IMPORTS = ");
    assert!(ordinary_header(0, false, &imports));
    assert!(!ordinary_header(0, true, &imports));
    assert!(!ordinary_header(1, false, &imports));
    imports.reverse();
    assert!(!ordinary_header(0, false, &imports));
    imports.pop();
    assert!(!ordinary_header(0, false, &imports));
}

#[cfg(not(verus_keep_ghost))]
use {
    crate::module_settings::{project, rows},
    serde::Deserialize,
    serde_json::{Value, json},
    sha2::{Digest, Sha256},
    std::{
        error::Error,
        fs,
        io::Write,
        path::Path,
        process::{Command, Stdio},
    },
};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct HeaderReadings {
    imports: [HeaderReading; 1],
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct HeaderReading {
    errors: Vec<String>,
    result: Option<Header>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "camelCase"))]
struct Header {
    is_module: bool,
    imports: Vec<Import>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
enum ImportName {
    Init,
    #[cfg_attr(not(verus_keep_ghost), serde(other))]
    Other,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "camelCase"))]
struct Import {
    module: ImportName,
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn implicit_init_spec(import: &Import, is_meta: bool) -> bool {
        import.module == ImportName::Init && import.is_meta == is_meta
            && import.is_exported && !import.import_all
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == implicit_init_spec(import, is_meta)))]
fn implicit_init(import: &Import, is_meta: bool) -> bool {
    matches!(import.module, ImportName::Init)
        && import.is_meta == is_meta
        && import.is_exported
        && !import.import_all
}

// Lean's ordinary header inserts a runtime and a meta Init before any explicit
// imports. A plain prelude removes both and cannot use a meta import.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    error_count == 0 && !is_module && imports@.len() == 2
        && implicit_init_spec(&imports@[0], false) && implicit_init_spec(&imports@[1], true)
)))]
fn ordinary_header(error_count: usize, is_module: bool, imports: &[Import]) -> bool {
    error_count == 0
        && !is_module
        && imports.len() == 2
        && implicit_init(&imports[0], false)
        && implicit_init(&imports[1], true)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub(crate) struct HeaderObservationError(Box<dyn Error>);

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for HeaderObservationError {
    // verus-boundary 783b705d97b1d83a31a189ad3b0bf49f792c456fee19f2ecc338556c7fe563ca Render the native Lean header error with the existing diagnostic prefix.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "could not observe the source header: {}", self.0)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Error for HeaderObservationError {}

type Fallible<T, E> = std::result::Result<T, E>;

#[cfg(verus_keep_ghost)]
verus! {
trait HeaderReader: Sized {
    type Fault;
    type Child;
    type Output;
    spec fn started(&self, program:Seq<char>, flags:[&str;2])->Fallible<Self::Child,Self::Fault>;
    spec fn closed(child:Self::Child, bytes:Seq<u8>)->(Self::Child,Fallible<(),Self::Fault>);
    spec fn waited(child:Self::Child)->Fallible<Self::Output,Self::Fault>;
    spec fn ok(output:&Self::Output)->bool;
    spec fn diagnostic(output:&Self::Output)->Self::Fault;
    spec fn decoded(output:&Self::Output)->Fallible<HeaderReading,Self::Fault>;
    fn spawn(&self, program:&str, flags:[&str;2])->(r:Fallible<Self::Child,Self::Fault>)
        ensures r==self.started(program@, flags);
    fn write_and_close(child:&mut Self::Child,body:&[u8])->(r:Fallible<(),Self::Fault>)
        ensures (*final(child),r)==Self::closed(*old(child),body@);
    fn wait(child:Self::Child)->(r:Fallible<Self::Output,Self::Fault>) ensures r==Self::waited(child);
    fn success(output:&Self::Output)->(r:bool) ensures r==Self::ok(output);
    fn status_error(output:&Self::Output)->(e:Self::Fault) ensures e==Self::diagnostic(output);
    fn decode(output:&Self::Output)->(r:Fallible<HeaderReading,Self::Fault>) ensures r==Self::decoded(output);
}
spec fn header_outcome<H:HeaderReader>(host:&H,body:Seq<u8>)->Fallible<HeaderReading,H::Fault>{
    match host.started("lean"@,["--deps-json","/dev/stdin"]){
        Err(e)=>Err(e),
        Ok(child)=>{
            let (closed,write)=H::closed(child,body);
            match H::waited(closed){
                Err(e)=>Err(e),
                Ok(output)=>if !H::ok(&output){Err(H::diagnostic(&output))}
                    else{match write {Err(e)=>Err(e),Ok(())=>H::decoded(&output)}},
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait HeaderReader: Sized {
    type Fault;
    type Child;
    type Output;
    fn spawn(&self, program: &str, flags: [&str; 2]) -> Fallible<Self::Child, Self::Fault>;
    fn write_and_close(child: &mut Self::Child, body: &[u8]) -> Fallible<(), Self::Fault>;
    fn wait(child: Self::Child) -> Fallible<Self::Output, Self::Fault>;
    fn success(output: &Self::Output) -> bool;
    fn status_error(output: &Self::Output) -> Self::Fault;
    fn decode(output: &Self::Output) -> Fallible<HeaderReading, Self::Fault>;
}

#[cfg(not(verus_keep_ghost))]
struct Checkout<'a>(&'a Path);
#[cfg(not(verus_keep_ghost))]
impl HeaderReader for Checkout<'_> {
    type Fault = Box<dyn Error>;
    type Child = std::process::Child;
    type Output = std::process::Output;
    // verus-boundary ec4aca08c9cb9534f708eaa23031b7db2c158de1f5fa2e26b1d36c352dc65f81 Start the supplied command in the checkout with three piped streams.
    fn spawn(&self, program: &str, flags: [&str; 2]) -> Result<Self::Child> {
        Ok(Command::new(program)
            .args(flags)
            .current_dir(self.0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?)
    }
    // verus-boundary bd118f08814effacab39cea4e2651c4553018fba49e69a556b28078d66e9e1c8 Take the piped stdin, write the source bytes and drop it even on failure.
    fn write_and_close(child: &mut Self::Child, body: &[u8]) -> Result<()> {
        Ok(child.stdin.take().unwrap().write_all(body)?)
    }
    // verus-boundary d0996c6e1b7667b6eab521fae39077726d3140850e83f5cada2089d93080058b Collect the child status and both output streams with wait_with_output.
    fn wait(child: Self::Child) -> Result<Self::Output> {
        Ok(child.wait_with_output()?)
    }
    // verus-boundary e7c7629659b0210baa2967a166b631308f481370056b9aa407cb136a93263a30 Read the platform success flag from the collected exit status.
    fn success(output: &Self::Output) -> bool {
        output.status.success()
    }
    // verus-boundary 0c90fdbd7ad3c7a6d997724b7e2edb45f9d319e923f47da7feb79f76961b0414 Format the native exit status and trimmed lossy stderr diagnostic.
    fn status_error(output: &Self::Output) -> Self::Fault {
        format!(
            "Lean header reader exited {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into()
    }
    // verus-boundary 6a79b2001d1b9f1bedb44926720527a72e7d14154dfcf47bb08f9e8cac09559b Decode the single reading from stdout using the original serde schema.
    fn decode(output: &Self::Output) -> Result<HeaderReading> {
        let HeaderReadings { imports: [reading] } = serde_json::from_slice(&output.stdout)?;
        Ok(reading)
    }
}

// The parser sees the same source bytes as the key. Always close stdin and
// wait before propagating a write error, so a failed parser keeps its diagnosis.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==header_outcome(host,body@),))]
fn read_header<H: HeaderReader>(host: &H, body: &[u8]) -> Fallible<HeaderReading, H::Fault> {
    let mut child = host.spawn("lean", ["--deps-json", "/dev/stdin"])?;
    let written = H::write_and_close(&mut child, body);
    let output = H::wait(child)?;
    if !H::success(&output) {
        return Err(H::status_error(&output));
    }
    written?;
    H::decode(&output)
}

const NON_ASCII: &str = "non-ASCII package input requires the general compiler reader";

#[cfg(verus_keep_ghost)]
verus! {
trait Record:Sized {
    type Fault;
    spec fn encoded(&self)->Fallible<Vec<u8>,Self::Fault>;
    spec fn hash(data:Seq<u8>)->String;
    spec fn rejected(reason:Seq<char>)->Self::Fault;
    fn encode(&self)->(out:Fallible<Vec<u8>,Self::Fault>) ensures out==self.encoded();
    fn digest(data:&[u8])->(out:String) ensures out==Self::hash(data@);
    fn failure(reason:&'static str)->(e:Self::Fault) ensures e==Self::rejected(reason@);
}
spec fn ascii(data:Seq<u8>)->bool{
    forall|i:int|0<=i<data.len() ==> (#[trigger]data[i])<128
}
spec fn hashed<V:Record>(record:&V)->Fallible<String,V::Fault>{
    match record.encoded(){
        Err(e)=>Err(e),
        Ok(bytes)=>if ascii(bytes@){Ok(V::hash(bytes@))}else{Err(V::rejected(NON_ASCII@))},
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Record: Sized {
    type Fault;
    fn encode(&self) -> Fallible<Vec<u8>, Self::Fault>;
    fn digest(data: &[u8]) -> String;
    fn failure(reason: &'static str) -> Self::Fault;
}
#[cfg(not(verus_keep_ghost))]
impl Record for Value {
    type Fault = Box<dyn Error>;
    // verus-boundary 8fbcbacbee89177db3e86b694de695332eb7f04d028ff098e3ce726fae354ae1 Serialize the original compact JSON representation with serde_json.
    fn encode(&self) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(self)?)
    }
    // verus-boundary a156c1aebf2879f1567e9d829cbf17aae8d0d474135030f1ab90968975f1069b Call the existing SHA-256 library and format the lowercase digest.
    fn digest(data: &[u8]) -> String {
        format!("{:x}", Sha256::digest(data))
    }
    // verus-boundary 4780bc1055f100b1d1ec62ef467874c066ee325c5391eea9cc38db1c263c4d96 Convert the supplied static message into the native error type.
    fn failure(reason: &'static str) -> Self::Fault {
        reason.into()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ascii(data@),))]
fn is_ascii(data: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=data.len(),forall|k:int|0<=k<i ==> (#[trigger]data@[k])<128,
        decreases data.len()-i,
    ))]
    while i < data.len() {
        if data[i] >= 128 {
            #[cfg(verus_keep_ghost)]
            proof! {assert(data@[i as int]>=128);}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==hashed(record),))]
fn key<V: Record>(record: &V) -> Fallible<String, V::Fault> {
    let bytes = record.encode()?;
    if !is_ascii(&bytes) {
        return Err(V::failure(NON_ASCII));
    }
    Ok(V::digest(&bytes))
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn input(root: &Path, name: &str, environment: &Value) -> Result<Value> {
    if name.split('.').any(|segment| {
        segment.is_empty()
            || segment.as_bytes()[0].is_ascii_digit()
            || !segment
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_')
    }) {
        return Err("invalid Lean module name".into());
    }
    let source = format!("{}.lean", name.replace('.', "/"));
    let body = fs::read(root.join(&source))?;
    if root.join("lakefile.lean").exists() {
        return Err("module needs general input resolution".into());
    }
    let HeaderReading { errors, result } =
        read_header(&Checkout(root), &body).map_err(HeaderObservationError)?;
    if !result
        .is_some_and(|header| ordinary_header(errors.len(), header.is_module, &header.imports))
    {
        return Err("Lean header needs general input resolution".into());
    }
    let cfg: toml::Value = toml::from_str(&fs::read_to_string(root.join("lakefile.toml"))?)?;
    let cfg = serde_json::to_value(cfg)?;
    if cfg["name"] != "trureturing" {
        return Err("module needs another package owner".into());
    }
    let mut lock: Value = crate::read(&root.join("lake-manifest.json"))?;
    let packages = lock
        .as_object_mut()
        .and_then(|v| v.remove("packages"))
        .ok_or("missing Lake packages")?;
    let mut packages = packages.as_array().ok_or("invalid Lake packages")?.clone();
    if packages.iter().any(|p| p["name"].as_str().is_none()) {
        return Err("invalid package name".into());
    }
    packages.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
    if packages.windows(2).any(|p| p[0]["name"] == p[1]["name"]) {
        return Err("duplicate resolved package".into());
    }
    let packages: Vec<_> = packages.iter().filter(|p| p["type"] == "path").collect();
    let requirements: Vec<_> = rows(&cfg, "require")?
        .iter()
        .filter(|r| r["path"].as_str().is_some_and(|p| !p.is_empty()))
        .collect();
    let pin = key(&json!([lock, packages, requirements]))?;
    let (selected, custom) = project(&cfg, name)?;
    if custom {
        return Err("custom Lake options require the general compiler reader".into());
    }
    let settings = key(&selected)?;
    let input = key(&json!([
        environment,
        "trureturing",
        pin,
        source,
        ".",
        settings,
        format!("{:x}", Sha256::digest(body)),
        []
    ]))?;
    Ok(json!({"source":source,"compiler_input":input}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;

    struct Reader {
        fail: u8,
    }
    struct Child {
        fail: u8,
        closed: bool,
    }
    impl HeaderReader for Reader {
        type Fault = &'static str;
        type Child = Child;
        type Output = u8;
        fn spawn(&self, program: &str, flags: [&str; 2]) -> Fallible<Child, Self::Fault> {
            assert_eq!(program, "lean");
            assert_eq!(flags, ["--deps-json", "/dev/stdin"]);
            if self.fail & 1 != 0 {
                return Err("spawn");
            }
            Ok(Child {
                fail: self.fail,
                closed: false,
            })
        }
        fn write_and_close(child: &mut Child, body: &[u8]) -> Fallible<(), Self::Fault> {
            assert_eq!(body, b"\xff--a\r\n");
            assert!(!child.closed);
            child.closed = true;
            if child.fail & 2 != 0 {
                Err("write")
            } else {
                Ok(())
            }
        }
        fn wait(child: Child) -> Fallible<u8, Self::Fault> {
            assert!(child.closed);
            if child.fail & 4 != 0 {
                Err("wait")
            } else {
                Ok(child.fail)
            }
        }
        fn success(out: &u8) -> bool {
            out & 8 == 0
        }
        fn status_error(out: &u8) -> Self::Fault {
            assert_ne!(out & 8, 0);
            "status"
        }
        fn decode(out: &u8) -> Fallible<HeaderReading, Self::Fault> {
            assert_eq!(out & 15, 0);
            if out & 16 != 0 {
                Err("decode")
            } else {
                Ok(HeaderReading {
                    errors: vec![],
                    result: None,
                })
            }
        }
    }
    #[test]
    fn header_uses_the_exact_source_and_waits_after_closing_even_on_write_failure() {
        for (fail, expected) in [
            (0, None),
            (31, Some("spawn")),
            (2, Some("write")),
            (4, Some("wait")),
            (16, Some("decode")),
        ] {
            assert_eq!(
                read_header(&Reader { fail }, b"\xff--a\r\n").err(),
                expected
            );
        }
    }
    #[test]
    fn header_wait_status_write_and_decode_failures_have_distinct_priority() {
        for (fail, expected) in [(30, "wait"), (26, "status"), (18, "write"), (24, "status")] {
            assert_eq!(
                read_header(&Reader { fail }, b"\xff--a\r\n").err(),
                Some(expected)
            );
        }
    }
    fn output(status: i32, stdout: &[u8]) -> std::process::Output {
        std::process::Output {
            status: std::process::ExitStatus::from_raw(status << 8),
            stdout: stdout.to_vec(),
            stderr: b"  nope\xff \n".to_vec(),
        }
    }
    #[test]
    fn header_observation_keeps_the_typed_error_status_and_trimmed_stderr() {
        let out = output(7, b"invalid");
        assert!(!Checkout::success(&out));
        let e: Box<dyn Error> = Box::new(HeaderObservationError(Checkout::status_error(&out)));
        assert!(e.is::<HeaderObservationError>());
        assert_eq!(
            e.to_string(),
            "could not observe the source header: Lean header reader exited exit status: 7: nope�"
        );
    }
    #[test]
    fn header_decoding_requires_one_record_but_accepts_parser_errors_without_a_result() {
        let raw = br#"{"imports":[{"errors":["unclosed"]}]}"#;
        let out = output(0, raw);
        assert!(Checkout::success(&out));
        let r = Checkout::decode(&out).unwrap();
        assert_eq!(r.errors, ["unclosed"]);
        assert!(r.result.is_none());
        for invalid in [
            b"invalid".as_slice(),
            br#"{"imports":[]}"#,
            br#"{"imports":[{"errors":[]},{"errors":[]}]}"#,
            br#"{"imports":[{}]}"#,
        ] {
            assert!(Checkout::decode(&output(0, invalid)).is_err());
        }
    }

    #[test]
    fn key_checks_every_byte_including_the_boundary_and_escaped_control_characters() {
        assert!(is_ascii(b""));
        for b in 0..=255u8 {
            assert_eq!(is_ascii(&[b'x', b, 0]), b <= 127);
        }
        let bytes = br#"{"a":[true,3],"b":"\n"}"#;
        let value = json!({"b":"\n","a":[true,3]});
        assert_eq!(key(&value).unwrap(), format!("{:x}", Sha256::digest(bytes)));
        assert_eq!(
            key(&json!({"k":"é"})).unwrap_err().to_string(),
            "non-ASCII package input requires the general compiler reader"
        );
    }
    #[test]
    fn key_keeps_the_encoder_error_and_skips_hashing_invalid_input() {
        struct Sample(bool);
        impl Record for Sample {
            type Fault = &'static str;
            fn encode(&self) -> Fallible<Vec<u8>, Self::Fault> {
                if self.0 {
                    Ok(vec![128])
                } else {
                    Err("encoding failed")
                }
            }
            fn digest(_: &[u8]) -> String {
                panic!("unexpected digest")
            }
            fn failure(reason: &'static str) -> Self::Fault {
                reason
            }
        }
        assert_eq!(key(&Sample(false)), Err("encoding failed"));
        assert_eq!(key(&Sample(true)), Err(NON_ASCII));
    }
}
