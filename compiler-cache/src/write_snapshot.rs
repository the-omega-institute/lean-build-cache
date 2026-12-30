//! The checkout supplies staged archives and observes the remote draft, recovery and final read-back.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer_script() -> &'static str {
    include_str!("../write_snapshot.py")
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(
    not(verus_keep_ghost),
    serde(tag = "observed", rename_all = "snake_case", deny_unknown_fields)
)]
enum Observation {
    Staged {
        tag: String,
        bytes: u64,
    },
    Draft {
        tag: String,
        id: u64,
        draft: bool,
    },
    Scoped {
        modules: u64,
        bytes: u64,
        identical: bool,
    },
    Restored {
        installed: bool,
    },
    Published {
        tag: String,
        draft: bool,
        confirmed: bool,
        physical: bool,
        previous: String,
    },
}

const LOST: &str = "verification writer lost its observation";
type Reply<P, T> = Result<T, <P as Port>::Error>;

#[cfg(verus_keep_ghost)]
verus! {
trait Port:Sized{
    type Error;
    spec fn written(self,text:Seq<char>)->(Self,Reply<Self,()>);
    spec fn flushed(self)->(Self,Reply<Self,()>);
    fn write_line(&mut self,command:&str)->(r:Reply<Self,()>)
        ensures (*final(self),r)==old(self).written(command@.push('\n'));
    fn flush(&mut self)->(r:Reply<Self,()>)
        ensures (*final(self),r)==old(self).flushed();
    spec fn line(self)->(Self,Reply<Self,(usize,String)>);
    spec fn decoded(text:Seq<char>)->Reply<Self,Observation>;
    spec fn message(text:Seq<char>)->Self::Error;
    fn read(&mut self)->(r:Reply<Self,(usize,String)>) ensures (*final(self),r)==old(self).line();
    fn decode(text:&str)->(r:Reply<Self,Observation>) ensures r==Self::decoded(text@);
    fn error(text:&'static str)->(e:Self::Error) ensures e==Self::message(text@);
}
spec fn received<P:Port>(p:P)->(P,Reply<P,Observation>){
    let (next,r)=p.line();
    (next,match r{
        Err(e)=>Err(e),
        Ok((n,text))=>if n==0 {Err(P::message(LOST@))} else {P::decoded(text@)},
    })
}
}
#[cfg(not(verus_keep_ghost))]
trait Port: Sized {
    type Error;
    fn write_line(&mut self, command: &str) -> Reply<Self, ()>;
    fn flush(&mut self) -> Reply<Self, ()>;
    fn read(&mut self) -> Reply<Self, (usize, String)>;
    fn decode(text: &str) -> Reply<Self, Observation>;
    fn error(text: &'static str) -> Self::Error;
}

// The observer waits for a command after every line, including the first.
// A log record is not an observation and must fail at this line.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(p),r)==received(*old(p))))]
fn receive<P: Port>(p: &mut P) -> Reply<P, Observation> {
    let (count, line) = p.read()?;
    if count == 0 {
        return Err(P::error(LOST));
    }
    P::decode(line.as_str())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn sent<P:Port>(p:P,command:Seq<char>)->(P,Reply<P,()>){
    let (p,r)=p.written(command.push('\n'));
    match r{
        Err(e)=>(p,Err(e)),
        Ok(())=>p.flushed(),
    }
}
}
// Commands are bare lines. Each must reach the peer before we read again.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(p),r)==sent(*old(p),command@)))]
fn send<P: Port>(p: &mut P, command: &str) -> Reply<P, ()> {
    p.write_line(command)?;
    p.flush()
}

const EXPECT_STAGE: &str = "expected the staged verification snapshot";
const EMPTY_STAGE: &str = "empty staged verification snapshot";
#[cfg(verus_keep_ghost)]
verus! {
spec fn delivered<P:Port,T>(p:P,command:Seq<char>,value:T)->(P,Reply<P,T>){
    let (p,r)=sent(p,command);
    (p,match r{Ok(())=>Ok(value),Err(e)=>Err(e)})
}
spec fn staged<P:Port>(p:P)->(P,Reply<P,(String,u64)>){
    let (p,r)=received(p);
    match r{
        Err(e)=>(p,Err(e)),
        Ok(Observation::Staged{tag,bytes})=>if tag@.len()==0 || bytes==0{
            (p,Err(P::message(EMPTY_STAGE@)))
        }else{delivered(p,"upload-draft"@,(tag,bytes))},
        Ok(_)=>(p,Err(P::message(EXPECT_STAGE@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(p),r)==staged(*old(p))))]
fn stage<P: Port>(p: &mut P) -> Reply<P, (String, u64)> {
    let Observation::Staged {
        tag,
        bytes: archive,
    } = receive(p)?
    else {
        return Err(P::error(EXPECT_STAGE));
    };
    if tag.is_empty() || archive == 0 {
        return Err(P::error(EMPTY_STAGE));
    }
    send(p, "upload-draft")?;
    Ok((tag, archive))
}

const EXPECT_DRAFT: &str = "expected the uploaded Release draft";
const NO_DRAFT: &str = "uploaded Release draft identity is unavailable";
#[cfg(verus_keep_ghost)]
verus! {
spec fn identified<P:Port>(p:P,expected:Seq<u8>)->(P,Reply<P,bool>){
    let (p,r)=received(p);
    match r{
        Err(e)=>(p,Err(e)),
        Ok(Observation::Draft{tag,id,draft})=>
            if draft && id>0 && expected==vstd::utf8::encode_utf8(tag@){
                delivered(p,"restore-scoped"@,true)
            }else{(p,Err(P::message(NO_DRAFT@)))},
        Ok(_)=>(p,Err(P::message(EXPECT_DRAFT@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(p),r)==identified(*old(p),expected@)
))]
fn draft<P: Port>(p: &mut P, expected: &[u8]) -> Reply<P, bool> {
    let Observation::Draft {
        id,
        tag: actual,
        draft,
    } = receive(p)?
    else {
        return Err(P::error(EXPECT_DRAFT));
    };
    let identified = crate::publication_policy::verification_draft(
        expected,
        actual.as_str().as_bytes(),
        id,
        draft,
    );
    if !identified {
        return Err(P::error(NO_DRAFT));
    }
    send(p, "restore-scoped")?;
    Ok(identified)
}

const EXPECT_SCOPED: &str = "expected the scoped verification restore";
const NOT_SUBSET: &str = "indexed verification did not restore a strict subset";
const DIFFERENT: &str = "scoped restore bytes differ from the producer";
#[cfg(verus_keep_ghost)]
verus! {
spec fn scoped_result<P:Port>(p:P,archive:u64)->(P,Reply<P,(u64,u64,bool)>){
    let (p,r)=received(p);
    match r{
        Err(e)=>(p,Err(e)),
        Ok(Observation::Scoped{modules,bytes,identical})=>
            if modules==0 || bytes==0 || bytes>=archive{(p,Err(P::message(NOT_SUBSET@)))}
            else if !identical{(p,Err(P::message(DIFFERENT@)))}
            else{delivered(p,"restore-full"@,(modules,bytes,true))},
        Ok(_)=>(p,Err(P::message(EXPECT_SCOPED@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(p),r)==scoped_result(*old(p),archive)
))]
fn scoped<P: Port>(p: &mut P, archive: u64) -> Reply<P, (u64, u64, bool)> {
    let Observation::Scoped {
        modules,
        bytes,
        identical,
    } = receive(p)?
    else {
        return Err(P::error(EXPECT_SCOPED));
    };
    if modules == 0 || bytes == 0 || bytes >= archive {
        return Err(P::error(NOT_SUBSET));
    }
    if !identical {
        return Err(P::error(DIFFERENT));
    }
    send(p, "restore-full")?;
    Ok((modules, bytes, identical))
}

const EXPECT_FULL: &str = "expected the full verification restore";
const NOT_INSTALLED: &str = "native verification did not install the remote build";
#[cfg(verus_keep_ghost)]
verus! {
spec fn promoted<P:Port>(p:P,identified:bool,modules:u64,bytes:u64,archive:u64,identical:bool)->(P,Reply<P,()>){
    let (p,r)=received(p);
    match r{
        Err(e)=>(p,Err(e)),
        Ok(Observation::Restored{installed})=>
            if identified && modules>0 && bytes>0 && bytes<archive && identical && installed{
                sent(p,"promote"@)
            }else{(p,Err(P::message(NOT_INSTALLED@)))},
        Ok(_)=>(p,Err(P::message(EXPECT_FULL@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(p),r)==promoted(*old(p),identified,modules,bytes,archive,identical)
))]
fn promote<P: Port>(
    p: &mut P,
    identified: bool,
    modules: u64,
    bytes: u64,
    archive: u64,
    identical: bool,
) -> Reply<P, ()> {
    let Observation::Restored { installed } = receive(p)? else {
        return Err(P::error(EXPECT_FULL));
    };
    if !crate::publication_policy::promote_verification(
        identified, modules, bytes, archive, identical, installed,
    ) {
        return Err(P::error(NOT_INSTALLED));
    }
    send(p, "promote")
}

const EXPECT_PUBLISHED: &str = "expected the published snapshot read-back";
const NOT_PUBLISHED: &str = "new snapshot is not readable as published";
#[cfg(verus_keep_ghost)]
verus! {
spec fn read_back<P:Port>(p:P,expected:Seq<u8>)->(P,Reply<P,()>){
    let (p,r)=received(p);
    match r{
        Err(e)=>(p,Err(e)),
        Ok(Observation::Published{tag,draft,confirmed,physical,previous})=>
            if !confirmed || draft || expected!=vstd::utf8::encode_utf8(tag@){
                (p,Err(P::message(NOT_PUBLISHED@)))
            }else if physical && vstd::utf8::encode_utf8(previous@).len()>0{
                sent(p,"retire"@)
            }else{sent(p,"finish"@)},
        Ok(_)=>(p,Err(P::message(EXPECT_PUBLISHED@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(p),r)==read_back(*old(p),expected@)
))]
fn published<P: Port>(p: &mut P, expected: &[u8]) -> Reply<P, ()> {
    let Observation::Published {
        tag: actual,
        draft,
        confirmed,
        physical,
        previous,
    } = receive(p)?
    else {
        return Err(P::error(EXPECT_PUBLISHED));
    };
    if !confirmed
        || draft
        || !crate::publication_policy::equal_bytes(expected, actual.as_str().as_bytes())
    {
        return Err(P::error(NOT_PUBLISHED));
    }
    let retire = crate::publication_policy::retire_verification(
        expected,
        actual.as_str().as_bytes(),
        draft,
        confirmed,
        physical,
        previous.as_str().as_bytes(),
    );
    send(p, if retire { "retire" } else { "finish" })
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn transaction<P:Port>(p:P)->(P,Reply<P,()>){
    let (p,r)=staged(p);
    match r{
        Err(e)=>(p,Err(e)),
        Ok((tag,archive))=>{
            let expected=vstd::utf8::encode_utf8(tag@);
            let (p,r)=identified(p,expected);
            match r{
                Err(e)=>(p,Err(e)),
                Ok(known)=>{
                    let (p,r)=scoped_result(p,archive);
                    match r{
                        Err(e)=>(p,Err(e)),
                        Ok((modules,bytes,same))=>{
                            let (p,r)=promoted(p,known,modules,bytes,archive,same);
                            match r{
                                Err(e)=>(p,Err(e)),
                                Ok(())=>read_back(p,expected),
                            }
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(p),r)==transaction(*old(p))
))]
fn sequence<P: Port>(p: &mut P) -> Reply<P, ()> {
    let (tag, archive) = stage(p)?;
    let expected = tag.as_str().as_bytes();
    let identified = draft(p, expected)?;
    let (modules, bytes, identical) = scoped(p, archive)?;
    promote(p, identified, modules, bytes, archive, identical)?;
    published(p, expected)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use std::ffi::OsString;
    use std::io::{self, BufRead, Write};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, ExitCode};

    struct Wire<R, W> {
        input: R,
        output: W,
    }
    impl<R: BufRead, W: Write> Port for Wire<R, W> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary ce28605c06c8e092ca2cb5d6108a24a1fc5075d144cd28e4175549dbafda1a89 Read one UTF-8 line into a fresh buffer and return the native count and text.
        fn read(&mut self) -> Reply<Self, (usize, String)> {
            let mut line = String::new();
            let count = self.input.read_line(&mut line)?;
            Ok((count, line))
        }
        // verus-boundary 1a40e99a7d9eaae35761843713500231743188c1bfb28188171a6999cf37b31b Decode the complete line using the original tagged enum with deny_unknown_fields.
        fn decode(text: &str) -> Reply<Self, Observation> {
            Ok(serde_json::from_str(text)?)
        }
        // verus-boundary 00a2cc667d9709f3fc8c52a435c3b37f41b11408a7be7034eceb4b81d8216737 Box the supplied diagnostic unchanged.
        fn error(text: &'static str) -> Self::Error {
            text.into()
        }
        // verus-boundary 3e1b91139496bf37cc8df2a5321a0e5297ff91d171819ce9ebe7297e44a0f360 Write one literal command and one LF through the original writeln! call.
        fn write_line(&mut self, command: &str) -> Reply<Self, ()> {
            Ok(writeln!(self.output, "{command}")?)
        }
        // verus-boundary 3d7f19c951b7c85fd681e04da108ce1630175d843c7e812dac0f13607ef7317d Forward the output stream's flush result without retrying.
        fn flush(&mut self) -> Reply<Self, ()> {
            Ok(self.output.flush()?)
        }
    }

    // verus-boundary e71fb22444524d0d00133ca8df8ece649485e88a10c0c67b439e910ceec8db0a Bind the original standard stream locks to the verified five-observation sequence.
    fn native_sequence() -> Result<(), Box<dyn std::error::Error>> {
        let mut wire = Wire {
            input: io::stdin().lock(),
            output: io::stdout().lock(),
        };
        super::sequence(&mut wire)
    }

    pub fn run(args: &[OsString], internal: bool) -> ExitCode {
        if internal && args.is_empty() {
            return match native_sequence() {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            };
        }
        let [root, reference, source] = args else {
            eprintln!("publish-verified-indexed requires REPOSITORY SOURCE_REF SOURCE_SHA");
            return ExitCode::from(2);
        };
        if internal {
            return ExitCode::from(2);
        }
        let executable = match std::env::current_exe() {
            Ok(path) => path,
            Err(error) => {
                eprintln!("{error}");
                return ExitCode::from(2);
            }
        };
        let error = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer_script()])
            .arg(executable)
            .args([root, reference, source])
            .exec();
        eprintln!("could not run verification snapshot observations: {error}");
        ExitCode::from(2)
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn wire(input: &[u8]) -> Wire<&[u8], Vec<u8>> {
            Wire {
                input,
                output: vec![],
            }
        }
        #[test]
        fn receive_reads_one_strict_observation_without_skipping_logs_or_invalid_records() {
            let next = b"{\"observed\":\"restored\",\"installed\":true}";
            for bad in [
                "\n",
                "{\"log\":\"progress\"}\n",
                "{\"observed\":\"restored\",\"installed\":true,\"log\":\"extra\"}\n",
                "{\"observed\":\"staged\",\"tag\":\"name\",\"bytes\":-1}\n",
                "{\"observed\":\"restored\",\"installed\":1}\n",
                "{\"observed\":\"restored\",\"installed\":false,\"installed\":true}\n",
                "{\"observed\":\"restored\"}\n",
                "{\"observed\":\"restored\",\"installed\":true} {}\n",
                "{\"observed\":\"Restored\",\"installed\":true}\n",
            ] {
                let bytes = [bad.as_bytes(), next.as_slice()].concat();
                let mut io = wire(&bytes);
                let err = receive(&mut io).err().unwrap();
                assert!(err.downcast_ref::<serde_json::Error>().is_some(), "{err}");
                assert_eq!(io.input, next.as_slice());
                assert!(matches!(
                    receive(&mut io),
                    Ok(Observation::Restored { installed: true })
                ));
            }
        }
        #[test]
        fn receive_distinguishes_eof_from_invalid_utf8_and_accepts_a_final_unterminated_line() {
            let mut io=wire(b"{\"observed\":\"staged\",\"tag\":\"x\",\"bytes\":1}\r\n{\"observed\":\"restored\",\"installed\":false}");
            assert!(matches!(receive(&mut io),Ok(Observation::Staged{tag,bytes:1}) if tag=="x"));
            assert!(matches!(
                receive(&mut io),
                Ok(Observation::Restored { installed: false })
            ));
            assert_eq!(
                receive(&mut io).err().unwrap().to_string(),
                "verification writer lost its observation"
            );
            let err = receive(&mut wire(b"\xff\n")).err().unwrap();
            assert_eq!(
                err.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::InvalidData
            );
        }
        #[derive(Default)]
        struct Output {
            bytes: Vec<u8>,
            flushes: Vec<usize>,
            write_fail: bool,
            flush_fail: Option<usize>,
        }
        impl Write for Output {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                if self.write_fail {
                    return Err(io::Error::other("write failed"));
                }
                self.bytes.extend_from_slice(buf);
                Ok(buf.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                self.flushes.push(self.bytes.len());
                if self.flush_fail == Some(self.flushes.len()) {
                    return Err(io::Error::other("flush failed"));
                }
                Ok(())
            }
        }
        fn stream(input: &[u8]) -> Wire<&[u8], Output> {
            Wire {
                input,
                output: Output::default(),
            }
        }
        #[test]
        fn send_writes_bare_commands_with_one_lf_and_flushes_each_line() {
            let mut io = stream(b"unread");
            send(&mut io, "upload-draft").unwrap();
            send(&mut io, "restore-scoped").unwrap();
            assert_eq!(io.output.bytes, b"upload-draft\nrestore-scoped\n");
            assert_eq!(io.output.flushes, [13, 28]);
            assert_eq!(io.input, b"unread");
        }
        #[test]
        fn send_never_flushes_a_failed_write_and_returns_the_first_flush_error() {
            let mut io = stream(b"");
            io.output.write_fail = true;
            io.output.flush_fail = Some(1);
            assert_eq!(
                send(&mut io, "promote").unwrap_err().to_string(),
                "write failed"
            );
            assert!(io.output.flushes.is_empty());
            assert!(io.output.bytes.is_empty());
            io.output.write_fail = false;
            assert_eq!(
                send(&mut io, "promote").unwrap_err().to_string(),
                "flush failed"
            );
            assert_eq!(io.output.bytes, b"promote\n");
            assert_eq!(io.output.flushes, [8]);
        }
        #[test]
        fn staged_snapshot_requires_a_nonempty_tag_and_positive_archive_before_upload() {
            for (line, message) in [
                (
                    r#"{"observed":"draft","tag":"x","id":1,"draft":true}"#,
                    "expected the staged verification snapshot",
                ),
                (
                    r#"{"observed":"staged","tag":"","bytes":1}"#,
                    "empty staged verification snapshot",
                ),
                (
                    r#"{"observed":"staged","tag":"x","bytes":0}"#,
                    "empty staged verification snapshot",
                ),
            ] {
                let mut io = stream(line.as_bytes());
                assert_eq!(stage(&mut io).unwrap_err().to_string(), message);
                assert!(io.output.bytes.is_empty() && io.output.flushes.is_empty());
            }
            let mut io = stream(br#"{"observed":"staged","tag":" ","bytes":18446744073709551615}"#);
            assert_eq!(stage(&mut io).unwrap(), (" ".into(), u64::MAX));
            assert_eq!(io.output.bytes, b"upload-draft\n");
            assert_eq!(io.output.flushes, [13]);
        }
        #[test]
        fn staged_upload_flush_failure_leaves_the_next_observation_unread() {
            let mut io = stream(b"{\"observed\":\"staged\",\"tag\":\"x\",\"bytes\":1}\nnext");
            io.output.flush_fail = Some(1);
            assert_eq!(stage(&mut io).unwrap_err().to_string(), "flush failed");
            assert_eq!(io.input, b"next");
            assert_eq!(io.output.bytes, b"upload-draft\n");
        }
        #[test]
        fn draft_identity_checks_the_exact_staged_tag_positive_id_and_draft_flag() {
            for (tag, id, flag) in [
                ("α", 0, false),
                ("α", 0, true),
                ("α", 1, false),
                ("Α", 1, true),
                ("α ", 1, true),
                ("α", u64::MAX, true),
            ] {
                let line = serde_json::json!({"observed":"draft","tag":tag,"id":id,"draft":flag})
                    .to_string();
                let mut io = stream(line.as_bytes());
                let r = draft(&mut io, "α".as_bytes());
                if id == u64::MAX {
                    assert!(r.unwrap());
                    assert_eq!(io.output.bytes, b"restore-scoped\n");
                    assert_eq!(io.output.flushes, [15]);
                } else {
                    assert_eq!(
                        r.unwrap_err().to_string(),
                        "uploaded Release draft identity is unavailable"
                    );
                    assert!(io.output.bytes.is_empty());
                }
            }
        }
        #[test]
        fn draft_requires_its_own_observation_and_stops_on_the_scoped_command_error() {
            let mut io = stream(br#"{"observed":"restored","installed":true}"#);
            assert_eq!(
                draft(&mut io, b"x").unwrap_err().to_string(),
                "expected the uploaded Release draft"
            );
            assert!(io.output.flushes.is_empty());
            let mut io = stream(br#"{"observed":"draft","id":1,"tag":"x","draft":true}"#);
            io.output.write_fail = true;
            assert_eq!(
                draft(&mut io, b"x").unwrap_err().to_string(),
                "write failed"
            );
            assert!(io.output.flushes.is_empty());
        }
        #[test]
        fn scoped_restore_checks_strict_subset_before_the_byte_comparison() {
            for (modules, bytes, same) in [
                (0, 1, true),
                (1, 0, true),
                (1, 100, true),
                (1, 101, true),
                (0, 100, false),
                (1, 100, false),
                (1, 99, false),
            ] {
                let line=serde_json::json!({"observed":"scoped","modules":modules,"bytes":bytes,"identical":same}).to_string();
                let mut io = stream(line.as_bytes());
                assert_eq!(
                    scoped(&mut io, 100).unwrap_err().to_string(),
                    if bytes == 99 {
                        "scoped restore bytes differ from the producer"
                    } else {
                        "indexed verification did not restore a strict subset"
                    }
                );
                assert!(io.output.bytes.is_empty() && io.output.flushes.is_empty());
            }
        }
        #[test]
        fn scoped_restore_returns_the_original_counts_after_flushing_restore_full() {
            let mut io =
                stream(br#"{"observed":"scoped","modules":12,"bytes":99,"identical":true}"#);
            assert_eq!(scoped(&mut io, 100).unwrap(), (12, 99, true));
            assert_eq!(io.output.bytes, b"restore-full\n");
            assert_eq!(io.output.flushes, [13]);
            let mut io = stream(br#"{"observed":"restored","installed":true}"#);
            assert_eq!(
                scoped(&mut io, 100).unwrap_err().to_string(),
                "expected the scoped verification restore"
            );
            assert!(io.output.bytes.is_empty());
        }
        #[test]
        fn promotion_needs_the_identified_draft_scoped_evidence_and_full_install() {
            let installed = br#"{"observed":"restored","installed":true}"#;
            for (identified, modules, bytes, identical) in [
                (false, 1, 1, true),
                (true, 0, 1, true),
                (true, 1, 0, true),
                (true, 1, 2, true),
                (true, 1, 1, false),
            ] {
                let mut io = stream(installed);
                assert_eq!(
                    promote(&mut io, identified, modules, bytes, 2, identical)
                        .unwrap_err()
                        .to_string(),
                    "native verification did not install the remote build"
                );
                assert!(io.output.bytes.is_empty());
            }
            let mut io = stream(br#"{"observed":"restored","installed":false}"#);
            assert_eq!(
                promote(&mut io, true, 1, 1, 2, true)
                    .unwrap_err()
                    .to_string(),
                "native verification did not install the remote build"
            );
            assert!(io.output.flushes.is_empty() && io.output.bytes.is_empty());
        }
        #[test]
        fn promotion_requires_a_restored_observation_and_propagates_its_flush_failure() {
            let mut io = stream(br#"{"observed":"staged","tag":"t","bytes":9}"#);
            assert_eq!(
                promote(&mut io, true, 1, 1, 2, true)
                    .unwrap_err()
                    .to_string(),
                "expected the full verification restore"
            );
            assert!(io.output.bytes.is_empty());
            let mut io = stream(br#"{"observed":"restored","installed":true}"#);
            io.output.flush_fail = Some(1);
            assert_eq!(
                promote(&mut io, true, 1, 1, 2, true)
                    .unwrap_err()
                    .to_string(),
                "flush failed"
            );
            assert_eq!(io.output.bytes, b"promote\n");
            assert_eq!(io.output.flushes, [8]);
        }
        #[test]
        fn readback_requires_confirmation_the_same_tag_and_a_public_release() {
            for (actual, draft, confirmed) in
                [("v", false, false), ("v", true, true), ("V", false, true)]
            {
                let line=serde_json::json!({"observed":"published","tag":actual,"draft":draft,"confirmed":confirmed,"physical":true,"previous":"old"}).to_string();
                let mut io = stream(line.as_bytes());
                assert_eq!(
                    published(&mut io, b"v").unwrap_err().to_string(),
                    "new snapshot is not readable as published"
                );
                assert!(io.output.bytes.is_empty() && io.output.flushes.is_empty());
            }
            let mut io = stream(br#"{"observed":"restored","installed":true}"#);
            assert_eq!(
                published(&mut io, b"v").unwrap_err().to_string(),
                "expected the published snapshot read-back"
            );
            assert!(io.output.bytes.is_empty());
        }
        #[test]
        fn retirement_requires_physical_readback_and_a_nonempty_untrimmed_predecessor() {
            for (physical, previous, expected) in [
                (true, "old", "retire\n"),
                (true, " ", "retire\n"),
                (true, "", "finish\n"),
                (false, "old", "finish\n"),
                (false, "", "finish\n"),
            ] {
                let line=serde_json::json!({"observed":"published","tag":"v","draft":false,"confirmed":true,"physical":physical,"previous":previous}).to_string();
                let mut io = stream(line.as_bytes());
                published(&mut io, b"v").unwrap();
                assert_eq!(io.output.bytes, expected.as_bytes());
                assert_eq!(io.output.flushes, [expected.len()]);
            }
        }
        const LINES: [&str; 5] = [
            r#"{"observed":"staged","tag":"v","bytes":100}"#,
            r#"{"observed":"draft","tag":"v","id":7,"draft":true}"#,
            r#"{"observed":"scoped","modules":2,"bytes":9,"identical":true}"#,
            r#"{"observed":"restored","installed":true}"#,
            r#"{"observed":"published","tag":"v","draft":false,"confirmed":true,"physical":true,"previous":"old"}"#,
        ];
        const COMMANDS: [&str; 5] = [
            "upload-draft\n",
            "restore-scoped\n",
            "restore-full\n",
            "promote\n",
            "retire\n",
        ];
        #[test]
        fn sequence_uses_five_observations_and_stops_each_failed_flush_before_the_next_read() {
            let lines = LINES.join("\n") + "\ntrailing";
            let mut io = stream(lines.as_bytes());
            sequence(&mut io).unwrap();
            assert_eq!(io.input, b"trailing");
            assert_eq!(io.output.bytes, COMMANDS.concat().as_bytes());
            assert_eq!(io.output.flushes, [13, 28, 41, 49, 56]);
            for i in 1..=5 {
                let mut io = stream(lines.as_bytes());
                io.output.flush_fail = Some(i);
                assert_eq!(sequence(&mut io).unwrap_err().to_string(), "flush failed");
                let consumed = LINES[..i].join("\n").len() + 1;
                assert_eq!(io.input, &lines.as_bytes()[consumed..]);
                assert_eq!(io.output.bytes, COMMANDS[..i].concat().as_bytes());
                assert_eq!(io.output.flushes.len(), i);
            }
        }
        #[test]
        fn sequence_propagates_each_read_error_after_exactly_the_already_flushed_commands() {
            for i in 0..5 {
                let prefix = LINES[..i]
                    .iter()
                    .map(|line| format!("{line}\n"))
                    .collect::<String>();
                let mut eof = stream(prefix.as_bytes());
                assert_eq!(
                    sequence(&mut eof).unwrap_err().to_string(),
                    "verification writer lost its observation"
                );
                let eof_bytes = eof.output.bytes;
                let bad = prefix + "{\"log\":\"not a reply\"}\ntrailing";
                let mut io = stream(bad.as_bytes());
                let err = sequence(&mut io).unwrap_err();
                assert!(err.downcast_ref::<serde_json::Error>().is_some());
                assert_eq!(io.input, b"trailing");
                assert_eq!(io.output.bytes, COMMANDS[..i].concat().as_bytes());
                assert_eq!(io.output.bytes, eof_bytes);
                assert_eq!(io.output.flushes.len(), i);
            }
        }
    }
}
