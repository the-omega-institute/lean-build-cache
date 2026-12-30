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

    fn sequence() -> Result<(), Box<dyn std::error::Error>> {
        use crate::publication_policy::*;
        let mut wire = Wire {
            input: io::stdin().lock(),
            output: io::stdout().lock(),
        };
        let Observation::Staged {
            tag,
            bytes: archive,
        } = receive(&mut wire)?
        else {
            return Err("expected the staged verification snapshot".into());
        };
        if tag.is_empty() || archive == 0 {
            return Err("empty staged verification snapshot".into());
        }
        send(&mut wire, "upload-draft")?;
        let Observation::Draft {
            id,
            tag: actual,
            draft,
        } = receive(&mut wire)?
        else {
            return Err("expected the uploaded Release draft".into());
        };
        let identified = verification_draft(tag.as_bytes(), actual.as_bytes(), id, draft);
        if !identified {
            return Err("uploaded Release draft identity is unavailable".into());
        }
        send(&mut wire, "restore-scoped")?;
        let Observation::Scoped {
            modules,
            bytes,
            identical,
        } = receive(&mut wire)?
        else {
            return Err("expected the scoped verification restore".into());
        };
        if modules == 0 || bytes == 0 || bytes >= archive {
            return Err("indexed verification did not restore a strict subset".into());
        }
        if !identical {
            return Err("scoped restore bytes differ from the producer".into());
        }
        send(&mut wire, "restore-full")?;
        let Observation::Restored { installed } = receive(&mut wire)? else {
            return Err("expected the full verification restore".into());
        };
        if !promote_verification(identified, modules, bytes, archive, identical, installed) {
            return Err("native verification did not install the remote build".into());
        }
        send(&mut wire, "promote")?;
        let Observation::Published {
            tag: actual,
            draft,
            confirmed,
            physical,
            previous,
        } = receive(&mut wire)?
        else {
            return Err("expected the published snapshot read-back".into());
        };
        if !confirmed || draft || tag != actual {
            return Err("new snapshot is not readable as published".into());
        }
        let retire = retire_verification(
            tag.as_bytes(),
            actual.as_bytes(),
            draft,
            confirmed,
            physical,
            previous.as_bytes(),
        );
        send(&mut wire, if retire { "retire" } else { "finish" })?;
        Ok(())
    }

    pub fn run(args: &[OsString], internal: bool) -> ExitCode {
        if internal && args.is_empty() {
            return match sequence() {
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
    }
}
