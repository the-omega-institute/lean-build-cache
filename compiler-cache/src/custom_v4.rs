//! Rust owns the v4 transaction. The release supplies the pinned Lake and GitHub observers.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d7fc8458c15e9e0edc4ed16aa138f4276a600c0c3b02fdc56b1c560b9cf19001 Embed the pinned Python observer source with include_str.
fn observer() -> &'static str {
    include_str!("../custom_v4.py")
}

pub mod runtime {
    use crate::publication_policy::{
        CustomAction, CustomObservation, custom_v4_failure, custom_v4_next,
    };
    #[cfg(not(verus_keep_ghost))]
    use std::ffi::OsString;
    #[cfg(not(verus_keep_ghost))]
    use std::io::{self, BufRead, Write};
    #[cfg(not(verus_keep_ghost))]
    use std::os::unix::process::CommandExt;
    #[cfg(not(verus_keep_ghost))]
    use std::process::{Command, ExitCode};
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    const INCOMPLETE: &str = "incomplete custom publication observations";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn stopped(phase:CustomAction)->Result<(),&'static str>{
        if phase is RefuseDraft || phase is RefuseExisting || phase is Exists || phase is Prune || phase is Recovered {
            Ok(())
        } else {Err(INCOMPLETE)}
    }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(r=> ensures r==stopped(*phase),))]
    fn at_eof(phase: &CustomAction) -> Result<(), &'static str> {
        use CustomAction::*;
        match phase {
            RefuseDraft | RefuseExisting | Exists | Prune | Recovered => Ok(()),
            _ => Err(INCOMPLETE),
        }
    }

    const UNEXPECTED: &str = "unexpected custom publication observation";
    enum Reply {
        Failed(u8),
        Command(CustomAction, &'static str),
        Invalid,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn reply(phase:CustomAction,event:CustomObservation,candidate:bool)->Reply {
        use CustomAction as A;
        use CustomObservation as O;
        match (phase,event){
            (_,O::Failed)=>Reply::Failed(if candidate{1u8}else if phase is CheckSource||phase is Pack{2u8}else{0u8}),
            (A::CheckSource,O::Source)=>Reply::Command(A::Inspect,"inspect-release"),
            (A::Inspect,O::Draft)=>Reply::Command(A::RefuseDraft,"refuse-draft"),
            (A::Inspect,O::Existing)=>if candidate{Reply::Command(A::RefuseExisting,"refuse-existing")}else{Reply::Command(A::ValidateExisting,"validate-existing")},
            (A::ValidateExisting,O::Validated)=>Reply::Command(A::Exists,"exists"),
            (A::Inspect,O::Missing)=>Reply::Command(A::Pack,"pack"),
            (A::Pack,O::Packed)=>Reply::Command(A::Create,"create"),
            (A::Create,O::Created)=>Reply::Command(A::Upload,"upload"),
            (A::Upload,O::Uploaded)=>Reply::Command(A::Promote,"promote"),
            (A::Promote,O::Promoted)=>if candidate{Reply::Command(A::Recover,"recover")}else{Reply::Command(A::ReadBack,"read-back")},
            (A::Recover,O::Installed)=>if candidate{Reply::Command(A::Recovered,"finish")}else{Reply::Invalid},
            (A::ReadBack,O::Confirmed)=>if candidate{Reply::Invalid}else{Reply::Command(A::Prune,"prune")},
            _=>Reply::Invalid,
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==reply(*phase,*event,candidate),))]
    fn respond(phase: &CustomAction, event: &CustomObservation, candidate: bool) -> Reply {
        use CustomAction::*;
        if matches!(event, CustomObservation::Failed) {
            return Reply::Failed(custom_v4_failure(phase, candidate));
        }
        let next = custom_v4_next(phase, event, candidate);
        let command = match next {
            Inspect => "inspect-release",
            RefuseDraft => "refuse-draft",
            RefuseExisting => "refuse-existing",
            ValidateExisting => "validate-existing",
            Exists => "exists",
            Pack => "pack",
            Create => "create",
            Upload => "upload",
            Promote => "promote",
            ReadBack => "read-back",
            Recover => "recover",
            Recovered => "finish",
            Prune => "prune",
            Invalid | CheckSource => return Reply::Invalid,
        };
        Reply::Command(next, command)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Input:Sized{
        type Error;
        spec fn read(self)->(Self,Result<String,Self::Error>);
        spec fn decoded(line:Seq<char>)->Result<CustomObservation,Self::Error>;
        fn read_line(&mut self)->(r:Result<String,Self::Error>)
            ensures (*final(self),r)==old(self).read();
        fn decode(row:&str)->(r:Result<CustomObservation,Self::Error>)
            ensures r==Self::decoded(row@);
    }
    spec fn observation<I:Input>(reader:I)->(I,Result<Option<CustomObservation>,I::Error>){
        let (next,line)=reader.read();
        (next,match line{
            Err(e)=>Err(e),
            Ok(s)=>if s@.len()==0{Ok(None)}else{
                match I::decoded(s@){Err(e)=>Err(e),Ok(v)=>Ok(Some(v))}
            },
        })
    }
    }
    #[cfg(not(verus_keep_ghost))]
    type Outcome<T> = Result<T, Box<dyn std::error::Error>>;
    #[cfg(not(verus_keep_ghost))]
    trait Input {
        type Error;
        fn read_line(&mut self) -> Result<String, Self::Error>;
        fn decode(row: &str) -> Result<CustomObservation, Self::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    struct Source<R>(R);
    #[cfg(not(verus_keep_ghost))]
    impl<R: BufRead> Input for Source<R> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 6e63c80f9032a36520b75992e84c33bcb5be5b95a2187540dccf7ec20c0ff0c0 Read one UTF-8 line through BufRead into a fresh String and propagate the native error.
        fn read_line(&mut self) -> Outcome<String> {
            let mut row = String::new();
            self.0.read_line(&mut row)?;
            Ok(row)
        }
        // verus-boundary e1860bcdd45f557e073cad2275de2f2115e7b128cac61378543e4ed0827c9ed7 Deserialize one observation using the existing serde_json wire format.
        fn decode(row: &str) -> Outcome<CustomObservation> {
            Ok(serde_json::from_str(row)?)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(reader),r)==observation(*old(reader)),
    ))]
    fn receive<I: Input>(reader: &mut I) -> Result<Option<CustomObservation>, I::Error> {
        let row = reader.read_line()?;
        if row.is_empty() {
            return Ok(None);
        }
        let event = I::decode(&row)?;
        Ok(Some(event))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Output:Sized{
        type Error;
        spec fn message(s:&str)->Self::Error;
        spec fn failed(self,code:u8)->Self;
        spec fn printed(self,word:Seq<char>)->Self;
        spec fn flushed(self)->(Self,Result<(),Self::Error>);
        fn reject(s:&'static str)->(e:Self::Error) ensures e==Self::message(s);
        fn failure(&mut self,code:u8) ensures *final(self)==old(self).failed(code);
        fn print(&mut self,word:&str) ensures *final(self)==old(self).printed(word@);
        fn flush(&mut self)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).flushed();
    }
    spec fn remaining(phase:CustomAction)->nat {
        use CustomAction::*;
        match phase{
            CheckSource=>7,Inspect=>6,Pack=>5,Create=>4,Upload=>3,Promote=>2,
            ReadBack|Recover|ValidateExisting=>1,_=>0,
        }
    }
    spec fn exchanged<I:Input,W:Output<Error=I::Error>>(reader:I,out:W,phase:CustomAction,candidate:bool)
        ->(I,W,Result<(),I::Error>)
        decreases remaining(phase)
    {
        let (next,row)=observation(reader);
        match row {
            Err(e)=>(next,out,Err(e)),
            Ok(None)=>(next,out,match stopped(phase){Ok(())=>Ok(()),Err(msg)=>Err(W::message(msg))}),
            Ok(Some(event))=>match reply(phase,event,candidate){
                Reply::Invalid=>(next,out,Err(W::message(UNEXPECTED))),
                Reply::Failed(code)=>(next,out.failed(code),Ok(())),
                Reply::Command(action,word)=>{
                    let (sent,result)=out.printed(word@).flushed();
                    match result {
                        Err(e)=>(next,sent,Err(e)),
                        Ok(())=>exchanged(next,sent,action,candidate),
                    }
                }
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Output {
        type Error;
        fn reject(s: &'static str) -> Self::Error;
        fn failure(&mut self, code: u8);
        fn print(&mut self, word: &str);
        fn flush(&mut self) -> Result<(), Self::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    struct Console;
    #[cfg(not(verus_keep_ghost))]
    impl Output for Console {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary bec3c97e11864712af9ae8494e866e1c7e0a088d885ca8e79ebecd21c6d5328f Convert a static diagnostic to the native boxed error type.
        fn reject(s: &'static str) -> Self::Error {
            s.into()
        }
        // verus-boundary 11833576e2d96a396a2778ed519ba7faa6642914728aa7e975c688889ecb0b3e Print the numeric reply and newline to native stdout.
        fn failure(&mut self, code: u8) {
            println!("{code}");
        }
        // verus-boundary dd0c67bae266d899ec877f580ec6b8c0b9dfe57027b85aeb62c5bc6d7772ead4 Print one command and newline to native stdout.
        fn print(&mut self, word: &str) {
            println!("{word}");
        }
        // verus-boundary 1d7efa732f1062a341c2f8f9eb16a3a673ec6a395d77ba46f52df9cd1df81a64 Flush native stdout and box any I/O error.
        fn flush(&mut self) -> Outcome<()> {
            Ok(io::stdout().flush()?)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(reader),*final(out),r)==exchanged(*old(reader),*old(out),CustomAction::CheckSource,candidate),
    ))]
    fn sequence<I: Input, W: Output<Error = I::Error>>(
        reader: &mut I,
        out: &mut W,
        candidate: bool,
    ) -> Result<(), I::Error> {
        let mut phase = CustomAction::CheckSource;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant exchanged(*reader,*out,phase,candidate)==exchanged(*old(reader),*old(out),CustomAction::CheckSource,candidate),
            decreases remaining(phase),
        ))]
        loop {
            let Some(observed) = receive(reader)? else {
                return match at_eof(&phase) {
                    Ok(()) => Ok(()),
                    Err(msg) => Err(W::reject(msg)),
                };
            };
            match respond(&phase, &observed, candidate) {
                Reply::Failed(code) => {
                    out.failure(code);
                    return Ok(());
                }
                Reply::Invalid => return Err(W::reject(UNEXPECTED)),
                Reply::Command(next, command) => {
                    phase = next;
                    out.print(command);
                    out.flush()?;
                }
            }
        }
    }
    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString], internal: bool, candidate: bool) -> ExitCode {
        if internal && args.is_empty() {
            return match sequence(&mut Source(io::stdin().lock()), &mut Console, candidate) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("{e}");
                    ExitCode::from(2)
                }
            };
        }
        let [root, reference, source] = args else {
            let command = if candidate {
                "publish-candidate-v4"
            } else {
                "publish-custom-v4"
            };
            eprintln!("{command} requires REPOSITORY SOURCE_REF SOURCE_COMMIT");
            return ExitCode::from(2);
        };
        let exe = match std::env::current_exe() {
            Ok(v) => v,
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::from(2);
            }
        };
        let e = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer()])
            .arg(exe)
            .arg(if candidate { "candidate" } else { "production" })
            .args([root, reference, source])
            .exec();
        eprintln!("could not start v4 publication observations: {e}");
        ExitCode::from(2)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use CustomAction::*;
        #[test]
        fn eof_allows_both_refusals_an_existing_release_and_both_completed_paths() {
            for phase in [RefuseDraft, RefuseExisting, Exists, Prune, Recovered] {
                assert_eq!(at_eof(&phase), Ok(()));
            }
        }
        #[test]
        fn eof_rejects_pending_steps_including_both_post_promotion_checks() {
            for phase in [
                CheckSource,
                Inspect,
                ValidateExisting,
                Pack,
                Create,
                Upload,
                Promote,
                ReadBack,
                Recover,
                Invalid,
            ] {
                assert_eq!(
                    at_eof(&phase),
                    Err("incomplete custom publication observations")
                );
            }
        }

        #[test]
        fn candidate_install_and_production_readback_are_distinct_after_promotion() {
            use CustomObservation::*;
            for candidate in [true, false] {
                let mut phase = CheckSource;
                for (event, word) in [
                    (Source, "inspect-release"),
                    (Missing, "pack"),
                    (Packed, "create"),
                    (Created, "upload"),
                    (Uploaded, "promote"),
                    (Promoted, if candidate { "recover" } else { "read-back" }),
                ] {
                    let Reply::Command(next, got) = respond(&phase, &event, candidate) else {
                        panic!("missing {word}")
                    };
                    assert_eq!(got, word);
                    phase = next;
                }
                if candidate {
                    assert!(matches!(respond(&phase, &Confirmed, true), Reply::Invalid));
                    assert!(matches!(
                        respond(&phase, &Installed, true),
                        Reply::Command(Recovered, "finish")
                    ));
                } else {
                    assert!(matches!(respond(&phase, &Installed, false), Reply::Invalid));
                    assert!(matches!(
                        respond(&phase, &Confirmed, false),
                        Reply::Command(Prune, "prune")
                    ));
                }
            }
        }
        #[test]
        fn draft_and_existing_releases_never_enter_the_creation_path() {
            use CustomObservation::*;
            for candidate in [true, false] {
                assert!(matches!(
                    respond(&Inspect, &Draft, candidate),
                    Reply::Command(RefuseDraft, "refuse-draft")
                ));
                assert!(matches!(
                    respond(&Inspect, &Promoted, candidate),
                    Reply::Invalid
                ));
            }
            assert!(matches!(
                respond(&Inspect, &Existing, true),
                Reply::Command(RefuseExisting, "refuse-existing")
            ));
            assert!(matches!(
                respond(&Inspect, &Existing, false),
                Reply::Command(ValidateExisting, "validate-existing")
            ));
            assert!(matches!(
                respond(&ValidateExisting, &Validated, false),
                Reply::Command(Exists, "exists")
            ));
        }
        #[test]
        fn failure_reports_candidate_or_phase_specific_code_before_any_transition() {
            for phase in [
                CheckSource,
                Inspect,
                ValidateExisting,
                Pack,
                Create,
                Upload,
                Promote,
                ReadBack,
                Recover,
                Prune,
                Recovered,
            ] {
                for candidate in [true, false] {
                    let Reply::Failed(code) =
                        respond(&phase, &CustomObservation::Failed, candidate)
                    else {
                        panic!()
                    };
                    assert_eq!(
                        code,
                        if candidate {
                            1
                        } else if matches!(phase, CheckSource | Pack) {
                            2
                        } else {
                            0
                        }
                    );
                }
            }
        }

        #[test]
        fn receive_decodes_one_observation_per_line_and_accepts_an_unterminated_last_line() {
            use CustomObservation::{Draft, Failed};
            let mut input = Source(&b"\"source\"\r\n\"failed\"\n\"draft\""[..]);
            assert!(matches!(
                receive(&mut input),
                Ok(Some(CustomObservation::Source))
            ));
            assert!(matches!(receive(&mut input), Ok(Some(Failed))));
            assert!(matches!(receive(&mut input), Ok(Some(Draft))));
            assert!(matches!(receive(&mut input), Ok(None)));
        }
        #[test]
        fn blank_malformed_and_non_utf8_rows_fail_without_consuming_the_next_event() {
            for bad in [
                &b"\n"[..],
                b"\"SOURCE\"\n",
                b"null\n",
                b"\"created\" \"packed\"\n",
                b"\xff\n",
            ] {
                let data = [bad, b"\"missing\"\n"].concat();
                let mut input = Source(data.as_slice());
                let Err(e) = receive(&mut input) else {
                    panic!()
                };
                if bad[0] == 255 {
                    assert_eq!(
                        e.downcast_ref::<io::Error>().unwrap().kind(),
                        io::ErrorKind::InvalidData
                    );
                } else {
                    assert!(e.is::<serde_json::Error>());
                }
                assert!(matches!(
                    receive(&mut input),
                    Ok(Some(CustomObservation::Missing))
                ));
            }
        }

        #[derive(Default)]
        struct Sink {
            events: Vec<String>,
            fail: bool,
        }
        impl Output for Sink {
            type Error = Box<dyn std::error::Error>;
            fn reject(s: &'static str) -> Self::Error {
                s.into()
            }
            fn failure(&mut self, code: u8) {
                self.events.push(code.to_string());
            }
            fn print(&mut self, word: &str) {
                self.events.push(word.into());
            }
            fn flush(&mut self) -> Outcome<()> {
                self.events.push("flush".into());
                if self.fail {
                    Err("flush failed".into())
                } else {
                    Ok(())
                }
            }
        }
        #[test]
        fn sequence_flushes_each_command_then_reports_failed_without_another_read_or_flush() {
            for candidate in [false, true] {
                let mut input = Source(&b"\"source\"\n\"missing\"\n\"failed\"\n!\n"[..]);
                let mut out = Sink::default();
                sequence(&mut input, &mut out, candidate).unwrap();
                assert_eq!(
                    out.events,
                    [
                        "inspect-release",
                        "flush",
                        "pack",
                        "flush",
                        if candidate { "1" } else { "2" }
                    ]
                );
                assert_eq!(input.0, b"!\n");
            }
        }
        #[test]
        fn sequence_distinguishes_terminal_eof_from_an_unexpected_followup_event() {
            let mut out = Sink::default();
            let mut input = Source(&b"\"source\"\n\"draft\""[..]);
            sequence(&mut input, &mut out, false).unwrap();
            assert_eq!(
                out.events,
                ["inspect-release", "flush", "refuse-draft", "flush"]
            );
            for (data, error) in [
                ("\"source\"\n", INCOMPLETE),
                ("\"source\"\n\"draft\"\n\"missing\"\n", UNEXPECTED),
            ] {
                let mut input = Source(data.as_bytes());
                assert_eq!(
                    sequence(&mut input, &mut out, false)
                        .unwrap_err()
                        .to_string(),
                    error
                );
            }
        }
        #[test]
        fn sequence_preserves_flush_failure_before_later_decode_and_protocol_errors() {
            let mut input = Source(&b"\"source\"\n!\n\"missing\"\n"[..]);
            let mut out = Sink {
                fail: true,
                ..Sink::default()
            };
            assert_eq!(
                sequence(&mut input, &mut out, true)
                    .unwrap_err()
                    .to_string(),
                "flush failed"
            );
            assert_eq!(input.0, b"!\n\"missing\"\n");
            assert!(
                sequence(&mut input, &mut out, true)
                    .unwrap_err()
                    .is::<serde_json::Error>()
            );
            assert_eq!(input.0, b"\"missing\"\n");
            assert_eq!(out.events, ["inspect-release", "flush"]);
        }
    }
}
