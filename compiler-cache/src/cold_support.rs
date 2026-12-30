//! Admission for the historical aggregate-backed cold compiler entry.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum SparseRoute {
    Skip,
    SameCheckout,
    CompareAggregate,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == SparseRoute::Skip) <==> !has_preparer,
    (route == SparseRoute::SameCheckout) <==> (has_preparer && same_checkout),
    (route == SparseRoute::CompareAggregate) <==> (has_preparer && !same_checkout),
))]
fn sparse_route(has_preparer: bool, same_checkout: bool) -> SparseRoute {
    if !has_preparer {
        SparseRoute::Skip
    } else if same_checkout {
        SparseRoute::SameCheckout
    } else {
        SparseRoute::CompareAggregate
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (has_preparer && (same_checkout || (valid_consumer_pin && matching_pin))),
))]
fn sparse_supported(
    has_preparer: bool,
    same_checkout: bool,
    valid_consumer_pin: bool,
    matching_pin: bool,
) -> bool {
    match sparse_route(has_preparer, same_checkout) {
        SparseRoute::Skip => false,
        SparseRoute::SameCheckout => true,
        SparseRoute::CompareAggregate => valid_consumer_pin && matching_pin,
    }
}

pub mod runtime {
    use super::{SparseRoute, sparse_route, sparse_supported};
    use crate::publication_policy::{commit_id, equal_bytes, lowercase_hex};
    #[cfg(not(verus_keep_ghost))]
    use std::env;
    #[cfg(not(verus_keep_ghost))]
    use std::ffi::{OsStr, OsString};
    #[cfg(not(verus_keep_ghost))]
    use std::fs::OpenOptions;
    #[cfg(not(verus_keep_ghost))]
    use std::io::{self, Write};
    #[cfg(not(verus_keep_ghost))]
    use std::os::unix::process::ExitStatusExt;
    #[cfg(not(verus_keep_ghost))]
    use std::path::Path;
    #[cfg(not(verus_keep_ghost))]
    use std::process::{Command, ExitCode, ExitStatus, Stdio};
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    const ACTION: &str = ".github/actions/lean-compile-layer/action.yml";
    const DRIVER: &str = "tools/scripts/worktree/lean_compile_layers.py";
    const PREPARER: &str = ".github/actions/lean-cache-release-seed/prepare-compiler.sh";
    const PIN: &str = "Meta/tools-release.json";

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Termination: Sized {
        spec fn exit(&self) -> Option<i32>;
        spec fn killed(&self) -> Option<i32>;
        fn number(&self) -> (n:Option<i32>) ensures n == self.exit();
        // A Unix wait status cannot overflow the original 128 + signal.
        fn signal_number(&self) -> (n:Option<i32>)
            ensures n == self.killed(), n matches Some(k) ==> k <= i32::MAX - 128;
    }

    spec fn exit_byte<T: Termination>(s: &T) -> u8 {
        match s.exit() {
            Some(n) => n as u8,
            None => match s.killed() { Some(k) => (128 + k) as u8, None => 128u8 },
        }
    }

    trait Shell: Sized {
        type Status: Termination;
        type Error;
        spec fn captured(self, program:&str, args:Seq<&str>) -> (Self, Result<(Self::Status, Vec<u8>), Self::Error>);
        fn capture(&mut self, program:&str, args:&[&str]) -> (r:Result<(Self::Status, Vec<u8>), Self::Error>)
            ensures (*final(self), r) == old(self).captured(program, args@);
    }

    spec fn trim_lf(bytes:Seq<u8>) -> Seq<u8>
        decreases bytes.len()
    {
        if bytes.len() > 0 && bytes.last() == 10 {
            trim_lf(bytes.drop_last())
        } else { bytes }
    }
    spec fn as_bytes<E>(r:Result<(u8,Vec<u8>),E>) -> Result<(u8,Seq<u8>),E> {
        match r { Err(e) => Err(e), Ok((exit,v)) => Ok((exit,v@)) }
    }
    spec fn observed<S:Shell>(io:S, program:&str, args:Seq<&str>) -> (S,Result<(u8,Seq<u8>),S::Error>) {
        match io.captured(program,args) {
            (after,Err(e)) => (after,Err(e)),
            (after,Ok((s,bytes))) => (after,Ok((exit_byte(&s),trim_lf(bytes@)))),
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Termination {
        fn number(&self) -> Option<i32>;
        fn signal_number(&self) -> Option<i32>;
    }

    #[cfg(not(verus_keep_ghost))]
    trait Shell {
        type Status: Termination;
        type Error;
        fn capture(
            &mut self,
            program: &str,
            args: &[&str],
        ) -> Result<(Self::Status, Vec<u8>), Self::Error>;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(n=>ensures n==exit_byte(&status)))]
    fn code<T: Termination>(status: T) -> u8 {
        if let Some(n) = status.number() {
            return n as u8;
        }
        let signal = match status.signal_number() {
            Some(k) => k,
            None => 0,
        };
        (128 + signal) as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures
        (*final(io),as_bytes(r))==observed(*old(io),program,args@)
    ))]
    fn observe<S: Shell>(
        io: &mut S,
        program: &str,
        args: &[&str],
    ) -> Result<(u8, Vec<u8>), S::Error> {
        let (status, mut value) = io.capture(program, args)?;
        #[cfg(verus_keep_ghost)]
        let target: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(trim_lf(value@)));
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant trim_lf(value@)==target@,
            decreases value.len(),
        ))]
        while value.len() > 0 && value[value.len() - 1] == b'\n' {
            value.pop();
        }
        Ok((code(status), value))
    }

    #[cfg(not(verus_keep_ghost))]
    struct Native;

    #[cfg(not(verus_keep_ghost))]
    impl Termination for ExitStatus {
        // verus-boundary d7f706168b1162342dfad9d3eb91b9b3dbb503b7b2eca6d2e504ed60769d2981 Observe the native Unix exit code without inferring it from the signal.
        fn number(&self) -> Option<i32> {
            self.code()
        }
        // verus-boundary 2de938c32ab189577dffba620db74bc24eb32b1ea95a3972b5e3e54f9cb88a14 Return the Unix signal from the wait status, small enough for adding 128 in i32.
        fn signal_number(&self) -> Option<i32> {
            self.signal()
        }
    }
    #[cfg(not(verus_keep_ghost))]
    impl Shell for Native {
        type Status = ExitStatus;
        type Error = io::Error;
        // verus-boundary 6604596485e03a791bdeca9872400d27a4d7d4717981497649e22ed254809899 Launch the specified command once with inherited stderr, returning its exit status and unmodified stdout or the original I/O error.
        fn capture(&mut self, program: &str, args: &[&str]) -> io::Result<(ExitStatus, Vec<u8>)> {
            let output = Command::new(program)
                .args(args)
                .stderr(Stdio::inherit())
                .output()?;
            Ok((output.status, output.stdout))
        }
    }

    #[cfg(not(verus_keep_ghost))]
    fn emit(line: &[u8]) -> io::Result<()> {
        let path = env::var_os("GITHUB_OUTPUT")
            .filter(|path| !path.is_empty())
            .ok_or_else(|| io::Error::other("GITHUB_OUTPUT is required"))?;
        OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?
            .write_all(line)
    }

    #[cfg(not(verus_keep_ghost))]
    fn support(consumer: &OsStr) -> io::Result<u8> {
        if !Path::new(ACTION).is_file() {
            return Ok(0);
        }

        // The selected source owns aggregate installation and its archive checks.
        let installed = Command::new("python3")
            .arg(".github/scripts/install-tools.py")
            .status()?;
        if !installed.success() {
            return Ok(code(installed));
        }
        if !Path::new(DRIVER).is_file() {
            return Ok(1);
        }
        emit(b"supported=true\n")?;

        let has_preparer = Path::new(PREPARER).is_file();
        if !has_preparer {
            return Ok(0);
        }
        if !commit_id(consumer.as_encoded_bytes()) {
            return Err(io::Error::other(
                "expected a full sparse consumer commit SHA",
            ));
        }
        let (exit, selected) = observe(&mut Native, "git", &["rev-parse", "HEAD"])?;
        if exit != 0 {
            return Ok(exit);
        }
        if !commit_id(&selected) {
            return Err(io::Error::other(
                "expected a full selected-source commit SHA",
            ));
        }
        let same_checkout = equal_bytes(&selected, consumer.as_encoded_bytes());
        let (valid_pin, matching_pin) = match sparse_route(has_preparer, same_checkout) {
            SparseRoute::CompareAggregate => {
                let repo = env::var("GITHUB_REPOSITORY").map_err(io::Error::other)?;
                let consumer = consumer.to_str().expect("validated ASCII SHA");
                let endpoint = format!("repos/{repo}/contents/{PIN}?ref={consumer}");
                let (exit, upstream) = observe(
                    &mut Native,
                    "gh",
                    &[
                        "api",
                        "-H",
                        "Accept: application/vnd.github.raw+json",
                        &endpoint,
                        "--jq",
                        ".sha256",
                    ],
                )?;
                if exit != 0 {
                    return Ok(exit);
                }
                let valid_pin = lowercase_hex(&upstream, 64);
                if !valid_pin {
                    return Ok(1);
                }
                let (exit, local) = observe(&mut Native, "jq", &["-er", ".sha256", PIN])?;
                // The historical RHS is a command substitution inside a comparison.
                (valid_pin, exit == 0 && equal_bytes(&local, &upstream))
            }
            _ => (false, false),
        };
        if sparse_supported(has_preparer, same_checkout, valid_pin, matching_pin) {
            emit(b"sparse=true\n")?;
        }
        Ok(0)
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString]) -> ExitCode {
        let [flag, consumer] = args else {
            eprintln!("usage: cold-compiler-support --sparse-consumer SHA");
            return ExitCode::from(2);
        };
        if flag != "--sparse-consumer" {
            eprintln!("usage: cold-compiler-support --sparse-consumer SHA");
            return ExitCode::from(2);
        }
        match support(consumer) {
            Ok(code) => ExitCode::from(code),
            Err(error) => {
                eprintln!("cold-compiler-support: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn status_prefers_the_exit_byte_and_uses_signal_or_128_only_when_absent() {
            struct Report(Option<i32>, Option<i32>);
            impl Termination for Report {
                fn number(&self) -> Option<i32> {
                    self.0
                }
                fn signal_number(&self) -> Option<i32> {
                    assert!(self.0.is_none());
                    self.1
                }
            }
            assert_eq!(code(Report(Some(257), Some(9))), 1);
            assert_eq!(code(Report(Some(-1), None)), 255);
            assert_eq!(code(Report(None, None)), 128);
            assert_eq!(code(ExitStatus::from_raw(42 << 8)), 42);
            assert_eq!(code(ExitStatus::from_raw(9)), 137);
        }

        #[test]
        fn observations_strip_only_trailing_lf_and_keep_status_raw_bytes_and_first_error() {
            struct Capture(Option<io::Result<(ExitStatus, Vec<u8>)>>);
            impl Shell for Capture {
                type Status = ExitStatus;
                type Error = io::Error;
                fn capture(
                    &mut self,
                    program: &str,
                    args: &[&str],
                ) -> io::Result<(ExitStatus, Vec<u8>)> {
                    assert_eq!((program, args), ("git", &["rev-parse", "HEAD"][..]));
                    self.0.take().unwrap()
                }
            }
            for (source, expected) in [
                (&b"\xff\n\x00 \r\n\n"[..], &b"\xff\n\x00 \r"[..]),
                (b"left\nright ", b"left\nright "),
                (b"\n\n", b""),
                (b"", b""),
            ] {
                let mut shell = Capture(Some(Ok((ExitStatus::from_raw(7 << 8), source.into()))));
                assert_eq!(
                    observe(&mut shell, "git", &["rev-parse", "HEAD"]).unwrap(),
                    (7, expected.to_vec())
                );
                assert!(shell.0.is_none());
            }
            let mut shell = Capture(Some(Err(io::Error::other("capture"))));
            assert_eq!(
                observe(&mut shell, "git", &["rev-parse", "HEAD"])
                    .unwrap_err()
                    .to_string(),
                "capture"
            );
        }
    }
}
