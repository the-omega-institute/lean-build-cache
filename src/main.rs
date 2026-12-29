#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
mod lean_build_cache;

#[cfg(not(verus_keep_ghost))]
use lean_build_cache::{Lake, Observation, Request, inspect};
#[cfg(not(verus_keep_ghost))]
use process_control::{ChildExt, Control};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, Write},
    process::{Command, ExitCode, Stdio},
    time::Duration,
};

#[cfg(not(verus_keep_ghost))]
struct LocalLake;

#[cfg(not(verus_keep_ghost))]
impl Lake for LocalLake {
    // verus-boundary 90b12d08ffc1ce470948f31259760a664da6da52074cb95d5d807153ac37853e Spawn and wait for the external command, converting OS output and timeout to raw observations.
    fn run(&mut self, request: Request<'_>) -> Observation {
        let output = Command::new(request.program)
            .args(request.args)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .and_then(|child| {
                child
                    .controlled_with_output()
                    .time_limit(Duration::from_secs(request.timeout_secs))
                    .terminate_for_timeout()
                    .wait()
            });
        match output {
            Ok(Some(o)) => Observation::Exited(o.status.code(), o.stdout, o.stderr),
            Ok(None) => Observation::Timeout,
            Err(e) => Observation::Io(e.to_string().into_bytes()),
        }
    }
}

// verus-boundary 122a0166a11d4fa2d0cca3b494fbb2faf7ac555aa30331c980544f54aa145a9a Read OS arguments and forward the library result to the console and exit status.
#[cfg(not(verus_keep_ghost))]
fn main() -> io::Result<ExitCode> {
    let args = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_default())
        .collect::<Vec<_>>();
    let report = inspect(&args, &mut LocalLake);
    let (label, code) = report.status();
    let mut log = io::stderr().lock();
    match report.observation {
        Some(Observation::Exited(status, stdout, stderr)) => {
            log.write_all(&stdout)?;
            log.write_all(&stderr)?;
            writeln!(log, "lake exit {status:?}")?;
        }
        Some(Observation::Io(error)) => log.write_all(&error)?,
        Some(Observation::Timeout) => writeln!(log, "lake timed out")?,
        None => writeln!(log, "usage: lean-build-cache MODULE")?,
    }
    writeln!(
        io::stdout().lock(),
        "{label}\t{}",
        report.target.escape_debug()
    )?;
    Ok(ExitCode::from(code))
}
