use super::{Lake, Observation, Report, Request};

use process_control::{ChildExt, Control};
use std::{
    io::{self, Write},
    process::{Command, Stdio},
    time::Duration,
};

pub struct LocalLake;

impl Lake for LocalLake {
    // verus-boundary 8b985b1733f399252849c9edaf5bbe734c904cd2a1d3b8f98cfdb67d8370f33d Spawn and wait for the external command, converting OS output and timeout to raw observations.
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

impl Report<'_> {
    // verus-boundary 00aca0bc56af2dfb8530e1a705e1a70320f0b6ca74b8dbd3823ce82023711844 Transcribe the result and raw command diagnostics to the two output streams.
    pub fn write_to(&self, mut out: impl Write, mut log: impl Write) -> io::Result<()> {
        let (label, _) = self.status();
        match &self.observation {
            Some(Observation::Exited(status, stdout, stderr)) => {
                log.write_all(stdout)?;
                log.write_all(stderr)?;
                writeln!(log, "lake exit {status:?}")?;
            }
            Some(Observation::Io(error)) => log.write_all(error)?,
            Some(Observation::Timeout) => writeln!(log, "lake timed out")?,
            None => writeln!(log, "usage: lean-build-cache MODULE")?,
        }
        match self.observation {
            Some(_) => writeln!(out, "{label}\t{}", self.target)?,
            None => writeln!(out, "{label}\t{}", self.target.escape_debug())?,
        }
        Ok(())
    }
}
