use super::Observation;
#[cfg(not(verus_keep_ghost))]
use super::{Lake, Report, Request};

#[cfg(not(verus_keep_ghost))]
use process_control::{ChildExt, Control};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, Write},
    process::{Command, Stdio},
    time::Duration,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures escape == observation.is_none()))]
fn escape_target(observation: &Option<Observation>) -> bool {
    observation.is_none()
}

#[cfg(not(verus_keep_ghost))]
pub struct LocalLake;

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

#[cfg(not(verus_keep_ghost))]
impl Report<'_> {
    // verus-boundary 27beec977aeb17f6823d085eb0bf5e9315b32761600ece000a85fb8981b89d0c Transcribe the result and raw command diagnostics to the two output streams.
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
        if escape_target(&self.observation) {
            writeln!(out, "{label}\t{}", self.target.escape_debug())?;
        } else {
            writeln!(out, "{label}\t{}", self.target)?;
        }
        Ok(())
    }
}
