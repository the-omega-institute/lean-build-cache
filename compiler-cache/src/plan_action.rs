//! Shared process capture for the original dispatch and publication operations.
//! Copyright 2026 The Omega Institute. Apache-2.0. Adapted from run.mjs at
//! the-omega-institute/trureturing@22368a348c494f2659568ee1ad264788e1609cbf.
//! The in-process #1116 planner and its tests live in compiler_checkout.rs.
#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use std::{
        io::Read,
        process::{Command, Stdio},
    };

    // verus-boundary 9355a9658585b1ceb754dc3d806975f374014d28634c3a0c2b06785ce08e1cb8 Forward a process, filesystem or JSON diagnostic to stderr and return the action failure code.
    fn failed(error: impl std::fmt::Display) -> i32 {
        eprintln!("module-plan: {error}");
        1
    }

    // verus-boundary 9dc6b1e1ef3a6dc6804287cb1e9cc2be47bf13ec26ed94e3555aba41b425699e Use a closed stdin for dispatch and forward the command to the shared pipe reader.
    pub(crate) fn capture(command: &mut Command, limit: usize) -> Result<Vec<u8>, i32> {
        capture_stdout(command.stdin(Stdio::null()), limit)
    }

    // execFileSync captures stdout only. Always close the pipe and join the child
    // before accepting any bytes or propagating the exit status.
    // verus-boundary ade94679be8ab32ceebbd69dddcc54e966efc8aa013db86db81c87f177863e01 Bound the child stdout pipe, reap the process and return its bytes or the observed exit or I/O error.
    pub(crate) fn capture_stdout(command: &mut Command, limit: usize) -> Result<Vec<u8>, i32> {
        let mut process = command.stdout(Stdio::piped()).spawn().map_err(failed)?;
        let mut bytes = Vec::new();
        let read = process
            .stdout
            .take()
            .unwrap()
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes);
        if read.is_err() || bytes.len() > limit {
            let _ = process.kill();
        }
        let status = process.wait().map_err(failed)?;
        read.map_err(failed)?;
        if bytes.len() > limit {
            return Err(failed("command output exceeds buffer"));
        }
        if !status.success() {
            return Err(status.code().unwrap_or(1));
        }
        Ok(bytes)
    }
}
