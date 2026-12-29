#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
mod lean_build_cache;

#[cfg(not(verus_keep_ghost))]
use lean_build_cache::{LocalLake, inspect};
#[cfg(not(verus_keep_ghost))]
use std::{io, process::ExitCode};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 852aa2833f6316666fedb4fd42baad27ef5233371d26c84822fcfc13a1511f80 Read OS arguments and forward the library result to the console and exit status.
fn main() -> io::Result<ExitCode> {
    let args = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_default())
        .collect::<Vec<_>>();
    let report = inspect(&args, &mut LocalLake);
    report.write_to(io::stdout().lock(), io::stderr().lock())?;
    Ok(ExitCode::from(report.status().1))
}
