#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
mod lean_build_cache;

#[cfg(not(verus_keep_ghost))]
use lean_build_cache::{LocalLake, inspect};
#[cfg(not(verus_keep_ghost))]
use std::{io, process::ExitCode};

#[cfg(not(verus_keep_ghost))]
// verus-boundary b85bc73a789796305c2487917b0b214cf4bebc4f4c0699f5cb927303083828bf Read OS arguments and forward the library result to the console and exit status.
fn main() -> io::Result<ExitCode> {
    let args = std::env::args_os()
        .skip(1)
        .map(|arg| arg.into_string().unwrap_or_default())
        .collect::<Vec<_>>();
    let report = inspect(&args, &mut LocalLake);
    report.write_to(io::stdout().lock(), io::stderr().lock())?;
    Ok(ExitCode::from(report.status().1))
}
