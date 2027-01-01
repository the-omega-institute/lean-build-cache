//! Compiler operations in run.mjs:739–842,1178,1239–1244 at
//! the-omega-institute/trureturing@22368a348c494f2659568ee1ad264788e1609cbf.
//! Copyright 2026 The Omega Institute. Apache-2.0.
//! The publication binary and its sibling coordinator replace mise and the
//! Python launcher. The pinned selector, workers and their arguments are unchanged.
//! The unit handoff follows the #558 compiled-judge runtime's exit-5 rule.
#[cfg(verus_keep_ghost)]
use crate::compiler_matrix::valid_values;
use crate::compiler_matrix::{MatrixValue, validate_values};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

pub(crate) enum Operation {
    Prepare,
    Coordinate,
    Local,
    Assigned,
}

#[cfg_attr(verus_keep_ghost,verus_spec(op => ensures
    (op == Some(Operation::Prepare)) == (name@ == "compiler-coordinate-prepare"@),
    (op == Some(Operation::Coordinate)) == (name@ == "compiler-coordinate"@),
    (op == Some(Operation::Local)) == (name@ == "compiler-coordinate-local"@),
    (op == Some(Operation::Assigned)) == (name@ == "compiler-assigned"@),
    op.is_none() == (name@ != "compiler-coordinate-prepare"@ && name@ != "compiler-coordinate"@
        && name@ != "compiler-coordinate-local"@ && name@ != "compiler-assigned"@)
))]
pub(crate) fn operation(name: &str) -> Option<Operation> {
    if name == "compiler-coordinate-prepare" {
        Some(Operation::Prepare)
    } else if name == "compiler-coordinate" {
        Some(Operation::Coordinate)
    } else if name == "compiler-coordinate-local" {
        Some(Operation::Local)
    } else if name == "compiler-assigned" {
        Some(Operation::Assigned)
    } else {
        None
    }
}

enum Receipts {
    Digest,
    Inline,
    FromPlan,
    Selected,
}

#[cfg_attr(verus_keep_ghost,verus_spec(input => ensures
    input.is_none() == (digest && inline),
    (input == Some(Receipts::Digest)) == (digest && !inline),
    (input == Some(Receipts::Inline)) == (!digest && inline),
    (input == Some(Receipts::FromPlan)) == (!digest && !inline && !matrix),
    (input == Some(Receipts::Selected)) == (!digest && !inline && matrix)
))]
fn receipt_input(digest: bool, inline: bool, matrix: bool) -> Option<Receipts> {
    if digest && inline {
        None
    } else if digest {
        Some(Receipts::Digest)
    } else if inline {
        Some(Receipts::Inline)
    } else if !matrix {
        Some(Receipts::FromPlan)
    } else {
        Some(Receipts::Selected)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(worker => ensures
    (worker == Some(true)) == (phase@ == "units"@ && valid),
    (worker == Some(false)) == (phase@ == "shards"@ && valid),
    worker.is_none() == (!valid || (phase@ != "units"@ && phase@ != "shards"@))
))]
fn worker_phase(phase: &str, valid: bool) -> Option<bool> {
    if !valid {
        None
    } else if phase == "units" {
        Some(true)
    } else if phase == "shards" {
        Some(false)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == (bytes <= 67108864)))]
fn inline_size(bytes: usize) -> bool {
    bytes <= 64 * 1024 * 1024
}

// Environment snapshot as in runCompilerDispatch. Paths and process I/O
// stay in the adapter. The proof observes each result, including failures.
struct Inputs<'a> {
    matrices: &'a str,
    active: &'a str,
    units: &'a str,
    shards: &'a str,
    phase: &'a str,
    bundle: &'a str,
    digest: &'a str,
    inline: &'a str,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn option<'a>(args: Seq<&'a str>, flag: &'a str, value: &'a str) -> Seq<&'a str> {
    if value@ == ""@ { args } else { args.push(flag).push(value) }
}

spec fn flags<'a>(input: &Inputs<'a>, local: bool) -> Seq<&'a str> {
    let args = if local { seq!["--local"] }
        else if input.matrices@ == "true"@ { seq!["--matrix"] } else { seq![] };
    let args = option(args, "--max-active", input.active);
    let args = option(args, "--units-per-batch", input.units);
    option(args, "--shards-per-batch", input.shards)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(args)@ == option(old(args)@, flag, value),
))]
fn push_option<'a>(args: &mut Vec<&'a str>, flag: &'a str, value: &'a str) {
    if value != "" {
        args.push(flag);
        args.push(value);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(args => ensures args@ == flags(input, local)))]
fn coordinator_flags<'a>(input: &Inputs<'a>, local: bool) -> Vec<&'a str> {
    let mut args = Vec::new();
    if local {
        args.push("--local");
    } else if input.matrices == "true" {
        args.push("--matrix");
    }
    push_option(&mut args, "--max-active", input.active);
    push_option(&mut args, "--units-per-batch", input.units);
    push_option(&mut args, "--shards-per-batch", input.shards);
    args
}

#[cfg_attr(verus_keep_ghost, verus_spec(is_digest => ensures
    is_digest == (bytes@.len() >= 7 && bytes@.subrange(0,7) == "sha256:".spec_bytes())
))]
fn bundle_digest(bytes: &[u8]) -> bool {
    bytes.len() >= 7 && crate::publication_policy::equal_bytes(&bytes[0..7], "sha256:".as_bytes())
}

enum WorkerExit<E> {
    Done,
    Failed(E),
    Declined(E),
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out == if code == Some(5) {WorkerExit::Declined(error)} else {WorkerExit::Failed(error)}
))]
fn worker_failure<E>(code: Option<i32>, error: E) -> WorkerExit<E> {
    if code == Some(5) {
        WorkerExit::Declined(error)
    } else {
        WorkerExit::Failed(error)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
enum Call<E,V> {
    Prepare(Result<(),E>),
    Producer(Result<bool,E>),
    Move(Result<(),E>),
    Attempt(Result<(),E>),
    Coordinate(Seq<Seq<char>>,Result<(),E>),
    Bundle(bool,Result<(),E>),
    Select(Result<(String,Vec<V>),E>),
    Parse(Seq<char>,Result<(String,Vec<V>),E>),
    Directory(Result<(),E>),
    Receipt(Receipts,Result<(),E>),
    Save(Vec<V>,Result<(),E>),
    Lookup(Result<bool,E>),
    Worker(Seq<char>,Option<bool>,WorkerExit<E>),
    Handoff(bool,Result<bool,E>),
}

trait Dispatch {
    type Error;
    type Value: MatrixValue;
    spec fn calls(&self) -> Seq<Call<Self::Error,Self::Value>>;
    fn invalid(&self, message: &'static str) -> Self::Error;
    fn prepare(&mut self) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Prepare(r));
    fn producer(&mut self) -> (r: Result<bool,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Producer(r));
    fn move_producer(&mut self) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Move(r));
    fn parent_attempt(&mut self) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Attempt(r));
    fn coordinate(&mut self, args: Vec<&str>) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Coordinate(args@.map_values(|s: &str| s@),r));
    fn bundle_index(&mut self, bundle: &str) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Bundle(true,r));
    fn inline_bundle(&mut self, bundle: &str) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Bundle(false,r));
    fn select(&mut self) -> (r: Result<(String, Vec<Self::Value>),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Select(r));
    fn parse(&mut self, phase: &str) -> (r: Result<(String, Vec<Self::Value>),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Parse(phase@,r)),
            r is Ok ==> r->Ok_0.0@ == phase@;
    fn directory(&mut self) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Directory(r));
    fn receipt_index(&mut self, digest: &str) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Receipt(Receipts::Digest,r));
    fn inline_receipts(&mut self, data: &str) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Receipt(Receipts::Inline,r));
    fn plan_receipts(&mut self) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Receipt(Receipts::FromPlan,r));
    fn save(&mut self, values: Vec<Self::Value>) -> (r: Result<(),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Save(values,r));
    fn lookup(&mut self) -> (r: Result<bool,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Lookup(r));
    fn worker(&mut self, name: &str, lookup: Option<bool>) -> (r: WorkerExit<Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Worker(name@,lookup,r));
    fn handoff(&mut self, lookup: bool) -> (r: Result<bool,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Handoff(lookup,r));
}
}

#[cfg(not(verus_keep_ghost))]
trait Dispatch {
    type Error;
    type Value: MatrixValue;
    fn invalid(&self, message: &'static str) -> Self::Error;
    fn prepare(&mut self) -> Result<(), Self::Error>;
    fn producer(&mut self) -> Result<bool, Self::Error>;
    fn move_producer(&mut self) -> Result<(), Self::Error>;
    fn parent_attempt(&mut self) -> Result<(), Self::Error>;
    fn coordinate(&mut self, args: Vec<&str>) -> Result<(), Self::Error>;
    fn bundle_index(&mut self, bundle: &str) -> Result<(), Self::Error>;
    fn inline_bundle(&mut self, bundle: &str) -> Result<(), Self::Error>;
    fn select(&mut self) -> Result<(String, Vec<Self::Value>), Self::Error>;
    fn parse(&mut self, phase: &str) -> Result<(String, Vec<Self::Value>), Self::Error>;
    fn directory(&mut self) -> Result<(), Self::Error>;
    fn receipt_index(&mut self, digest: &str) -> Result<(), Self::Error>;
    fn inline_receipts(&mut self, data: &str) -> Result<(), Self::Error>;
    fn plan_receipts(&mut self) -> Result<(), Self::Error>;
    fn save(&mut self, values: Vec<Self::Value>) -> Result<(), Self::Error>;
    fn lookup(&mut self) -> Result<bool, Self::Error>;
    fn worker(&mut self, name: &str, lookup: Option<bool>) -> WorkerExit<Self::Error>;
    fn handoff(&mut self, lookup: bool) -> Result<bool, Self::Error>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prepared<E,V>(log: Seq<Call<E,V>>, i: int, out: Result<(),E>) -> bool {
    let n = log.len() - i;
    n >= 1 && match log[i] {
        Call::Prepare(Err(e)) => n == 1 && out == Err(e),
        Call::Prepare(Ok(())) => n >= 2 && match log[i+1] {
            Call::Producer(Err(e)) => n == 2 && out == Err(e),
            Call::Producer(Ok(false)) => n == 2 && out == Ok(()),
            Call::Producer(Ok(true)) => n >= 3 && match log[i+2] {
                Call::Move(Err(e)) => n == 3 && out == Err(e),
                Call::Move(Ok(())) => n == 4 && log[i+3] == Call::<E,V>::Attempt(out),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

spec fn worker_run<E,V>(log: Seq<Call<E,V>>, i: int, units: bool, out: Result<(),E>) -> bool {
    let n = log.len() - i;
    n >= 1 && if !units {
        n == 1 && match log[i] {
            Call::Worker(name,None,exit) => name == "run-compiler-shard-batch"@ && match exit {
                WorkerExit::Done => out == Ok(()),
                WorkerExit::Failed(e) | WorkerExit::Declined(e) => out == Err(e),
            },
            _ => false,
        }
    } else {
        match log[i] {
            Call::Lookup(Err(e)) => n == 1 && out == Err(e),
            Call::Lookup(Ok(b)) => n >= 2 && match log[i+1] {
                Call::Worker(name,Some(enabled),exit) => name == "run-compiler-units"@ && enabled == b && match exit {
                    WorkerExit::Done => n == 2 && out == Ok(()),
                    WorkerExit::Failed(e) => n == 2 && out == Err(e),
                    WorkerExit::Declined(e) => n == 3 && match log[i+2] {
                        Call::Handoff(enabled,r) => enabled == b && match r {
                            Ok(true) => out == Ok(()),
                            Ok(false) => out == Err(e),
                            Err(error) => out == Err(error),
                        },
                        _ => false,
                    },
                },
                _ => false,
            },
            _ => false,
        }
    }
}

spec fn worker<E,V>(log: Seq<Call<E,V>>, i: int, values: Vec<V>, units: bool, out: Result<(),E>) -> bool {
    let n = log.len() - i;
    n >= 1 && match log[i] {
        Call::Save(v,r) => v == values && match r {
            Err(e) => n == 1 && out == Err(e),
            Ok(()) => worker_run(log,i+1,units,out),
        },
        _ => false,
    }
}

spec fn receipts<E,V>(log: Seq<Call<E,V>>, i: int, input: &Inputs, values: Vec<V>, units: bool, out: Result<(),E>) -> bool {
    let digest = input.digest@ != ""@;
    let inline = input.inline@ != ""@;
    if digest && inline {
        log.len() == i && out is Err
    } else if !digest && !inline && input.phase@ == "matrix"@ {
        worker(log,i,values,units,out)
    } else {
        log.len() > i && match log[i] {
            Call::Receipt(source,r) => source == (if digest { Receipts::Digest } else if inline { Receipts::Inline } else { Receipts::FromPlan })
                && match r {
                    Err(e) => log.len() == i+1 && out == Err(e),
                    Ok(()) => worker(log,i+1,values,units,out),
                },
            _ => false,
        }
    }
}

spec fn assigned<E,V: MatrixValue>(log: Seq<Call<E,V>>, i: int, input: &Inputs, row: Result<(String,Vec<V>),E>, out: Result<(),E>) -> bool {
    match row {
        Err(e) => log.len() == i && out == Err(e),
        Ok((phase,values)) => {
            let units = phase@ == "units"@;
            if !valid_values(units,values@) || (!units && phase@ != "shards"@) {
                log.len() == i && out is Err
            } else {
                log.len() > i && match log[i] {
                    Call::Directory(Err(e)) => log.len() == i+1 && out == Err(e),
                    Call::Directory(Ok(())) => receipts(log,i+1,input,values,units,out),
                    _ => false,
                }
            }
        },
    }
}

spec fn dispatched<E,V: MatrixValue>(log: Seq<Call<E,V>>, i: int, operation: Operation, input: &Inputs, out: Result<(),E>) -> bool {
    match operation {
        Operation::Prepare => prepared(log,i,out),
        Operation::Coordinate | Operation::Local => log.len() == i+1 && log[i] ==
            Call::<E,V>::Coordinate(flags(input, operation is Local).map_values(|s: &str| s@),out),
        Operation::Assigned => if input.phase@ != "matrix"@ {
            log.len() > i && match log[i] {
                Call::Parse(p,r) => p == input.phase@ && (r is Ok ==> r->Ok_0.0@ == p)
                    && assigned(log,i+1,input,r,out),
                _ => false,
            }
        } else if input.bundle@ == ""@ {
            log.len() == i && out is Err
        } else {
            let bytes = input.bundle.spec_bytes();
            log.len() > i && match log[i] {
                Call::Bundle(digest,r) => digest == (bytes.len() >= 7 && bytes.subrange(0,7) == "sha256:".spec_bytes())
                    && match r {
                        Err(e) => log.len() == i+1 && out == Err(e),
                        Ok(()) => log.len() >= i+2 && match log[i+1] {
                            Call::Select(row) => assigned(log,i+2,input,row,out),
                            _ => false,
                        },
                    },
                _ => false,
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    forall|j:int| 0 <= j < old(io).calls().len() ==> (#[trigger] final(io).calls()[j]) == old(io).calls()[j],
    assigned(final(io).calls(),old(io).calls().len() as int,input,row,out),
))]
fn run_assigned<D: Dispatch>(
    io: &mut D,
    input: &Inputs,
    row: Result<(String, Vec<D::Value>), D::Error>,
) -> Result<(), D::Error> {
    let (phase, values) = row?;
    let valid = validate_values(phase.as_str(), values.as_slice()).is_ok();
    let units = match worker_phase(phase.as_str(), valid) {
        Some(units) => units,
        None => return Err(io.invalid("invalid compiler assignment")),
    };
    io.directory()?;
    match receipt_input(
        input.digest != "",
        input.inline != "",
        input.phase == "matrix",
    ) {
        None => return Err(io.invalid("multiple compiler receipt inputs")),
        Some(Receipts::Digest) => io.receipt_index(input.digest)?,
        Some(Receipts::Inline) => io.inline_receipts(input.inline)?,
        Some(Receipts::FromPlan) => io.plan_receipts()?,
        Some(Receipts::Selected) => {}
    }
    io.save(values)?;
    run_worker(io, units)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    forall|j:int| 0 <= j < old(io).calls().len() ==> (#[trigger] final(io).calls()[j]) == old(io).calls()[j],
    worker_run(final(io).calls(),old(io).calls().len() as int,units,out),
))]
fn run_worker<D: Dispatch>(io: &mut D, units: bool) -> Result<(), D::Error> {
    if units {
        let lookup = io.lookup()?;
        match io.worker("run-compiler-units", Some(lookup)) {
            WorkerExit::Done => Ok(()),
            WorkerExit::Failed(error) => Err(error),
            WorkerExit::Declined(original) => {
                if io.handoff(lookup)? {
                    Ok(())
                } else {
                    Err(original)
                }
            }
        }
    } else {
        match io.worker("run-compiler-shard-batch", None) {
            WorkerExit::Done => Ok(()),
            WorkerExit::Failed(error) | WorkerExit::Declined(error) => Err(error),
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    dispatched(final(io).calls(),old(io).calls().len() as int,operation,input,out),
))]
fn run_compiler_dispatch<D: Dispatch>(
    io: &mut D,
    operation: Operation,
    input: &Inputs,
) -> Result<(), D::Error> {
    match operation {
        Operation::Prepare => {
            io.prepare()?;
            if io.producer()? {
                io.move_producer()?;
                io.parent_attempt()?;
            }
            Ok(())
        }
        Operation::Coordinate => io.coordinate(coordinator_flags(input, false)),
        Operation::Local => io.coordinate(coordinator_flags(input, true)),
        Operation::Assigned => {
            let row = if input.phase == "matrix" {
                if input.bundle == "" {
                    return Err(io.invalid("missing compiler matrix bundle"));
                }
                if bundle_digest(input.bundle.as_bytes()) {
                    io.bundle_index(input.bundle)?;
                } else {
                    io.inline_bundle(input.bundle)?;
                }
                io.select()
            } else {
                io.parse(input.phase)
            };
            run_assigned(io, input, row)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::{
        checkpoint_sdk::runtime::{assigned_receipts, compiler_lookup_in_dev},
        compiler_checkpoint::runtime::{publisher, with_job},
    };
    use crate::publication_policy::BRANCH;
    use base64::Engine;
    use flate2::read::MultiGzDecoder;
    use lean_build_cache::{
        admission::{Denied, require_compiler_dispatch},
        transport::CacheError,
    };
    use serde_json::Value;
    use std::{
        env,
        error::Error,
        ffi::OsString,
        fmt, fs,
        io::Read,
        path::Path,
        process::{Command, ExitCode, ExitStatus},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const MAX_BUFFER: usize = 64 * 1024 * 1024;

    #[derive(Debug)]
    struct CommandFailed(ExitStatus);

    impl fmt::Display for CommandFailed {
        // verus-boundary 29a6e6b1e4e29ad7c6afe68d32a88e20ed223e2c7e97d824a4b9dee87355c437 Render the original command exit status without parsing the diagnostic.
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "compiler command failed: {}", self.0)
        }
    }

    impl Error for CommandFailed {}

    // Command and Actions I/O only. The dispatch and validation below also
    // run under the mock, including actual argument construction and file order.
    trait Actions {
        fn execute(&mut self, cmd: &mut Command, capture: bool) -> Result<Vec<u8>>;
        fn generation(
            &mut self,
            digest: &str,
            path: &Path,
        ) -> Result<std::result::Result<(), CacheError>>;
        fn lookup(&mut self) -> Result<bool>;
        fn handoff(&mut self, paths: &[OsString; 4], lookup: bool) -> Result<bool>;
    }

    struct Runner;
    impl Actions for Runner {
        // verus-boundary 7c4841ab218ba1d6f750ea20d4d903038a54c44a289f66ac8a4b3f6ecff42da5 Capture bounded child stdout or inherit the runner streams and return the process exit status.
        fn execute(&mut self, cmd: &mut Command, capture: bool) -> Result<Vec<u8>> {
            if capture {
                return crate::plan_action::runtime::capture(cmd, MAX_BUFFER)
                    .map_err(|code| format!("compiler command failed: {code}").into());
            }
            let status = cmd.status()?;
            if !status.success() {
                return Err(CommandFailed(status).into());
            }
            Ok(Vec::new())
        }
        // verus-boundary df94a08e91c9f507aa9c9f7b040f31c78681351f4a6e9104a9d4c601810bcc1a Delegate the digest and destination to the Actions checkpoint SDK and forward its typed I/O result.
        fn generation(
            &mut self,
            digest: &str,
            path: &Path,
        ) -> Result<std::result::Result<(), CacheError>> {
            assigned_receipts(digest, path)
        }
        // verus-boundary 12ab805d2a08fea9449989f4d61ceb664cb9269bb1c8c8cdada25e974bb9918a Observe the checkpoint SDK's unit lookup setting for this runner.
        fn lookup(&mut self) -> Result<bool> {
            compiler_lookup_in_dev()
        }
        // verus-boundary 221d5ce044609095143925a5419f8a8bc6aa4818d92dab897d3ade445a3d28f2 Pass the native runner paths and known lookup flag to the same authorized worker.
        fn handoff(&mut self, paths: &[OsString; 4], lookup: bool) -> Result<bool> {
            crate::assigned_units::runtime::resume_assignment(paths, lookup)
        }
    }

    #[derive(Debug)]
    struct Generation(CacheError, String);
    impl fmt::Display for Generation {
        // verus-boundary 3d3dbb4dccb76a0c2e475542ee09b06660c3536a72488b93472cef3ddcf6c68e Render the generation index SDK diagnostic and digest for stderr.
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let message = match self.0 {
                CacheError::Miss => "missing Actions generation index",
                CacheError::Corrupt => "corrupt Actions generation index",
                _ => "failed to read Actions generation index",
            };
            write!(f, "{message} {}", self.1)
        }
    }
    impl Error for Generation {}
    // verus-boundary fb559a4f2a928320920382173b3bf930e47b13e3906c210fd6e9fee53a26e008 Write the observed error to stderr and expose the transport CacheError::exit_code result or ordinary process failure.
    fn failure(error: Box<dyn Error>) -> u8 {
        eprintln!("LEAN_ACTIONS_SHARDS {error}");
        error
            .downcast_ref::<Generation>()
            .map_or(1, |e| e.0.exit_code())
    }

    // verus-boundary 4b096643ed3a6fea3f895e990bdedcf05415b7fe919c298510672944c21b5b1d Adapt the SDK generation response to the runner error type and preserve the failed digest.
    fn generation_index(io: &mut impl Actions, digest: &str, path: &Path) -> Result<()> {
        io.generation(digest, path)?
            .map_err(|e| Generation(e, digest.to_owned()).into())
    }

    // verus-boundary 5f00d45f5da921fad37af0083d2a589df5f4d8b430f5a403bedb2b8b5a3ceb00 Decode Node-compatible base64 and bounded gzip bytes and write the caller-selected temporary file using the verified inline_size bound.
    fn inline_file(encoded: &str, path: &Path) -> Result<()> {
        // Buffer.from(..., "base64") also accepts URL-safe and unpadded input.
        let mut input: Vec<u8> = encoded
            .bytes()
            .take_while(|&b| b != b'=')
            .filter_map(|b| match b {
                b'-' => Some(b'+'),
                b'_' => Some(b'/'),
                b'+' | b'/' | b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' => Some(b),
                _ => None,
            })
            .collect();
        if input.len() % 4 == 1 {
            input.pop();
        }
        let decoder = base64::engine::GeneralPurpose::new(
            &base64::alphabet::STANDARD,
            base64::engine::general_purpose::NO_PAD.with_decode_allow_trailing_bits(true),
        );
        let compressed = decoder.decode(input)?;
        let mut bytes = Vec::new();
        MultiGzDecoder::new(compressed.as_slice())
            .take(MAX_BUFFER as u64 + 1)
            .read_to_end(&mut bytes)?;
        if !inline_size(bytes.len()) {
            return Err("compiler metadata exceeds buffer".into());
        }
        fs::write(path, bytes)?;
        Ok(())
    }

    struct Publisher<'a, A: Actions> {
        io: &'a mut A,
        temp: &'a Path,
        launcher: &'a Path,
        env: &'a dyn Fn(&str) -> Option<String>,
        paths: [OsString; 4],
    }

    // JSON.parse and Number.isSafeInteger also accept 1e1 and -0. Decode
    // those spellings before applying the pinned selector's value checks.
    // verus-boundary d94873bfb0613aaa0a3bf87c8b8e026b955da36547466e60c97fd5fba2134363 Decode a JSON array and normalize equivalent Node integer spellings before the verified validate_values call.
    fn assignment(phase: String, assignments: Value) -> Result<(String, Vec<Value>)> {
        let Value::Array(mut values) = assignments else {
            return Err("invalid compiler assignment".into());
        };
        if phase == "shards" {
            for value in values.iter_mut() {
                if let Some(n) = value.as_f64().filter(|n| *n >= 0.0 && n.fract() == 0.0) {
                    *value = Value::from(n as u64);
                }
            }
        }
        Ok((phase, values))
    }

    // verus-boundary 2f3ce9a69173fb3824e213289845260a3bee62f89e73596150b8d418407461ad Join the four fixed child handoff filenames to the native runner directory.
    fn worker_paths(temp: &Path) -> [OsString; 4] {
        [
            "module-plan.json",
            "compiler-assignment.json",
            "compiler-receipts.json",
            "compiler-result/result.json",
        ]
        .map(|path| temp.join(path).into_os_string())
    }

    impl<A: Actions> Dispatch for Publisher<'_, A> {
        type Error = Box<dyn Error>;
        type Value = Value;

        // verus-boundary 6827e54b43e58ebaaff6aafbd65923661531cb2b7d72c8f9ea6e57e642116f19 Convert the verified action's diagnostic string to the runner error type.
        fn invalid(&self, message: &'static str) -> Self::Error {
            message.into()
        }

        // verus-boundary 5ae32435b570f2333a51d5b72c5230f81203b386f6574e3e7ed3b67d5c0ee138 Run the sibling coordinator with --prepare-only and the two original paths and forward its status.
        fn prepare(&mut self) -> Result<()> {
            self.io.execute(
                Command::new(self.launcher.with_file_name("compiler-release-coordinator"))
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                    .args(["--prepare-only", "--plan"])
                    .arg(self.temp.join("module-plan.json"))
                    .arg("--directory")
                    .arg(self.temp.join("compiler-resume")),
                false,
            )?;
            Ok(())
        }

        // verus-boundary 974b12f05b7dc1501052b1d9692349cb952bf2584b8528d94673307f4e40e9da Observe the compiler-producer directory entry in RUNNER_TEMP and report directory read errors.
        fn producer(&mut self) -> Result<bool> {
            let entries = fs::read_dir(self.temp)?
                .map(|entry| entry.map(|e| e.file_name()))
                .collect::<std::io::Result<Vec<_>>>()?;
            Ok(entries.iter().any(|name| name == "compiler-producer"))
        }

        // verus-boundary c3ec3aaa1f947f3d1b2bdd4cec144a903d9ef60adcc7214db8ac3ba732fc5f52 Rename compiler-producer into compiler-resume and return the OS result.
        fn move_producer(&mut self) -> Result<()> {
            Ok(fs::rename(
                self.temp.join("compiler-producer"),
                self.temp.join("compiler-resume/compiler-producer"),
            )?)
        }

        // verus-boundary 539578888aabc0373e266d45b87a1f162de3e103be737129752c265c8bf20f70 Write the observed GITHUB_RUN_ATTEMPT and trailing newline into the moved producer.
        fn parent_attempt(&mut self) -> Result<()> {
            let attempt = (self.env)("GITHUB_RUN_ATTEMPT").unwrap_or_else(|| "undefined".into());
            Ok(fs::write(
                self.temp
                    .join("compiler-resume/compiler-producer/parent-attempt"),
                format!("{attempt}\n"),
            )?)
        }

        // verus-boundary 4e832978fe8cdca8407b37e588a604cfd0037ae09f7b6a8d1b4bc8d3547cc3b0 Pass the plan, pending file and verified optional arguments verbatim to the sibling coordinator.
        fn coordinate(&mut self, args: Vec<&str>) -> Result<()> {
            let resume = self.temp.join("compiler-resume");
            self.io.execute(
                Command::new(self.launcher.with_file_name("compiler-release-coordinator"))
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                    .arg("--plan")
                    .arg(resume.join("module-plan.json"))
                    .arg("--pending")
                    .arg(resume.join("pending.json"))
                    .args(args),
                false,
            )?;
            Ok(())
        }

        // verus-boundary b7c26ceda27d2724ce53877befc457281b3ff9f7f917dbaee3f34a612d257a43 Decode the sha256 wire prefix and invoke the SDK for the compiler-bundle.json destination.
        fn bundle_index(&mut self, bundle: &str) -> Result<()> {
            let digest = bundle
                .strip_prefix("sha256:")
                .ok_or("missing compiler matrix bundle")?;
            generation_index(self.io, digest, &self.temp.join("compiler-bundle.json"))
        }

        // verus-boundary fbcc4fbad958754a371bcd4d5336595f9b471bedb956bc9550b2c057bd169dc1 Decode and write the inline bundle to compiler-bundle.json.
        fn inline_bundle(&mut self, bundle: &str) -> Result<()> {
            inline_file(bundle, &self.temp.join("compiler-bundle.json"))
        }

        // verus-boundary 676636f14f820d8a0b59bc36d5b13a6413a786cfc136c7e4887ce3f46e323f41 Capture select-compiler-matrix output with its scoped receipts path and decode the returned phase and assignment fields.
        fn select(&mut self) -> Result<(String, Vec<Value>)> {
            let data = self.io.execute(
                Command::new(self.launcher)
                    .arg("select-compiler-matrix")
                    .arg(self.temp.join("module-plan.json"))
                    .arg(self.temp.join("compiler-bundle.json"))
                    .arg(self.temp.join("compiler-receipts.json"))
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1"),
                true,
            )?;
            let mut selected: Value = serde_json::from_slice(&data)?;
            assignment(
                selected["phase"].as_str().unwrap_or_default().to_owned(),
                selected
                    .get_mut("assignment")
                    .ok_or("invalid compiler assignment")?
                    .take(),
            )
        }

        // verus-boundary 605e81de5565235c32402413a87921c53d8052f7872b50658796b66135ab1b28 Read COMPILER_ASSIGNMENT and decode its JSON under the supplied direct phase.
        fn parse(&mut self, phase: &str) -> Result<(String, Vec<Value>)> {
            let json = (self.env)("COMPILER_ASSIGNMENT").unwrap_or_default();
            assignment(phase.to_owned(), serde_json::from_str(&json)?)
        }

        // verus-boundary 7923ca0f68185d9503bba05972a3be0df656a3c7b59108e85732a12ff20a3df3 Create the compiler-result directory and surface filesystem errors.
        fn directory(&mut self) -> Result<()> {
            Ok(fs::create_dir_all(self.temp.join("compiler-result"))?)
        }

        // verus-boundary 97061aa558e7f1ef423a9512b7f9ef545eb83412ae9cf8bae099be2ab6ab46b8 Call the SDK for the supplied digest and compiler-receipts.json destination.
        fn receipt_index(&mut self, digest: &str) -> Result<()> {
            generation_index(self.io, digest, &self.temp.join("compiler-receipts.json"))
        }

        // verus-boundary 3d81a40d734eafd61a264232f9e8ef3dfb4edf66be326cf9947d62973226db47 Decode and write the inline parent receipts to compiler-receipts.json.
        fn inline_receipts(&mut self, data: &str) -> Result<()> {
            inline_file(data, &self.temp.join("compiler-receipts.json"))
        }

        // verus-boundary afa0ba0fd80b2b64caf0d7858cbf5c9a0a8819944754087e667ec15830c65bf2 Capture compiler-receipts output for the pinned plan and write the returned bytes to compiler-receipts.json.
        fn plan_receipts(&mut self) -> Result<()> {
            let data = self.io.execute(
                Command::new(self.launcher)
                    .arg("compiler-receipts")
                    .arg(self.temp.join("module-plan.json"))
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1"),
                true,
            )?;
            Ok(fs::write(self.temp.join("compiler-receipts.json"), data)?)
        }

        // verus-boundary 5a2f6351687965c7a0a01292de19d92c55b1cc41929747b990b2434769ceab89 Serialize the supplied assignment as JSON and write compiler-assignment.json.
        fn save(&mut self, values: Vec<Value>) -> Result<()> {
            Ok(fs::write(
                self.temp.join("compiler-assignment.json"),
                serde_json::to_vec(&values)?,
            )?)
        }

        // verus-boundary 91408836cde8342f5e2da6f8a9fa19e5133ad1413a6390de5a2f608f85d61c6f Forward the checkpoint lookup observation or error to the units branch.
        fn lookup(&mut self) -> Result<bool> {
            self.io.lookup()
        }

        // verus-boundary 1f0e3c7b3d3498be8bcefd01551a167a813349f19b0c3162516ed1835bd9447b Invoke the worker on the same four paths and forward its typed exit.
        fn worker(&mut self, name: &str, lookup: Option<bool>) -> WorkerExit<Self::Error> {
            let mut cmd = Command::new(self.launcher);
            cmd.env("LEAN_MODULE_ACTIONS_CACHE", "1");
            if let Some(enabled) = lookup {
                cmd.env("LEAN_COMPILER_UNIT_LOOKUP", if enabled { "1" } else { "0" });
            }
            match self.io.execute(cmd.arg(name).args(&self.paths), false) {
                Ok(_) => WorkerExit::Done,
                Err(error) => {
                    let code = error
                        .downcast_ref::<CommandFailed>()
                        .and_then(|e| e.0.code());
                    worker_failure(code, error)
                }
            }
        }

        // verus-boundary f687c0918939a9249b228545e3afc682b487441042bceccf1c456a91263affd4 Forward the original four paths and lookup observation to the in-process handoff.
        fn handoff(&mut self, lookup: bool) -> Result<bool> {
            self.io.handoff(&self.paths, lookup)
        }
    }

    // verus-boundary c6dbf78daf56e624e7e5bf20b7cb80675c9a0c7baf48d435b5f25374b4022bc5 Supply the original job inputs, fixed paths and process adapter to run_compiler_dispatch.
    fn dispatch_env(
        io: &mut impl Actions,
        operation: Operation,
        temp: &Path,
        launcher: &Path,
        env: impl Fn(&str) -> Option<String>,
    ) -> Result<()> {
        let input = |key: &str| env(key).unwrap_or_default();
        run_compiler_dispatch(
            &mut Publisher {
                io,
                temp,
                launcher,
                paths: worker_paths(temp),
                env: &env,
            },
            operation,
            &Inputs {
                matrices: &input("COMPILER_DISPATCH_MATRICES"),
                active: &input("COMPILER_MAX_ACTIVE"),
                units: &input("COMPILER_UNITS_PER_BATCH"),
                shards: &input("COMPILER_SHARDS_PER_BATCH"),
                phase: &input("COMPILER_PHASE"),
                bundle: &input("COMPILER_BUNDLE"),
                digest: &input("COMPILER_RECEIPT_DIGEST"),
                inline: &input("COMPILER_RECEIPTS"),
            },
        )
    }

    // verus-boundary 3b6b572d236e3d9d21930c36aa2088699b086667c8edc8c60a4a0c013ca5b75d Feed the bound job environment into the existing parent or child admission and preserve its diagnostics.
    fn authorize(assigned: bool) -> Result<()> {
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        with_job(|job| require_compiler_dispatch(&refs, job, assigned))?
            .map_err(|e| match e {
                Denied::PublisherRequired => {
                    format!("shared cache writes require the protected {BRANCH} Release publisher")
                }
                Denied::CompilerChildRequired => {
                    "compiler assignment requires the protected child workflow".to_owned()
                }
            })?;
        Ok(())
    }

    // verus-boundary 9f63ef77fc912c6f9c03ba1c80759961611ee78ec49d7521b04a0ab43134d204 Supply the original runner paths and environment to dispatch_env only after the existing role check.
    pub(crate) fn job(operation: Operation) -> ExitCode {
        let execute = || -> Result<()> {
            authorize(matches!(operation, Operation::Assigned))?;
            let temp = env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?;
            dispatch_env(
                &mut Runner,
                operation,
                Path::new(&temp),
                &env::current_exe()?,
                |key| env::var(key).ok(),
            )
        };
        match execute() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => ExitCode::from(failure(e)),
        }
    }

    // verus-boundary e6237865c8d4afb7deacf3dbad0de7860e0c96645ad8e982b816edabe410e874 Convert the phase and four OS paths into the existing worker adapter. The child commands still validate plan, assignment and receipts before operating.
    fn local_worker(
        io: &mut impl Actions,
        temp: &Path,
        launcher: &Path,
        phase: &OsString,
        paths: [OsString; 4],
    ) -> Result<()> {
        let units = worker_phase(phase.to_str().unwrap_or_default(), true)
            .ok_or("invalid compiler assignment")?;
        run_worker(
            &mut Publisher {
                io,
                temp,
                launcher,
                env: &|key| env::var(key).ok(),
                paths,
            },
            units,
        )
    }

    // verus-boundary 72f48b43191f51bd39d10cb8d715f2c60b3a0f950cda948446e27334e1eec715 Enforce the existing protected parent gate, then decode the private coordinator call or its empty admission probe.
    pub(crate) fn local_batch(args: &[OsString]) -> ExitCode {
        let execute = || -> Result<()> {
            authorize(false)?;
            if args.is_empty() {
                return Ok(());
            }
            let [phase, plan, assignment, receipts, result] = args else {
                return Err("expected phase, plan, assignment, receipts and result".into());
            };
            let temp = env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?;
            local_worker(
                &mut Runner,
                Path::new(&temp),
                &env::current_exe()?,
                phase,
                [plan.clone(), assignment.clone(), receipts.clone(), result.clone()],
            )
        };
        match execute() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => ExitCode::from(failure(e)),
        }
    }

    // test-generation.mjs:1268–1418. The Rust command mock observes the
    // production argv, environment and files without calling external tools.
    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;
        use flate2::{Compression, write::GzEncoder};
        use serde_json::json;
        use std::{
            collections::BTreeMap, io::Write, os::unix::process::ExitStatusExt, path::PathBuf,
        };

        #[derive(Default)]
        struct Mock {
            calls: Vec<String>,
            selected: Option<Value>,
            generation: Option<CacheError>,
            reject: bool,
            lookup: bool,
            worker_exit: Option<ExitStatus>,
            worker_error: Option<&'static str>,
            handoff_result: Option<std::result::Result<bool, &'static str>>,
            worker_paths: Option<[OsString; 4]>,
        }

        impl Actions for Mock {
            fn execute(&mut self, cmd: &mut Command, capture: bool) -> Result<Vec<u8>> {
                let env: BTreeMap<_, _> = cmd
                    .get_envs()
                    .map(|(k, v)| (k.to_str().unwrap(), v.unwrap().to_str().unwrap()))
                    .collect();
                let args: Vec<_> = cmd.get_args().map(|v| v.to_str().unwrap()).collect();
                if cmd.get_program() == "/dist/compiler-release-coordinator" {
                    assert_eq!(env["LEAN_MODULE_ACTIONS_CACHE"], "1");
                    assert!(!capture);
                    self.calls.push(args.join(" "));
                    return if self.reject {
                        Err("coordinator failed".into())
                    } else {
                        Ok(vec![])
                    };
                }
                assert_eq!(cmd.get_program(), "/dist/trureturing-compiler-publication");
                self.calls.push(args[0].to_owned());
                let root = Path::new(args[1]).parent().unwrap();
                assert_eq!(Path::new(args[1]), root.join("module-plan.json"));
                match args[0] {
                    "select-compiler-matrix" => {
                        assert!(capture);
                        assert_eq!(args.len(), 4);
                        assert_eq!(Path::new(args[2]), root.join("compiler-bundle.json"));
                        assert_eq!(Path::new(args[3]), root.join("compiler-receipts.json"));
                        assert_eq!(fs::read(args[2])?, b"{}");
                        if self.reject {
                            return Err("rejected matrix".into());
                        }
                        let selected = self.selected.as_ref().unwrap();
                        let scoped = if selected["phase"] == "units" {
                            json!({ "a".repeat(64): {"version":"verified"}})
                        } else {
                            json!({})
                        };
                        fs::write(args[3], serde_json::to_vec(&scoped)?)?;
                        Ok(serde_json::to_vec(selected)?)
                    }
                    "compiler-receipts" => {
                        assert!(capture);
                        assert_eq!(args.len(), 2);
                        Ok(b"{}".to_vec())
                    }
                    "run-compiler-units" | "run-compiler-shard-batch" => {
                        assert!(!capture);
                        assert_eq!(env["LEAN_MODULE_ACTIONS_CACHE"], "1");
                        assert_eq!(args.len(), 5);
                        for (file, name) in args[2..].iter().zip([
                            "compiler-assignment.json",
                            "compiler-receipts.json",
                            "compiler-result/result.json",
                        ]) {
                            assert_eq!(Path::new(file), root.join(name));
                        }
                        self.worker_paths = Some(std::array::from_fn(|i| args[i + 1].into()));
                        let assignments: Value = serde_json::from_slice(&fs::read(args[2])?)?;
                        let receipts: Value = serde_json::from_slice(&fs::read(args[3])?)?;
                        if args[0] == "run-compiler-units" {
                            assert_eq!(
                                env["LEAN_COMPILER_UNIT_LOOKUP"],
                                if self.lookup { "1" } else { "0" }
                            );
                            let expected = if self.selected.is_some() {
                                json!({"a".repeat(64): {"version":"verified"}})
                            } else {
                                json!({})
                            };
                            assert_eq!(receipts, expected);
                            if let Some(error) = self.worker_error {
                                return Err(error.into());
                            }
                            if let Some(status) = self.worker_exit {
                                return Err(CommandFailed(status).into());
                            }
                            fs::write(args[4], serde_json::to_vec(&assignments)?)?;
                        } else {
                            assert!(!env.contains_key("LEAN_COMPILER_UNIT_LOOKUP"));
                            assert_eq!(receipts, json!({}));
                            if let Some(status) = self.worker_exit {
                                return Err(CommandFailed(status).into());
                            }
                            fs::write(args[4], serde_json::to_vec(&json!({"lanes":assignments}))?)?;
                        }
                        Ok(vec![])
                    }
                    _ => panic!("unexpected compiler command"),
                }
            }
            fn generation(
                &mut self,
                digest: &str,
                path: &Path,
            ) -> Result<std::result::Result<(), CacheError>> {
                self.calls.push("generation".into());
                assert_eq!(digest, "b".repeat(64));
                if let Some(error) = self.generation.take() {
                    return Ok(Err(error));
                }
                fs::write(path, b"{}")?;
                Ok(Ok(()))
            }
            fn lookup(&mut self) -> Result<bool> {
                self.calls.push("lookup".into());
                Ok(self.lookup)
            }
            fn handoff(&mut self, paths: &[OsString; 4], lookup: bool) -> Result<bool> {
                self.calls.push("handoff".into());
                assert_eq!(Some(paths), self.worker_paths.as_ref());
                assert_eq!(lookup, self.lookup);
                assert!(!Path::new(&paths[3]).exists());
                self.handoff_result
                    .take()
                    .expect("unexpected handoff")
                    .map_err(Into::into)
            }
        }

        fn fixture() -> Scratch {
            Scratch::named(&env::temp_dir(), &uuid::Uuid::new_v4().to_string()).unwrap()
        }
        fn run(mock: &mut Mock, op: Operation, root: &Path, vars: &[(&str, &str)]) -> Result<()> {
            dispatch_env(
                mock,
                op,
                root,
                &PathBuf::from("/dist/trureturing-compiler-publication"),
                |key| {
                    vars.iter()
                        .find(|(name, _)| *name == key)
                        .map(|(_, v)| v.to_string())
                },
            )
        }
        fn encode(data: &[u8]) -> String {
            let mut writer = GzEncoder::new(Vec::new(), Compression::fast());
            writer.write_all(data).unwrap();
            base64::engine::general_purpose::STANDARD.encode(writer.finish().unwrap())
        }

        #[test]
        fn protected_parent_adapter_reuses_the_four_paths_and_worker_status() {
            let dir = fixture();
            let paths = worker_paths(&dir.0);
            fs::create_dir_all(dir.0.join("compiler-result")).unwrap();
            fs::write(&paths[1], b"[0]").unwrap();
            fs::write(&paths[2], b"{}").unwrap();
            let launcher = Path::new("/dist/trureturing-compiler-publication");
            let mut mock = Mock::default();
            assert!(local_worker(&mut mock, &dir.0, launcher, &"matrix".into(), paths.clone()).is_err());
            assert!(mock.calls.is_empty());
            local_worker(&mut mock, &dir.0, launcher, &"shards".into(), paths.clone()).unwrap();
            assert_eq!(mock.calls, ["run-compiler-shard-batch"]);
            assert_eq!(fs::read(&paths[3]).unwrap(), b"{\"lanes\":[0]}");

            fs::remove_file(&paths[3]).unwrap();
            fs::write(&paths[1], serde_json::to_vec(&json!(["a".repeat(64)])).unwrap()).unwrap();
            mock.calls.clear();
            mock.worker_exit = Some(ExitStatus::from_raw(4 << 8));
            mock.lookup = true;
            assert!(local_worker(&mut mock, &dir.0, launcher, &"units".into(), paths.clone()).is_err());
            assert_eq!(mock.calls, ["lookup", "run-compiler-units"]);
            assert!(!Path::new(&paths[3]).exists());

            mock.calls.clear();
            mock.worker_exit = Some(ExitStatus::from_raw(5 << 8));
            mock.handoff_result = Some(Ok(true));
            local_worker(&mut mock, &dir.0, launcher, &"units".into(), paths).unwrap();
            assert_eq!(mock.calls, ["lookup", "run-compiler-units", "handoff"]);
        }

        #[test]
        fn coordinator_prepares_before_moving_the_producer_and_preserves_the_attempt() {
            let dir = fixture();
            let root = &dir.0;
            let resume = root.join("compiler-resume");
            fs::create_dir(&resume).unwrap();
            let producer = root.join("compiler-producer");
            fs::create_dir(&producer).unwrap();
            let mut mock = Mock {
                reject: true,
                ..Mock::default()
            };
            assert!(run(&mut mock, Operation::Prepare, root, &[]).is_err());
            assert!(producer.is_dir());
            mock.reject = false;
            run(
                &mut mock,
                Operation::Prepare,
                root,
                &[("GITHUB_RUN_ATTEMPT", "2")],
            )
            .unwrap();
            assert_eq!(
                mock.calls.last().unwrap(),
                &format!(
                    "--prepare-only --plan {}/module-plan.json --directory {}",
                    root.display(),
                    resume.display()
                )
            );
            assert!(!producer.exists());
            let attempt = resume.join("compiler-producer/parent-attempt");
            assert_eq!(fs::read(&attempt).unwrap(), b"2\n");
            run(&mut mock, Operation::Prepare, root, &[]).unwrap();
            assert_eq!(fs::read(attempt).unwrap(), b"2\n");
            let base = format!(
                "--plan {0}/module-plan.json --pending {0}/pending.json",
                resume.display()
            );
            run(
                &mut mock,
                Operation::Coordinate,
                root,
                &[
                    ("COMPILER_DISPATCH_MATRICES", "1"),
                    ("COMPILER_MAX_ACTIVE", ""),
                ],
            )
            .unwrap();
            assert_eq!(mock.calls.last().unwrap(), &base);
            run(
                &mut mock,
                Operation::Coordinate,
                root,
                &[
                    ("COMPILER_DISPATCH_MATRICES", "true"),
                    ("COMPILER_UNITS_PER_BATCH", "3"),
                    ("COMPILER_MAX_ACTIVE", "4"),
                    ("COMPILER_SHARDS_PER_BATCH", "2"),
                ],
            )
            .unwrap();
            assert_eq!(
                mock.calls.last().unwrap(),
                &format!("{base} --matrix --max-active 4 --units-per-batch 3 --shards-per-batch 2")
            );
            run(
                &mut mock,
                Operation::Local,
                root,
                &[
                    ("COMPILER_DISPATCH_MATRICES", "true"),
                    ("COMPILER_UNITS_PER_BATCH", "3"),
                    ("COMPILER_SHARDS_PER_BATCH", "2"),
                ],
            )
            .unwrap();
            assert_eq!(
                mock.calls.last().unwrap(),
                &format!("{base} --local --units-per-batch 3 --shards-per-batch 2")
            );
        }

        #[test]
        fn matrix_runs_only_the_selected_batch_with_its_scoped_receipts() {
            let dir = fixture();
            let root = &dir.0;
            let result = root.join("compiler-result/result.json");
            let mut mock = Mock {
                lookup: true,
                selected: Some(json!({"phase":"units","assignment":["c".repeat(64)]})),
                ..Mock::default()
            };
            let matrix = |mock: &mut Mock, bundle: &str| {
                run(
                    mock,
                    Operation::Assigned,
                    root,
                    &[("COMPILER_PHASE", "matrix"), ("COMPILER_BUNDLE", bundle)],
                )
            };
            assert!(matrix(&mut mock, "").is_err());
            matrix(&mut mock, &encode(b"{}")).unwrap();
            assert_eq!(
                mock.calls,
                ["select-compiler-matrix", "lookup", "run-compiler-units"]
            );
            assert_eq!(
                fs::read(&result).unwrap(),
                serde_json::to_vec(&json!(["c".repeat(64)])).unwrap()
            );
            mock.calls.clear();
            mock.selected = Some(json!({"phase":"shards","assignment":[0]}));
            let address = format!("sha256:{}", "b".repeat(64));
            matrix(&mut mock, &address).unwrap();
            assert_eq!(
                mock.calls,
                [
                    "generation",
                    "select-compiler-matrix",
                    "run-compiler-shard-batch"
                ]
            );
            assert_eq!(fs::read(&result).unwrap(), br#"{"lanes":[0]}"#);
            mock.calls.clear();
            mock.generation = Some(CacheError::Corrupt);
            assert_eq!(failure(matrix(&mut mock, &address).unwrap_err()), 5);
            assert_eq!(mock.calls, ["generation"]);
            mock.reject = true;
            assert!(matrix(&mut mock, &encode(b"{}")).is_err());
            assert_eq!(mock.calls, ["generation", "select-compiler-matrix"]);
        }

        #[test]
        fn direct_receipt_sources_preserve_generation_failures_and_do_not_fall_back() {
            let dir = fixture();
            let mut mock = Mock::default();
            let units = serde_json::to_string(&json!(["d".repeat(64)])).unwrap();
            let direct =
                |mock: &mut Mock, phase: &str, assignment: &str, inline: &str, digest: &str| {
                    run(
                        mock,
                        Operation::Assigned,
                        &dir.0,
                        &[
                            ("COMPILER_PHASE", phase),
                            ("COMPILER_ASSIGNMENT", assignment),
                            ("COMPILER_RECEIPTS", inline),
                            ("COMPILER_RECEIPT_DIGEST", digest),
                        ],
                    )
                };
            direct(&mut mock, "units", &units, "", "").unwrap();
            assert_eq!(
                mock.calls,
                ["compiler-receipts", "lookup", "run-compiler-units"]
            );
            mock.calls.clear();
            direct(&mut mock, "shards", "[0,3]", "", "").unwrap();
            assert_eq!(
                fs::read(dir.0.join("compiler-result/result.json")).unwrap(),
                br#"{"lanes":[0,3]}"#
            );
            assert_eq!(
                mock.calls,
                ["compiler-receipts", "run-compiler-shard-batch"]
            );
            mock.calls.clear();
            let inline = encode(b"{}");
            direct(&mut mock, "units", &units, &inline, "").unwrap();
            assert_eq!(mock.calls, ["lookup", "run-compiler-units"]);
            mock.calls.clear();
            let id = "b".repeat(64);
            assert_eq!(
                direct(&mut mock, "units", &units, &inline, &id)
                    .unwrap_err()
                    .to_string(),
                "multiple compiler receipt inputs"
            );
            assert!(direct(&mut mock, "units", &units, "bad gzip", "").is_err());
            assert!(mock.calls.is_empty());
            direct(&mut mock, "shards", "[0]", "", &id).unwrap();
            assert_eq!(mock.calls, ["generation", "run-compiler-shard-batch"]);
            for (error, code) in [(CacheError::Miss, 4), (CacheError::Corrupt, 5)] {
                mock.calls.clear();
                mock.generation = Some(error);
                assert_eq!(
                    failure(direct(&mut mock, "shards", "[0]", "", &id).unwrap_err()),
                    code
                );
                assert_eq!(mock.calls, ["generation"]);
            }
        }

        #[test]
        fn only_unit_exit_five_hands_off_the_same_paths_and_lookup() {
            for (phase, raw, plain, handoff, expected) in [
                ("units", 5 << 8, None, Some(Ok(true)), None),
                (
                    "units",
                    5 << 8,
                    None,
                    Some(Ok(false)),
                    Some("compiler command failed: exit status: 5"),
                ),
                (
                    "units",
                    5 << 8,
                    None,
                    Some(Err("legacy worker failed")),
                    Some("legacy worker failed"),
                ),
                (
                    "units",
                    4 << 8,
                    None,
                    None,
                    Some("compiler command failed: exit status: 4"),
                ),
                ("units", 5, None, None, None),
                (
                    "units",
                    0,
                    Some("compiler command failed: exit status: 5"),
                    None,
                    Some("compiler command failed: exit status: 5"),
                ),
                (
                    "shards",
                    5 << 8,
                    None,
                    None,
                    Some("compiler command failed: exit status: 5"),
                ),
            ] {
                let dir = fixture();
                let mut mock = Mock {
                    lookup: true,
                    worker_exit: (raw != 0).then(|| ExitStatus::from_raw(raw)),
                    worker_error: plain,
                    handoff_result: handoff,
                    ..Mock::default()
                };
                let assignment = if phase == "units" {
                    json!(["d".repeat(64)])
                } else {
                    json!([0])
                };
                let result = run(
                    &mut mock,
                    Operation::Assigned,
                    &dir.0,
                    &[
                        ("COMPILER_PHASE", phase),
                        ("COMPILER_ASSIGNMENT", &assignment.to_string()),
                        ("COMPILER_RECEIPTS", &encode(b"{}")),
                    ],
                );
                if raw == 5 {
                    assert_eq!(
                        result.unwrap_err().to_string(),
                        format!("compiler command failed: {}", ExitStatus::from_raw(raw))
                    );
                } else {
                    assert_eq!(result.err().map(|e| e.to_string()).as_deref(), expected);
                }
                assert_eq!(
                    mock.calls.iter().filter(|name| *name == "handoff").count(),
                    usize::from(handoff.is_some())
                );
                if phase == "units" {
                    assert_eq!(mock.calls[..2], ["lookup", "run-compiler-units"]);
                } else {
                    assert_eq!(mock.calls, ["run-compiler-shard-batch"]);
                }
            }
        }

        #[test]
        fn rejects_invalid_assignments_before_making_a_result_directory() {
            let dir = fixture();
            let mut mock = Mock::default();
            for (phase, assignment) in [
                ("units", "[]"),
                ("units", "[1]"),
                ("units", r#"["aaaa"]"#),
                ("shards", "[3,3]"),
                ("shards", "[0,0.0]"),
                ("shards", "[-1]"),
                ("shards", "[0.5]"),
                ("shards", "[9007199254740992]"),
                ("shards", "{}"),
                ("other", "[0]"),
            ] {
                let result = run(
                    &mut mock,
                    Operation::Assigned,
                    &dir.0,
                    &[
                        ("COMPILER_PHASE", phase),
                        ("COMPILER_ASSIGNMENT", assignment),
                    ],
                );
                assert!(result.is_err(), "{phase} {assignment}");
            }
            assert!(mock.calls.is_empty());
            assert!(!dir.0.join("compiler-result").exists());
            run(
                &mut mock,
                Operation::Assigned,
                &dir.0,
                &[
                    ("COMPILER_PHASE", "shards"),
                    ("COMPILER_ASSIGNMENT", "[-0,1e1,9007199254740991]"),
                ],
            )
            .unwrap();
            assert_eq!(
                fs::read(dir.0.join("compiler-assignment.json")).unwrap(),
                b"[0,10,9007199254740991]"
            );
        }
    }
}
