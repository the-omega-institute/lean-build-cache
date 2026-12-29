//! Actions request and result policy for Lean module publications.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    dev && protected && enabled && matching_publisher
    && (scheduled || manual || (report && completed) || (!report && push))
)))]
fn publisher(
    report: bool,
    dev: bool,
    protected: bool,
    enabled: bool,
    matching_publisher: bool,
    scheduled: bool,
    manual: bool,
    completed: bool,
    push: bool,
) -> bool {
    dev && protected
        && enabled
        && matching_publisher
        && (scheduled || manual || if report { completed } else { push })
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (owner && (parent || (child && manual)))
))]
fn unit_writer(owner: bool, parent: bool, child: bool, manual: bool) -> bool {
    owner && (parent || (child && manual))
}

// The expected repository and branch come from the installed publisher.
// Neither is derived from the running workflow's claims.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == ({
    let reference = "refs/heads/"@ + branch@;
    let prefix = expected@ + "/.github/workflows/"@;
    let parent = if report { "report-release-publish.yml@"@ } else { "cache-release-publish.yml@"@ };
    let manual = event@ == "workflow_dispatch"@;
    repo@ == expected@ && git_ref@ == reference
        && protected@ == "true"@ && enabled@ == "true"@
        && (current@ == prefix + parent + reference
            || (worker && manual && current@ == prefix + "ci-lean-generation-compile.yml@"@ + reference))
        && (event@ == "schedule"@ || manual || (report && event@ == "workflow_run"@)
            || (!report && event@ == "push"@))
})))]
fn check_writer(
    report: bool,
    worker: bool,
    expected: &str,
    branch: &str,
    repo: &str,
    event: &str,
    current: &str,
    git_ref: &str,
    protected: &str,
    enabled: &str,
) -> bool {
    let mut reference = String::new();
    reference.push_str("refs/heads/");
    reference.push_str(branch);
    let mut workflow = String::new();
    workflow.push_str(expected);
    workflow.push_str("/.github/workflows/");
    let mut child = workflow.clone();
    workflow.push_str(if report {
        "report-release-publish.yml@"
    } else {
        "cache-release-publish.yml@"
    });
    workflow.push_str(reference.as_str());
    let matching = if worker {
        child.push_str("ci-lean-generation-compile.yml@");
        child.push_str(reference.as_str());
        unit_writer(
            repo == expected,
            current == workflow.as_str(),
            current == child.as_str(),
            event == "workflow_dispatch",
        )
    } else {
        repo == expected && current == workflow.as_str()
    };
    publisher(
        report,
        git_ref == reference.as_str(),
        protected == "true",
        enabled == "true",
        matching,
        event == "schedule",
        event == "workflow_dispatch",
        event == "workflow_run",
        event == "push",
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(bytes => ensures
    (bytes is Some) == (1 <= mib < 2048),
    bytes is Some ==> bytes->Some_0 == mib * 1048576 && bytes->Some_0 < 2147483648
))]
fn capacity(mib: u64) -> Option<u64> {
    if mib == 0 || mib >= 2048 {
        None
    } else {
        Some(mib * 1048576)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (1 <= n <= 9007199254740991)))]
fn valid_workers(n: u64) -> bool {
    n > 0 && n <= 9007199254740991
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (compiler && plan && (current || (bound && lake_root)) && !overlay)
))]
fn checkout_capable(
    compiler: bool, plan: bool, current: bool, bound: bool, lake_root: bool, overlay: bool,
) -> bool {
    compiler && plan && (current || (bound && lake_root)) && !overlay
}

#[cfg_attr(verus_keep_ghost, verus_spec(seed => ensures seed == (
    requested && pr && (current || omega) && !report && !staged
    && (!versioned || (omega && !kind))
)))]
fn lake_seed(
    requested: bool,
    pr: bool,
    current: bool,
    omega: bool,
    report: bool,
    staged: bool,
    versioned: bool,
    kind: bool,
) -> bool {
    requested && pr && (current || omega) && !report && !staged && (!versioned || (omega && !kind))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures allow == (
    (!staged || (kind && versioned)) && (!seed || (targets && !staged && !kind && !report_version))
)))]
fn restore_inputs(
    staged: bool,
    kind: bool,
    versioned: bool,
    seed: bool,
    targets: bool,
    report_version: bool,
) -> bool {
    (!staged || (kind && versioned)) && (!seed || (targets && !staged && !kind && !report_version))
}

#[cfg_attr(verus_keep_ghost, verus_spec(optional => ensures
    optional == (restore && code == 3 && !versioned)
))]
fn optional_miss(restore: bool, code: u8, versioned: bool) -> bool {
    restore && code == 3 && !versioned
}

pub enum Promotion {
    Published,
    Superseded,
    Unknown,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Published) == (same && published && !superseded),
    (result is Superseded) == (same && !published && superseded),
    (result is Unknown) == (!same || published == superseded)
))]
fn promotion(same: bool, published: bool, superseded: bool) -> Promotion {
    if same && published && !superseded {
        Promotion::Published
    } else if same && !published && superseded {
        Promotion::Superseded
    } else {
        Promotion::Unknown
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::fs;
    use std::io::{self, Read, Write};
    use std::path::PathBuf;
    use std::process::ExitCode;

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    // verus-boundary 400e58325a2b7f4f25a2d9adabe3772bd19c2b6438b1ca25631233c680999c5c Decode an Actions environment variable, preserving invalid Unicode errors and treating absent inputs as empty.
    pub(crate) fn input(key: &str) -> Result<String> {
        match env::var(key) {
            Err(env::VarError::NotPresent) => Ok(String::new()),
            value => Ok(value?),
        }
    }

    // verus-boundary 122bac92906136b0d2d3c98f4698834b34b6f63aa3c4d54d8ee5422dee4d7d40 Forward publisher environment reads for the requested publication type.
    pub(crate) fn check_publisher(report: bool) -> Result<()> {
        writer_environment(report, false)
    }

    // verus-boundary cb4476ded9deb17245e2ca2ea2409ca6744794c8eb5e4eae4b69ed6bb73f8bca Forward the compiler worker's environment to the same reader.
    pub(crate) fn check_compiler_worker() -> Result<()> {
        writer_environment(false, true)
    }

    // verus-boundary cfd2b46b656db4c292c0078d3a6b1d91023140d9517793976c9a75b5b8a65ea5 Read the six Actions inputs, pass the installed policy to check_writer and translate denial into the CLI diagnostic.
    fn writer_environment(report: bool, worker: bool) -> Result<()> {
        use crate::publication_policy::{BRANCH, REPO};
        if !check_writer(
            report,
            worker,
            REPO,
            BRANCH,
            &input("GITHUB_REPOSITORY")?,
            &input("GITHUB_EVENT_NAME")?,
            &input("GITHUB_WORKFLOW_REF")?,
            &input("GITHUB_REF")?,
            &input("GITHUB_REF_PROTECTED")?,
            &input("STRATALINT_CACHE_WRITES")?,
        ) {
            return Err(format!("shared cache writes require the protected {BRANCH} Release publisher").into());
        }
        Ok(())
    }

    // The action accepts integer-valued Number inputs, including e.g. "1e2".
    // verus-boundary 2cd580fda33e5ea4a1126732f9daf2fdc0b8f38e0510af78713b88523e743582 Decode the action's Number text using Rust radix and floating point parsers. Capacity and worker limits are checked by capacity and valid_workers.
    fn number(key: &str, default: u64) -> Result<u64> {
        let raw = input(key)?;
        if raw.is_empty() {
            return Ok(default);
        }
        let text = raw.trim_matches(|c: char| c.is_whitespace() || c == '\u{feff}');
        for (prefix, radix) in [
            ("0x", 16),
            ("0X", 16),
            ("0o", 8),
            ("0O", 8),
            ("0b", 2),
            ("0B", 2),
        ] {
            if let Some(digits) = text.strip_prefix(prefix) {
                return Ok(if digits.starts_with('+') {
                    0
                } else {
                    u64::from_str_radix(digits, radix).unwrap_or(0)
                });
            }
        }
        Ok(match text.parse::<f64>() {
            Ok(n) if n.fract() == 0.0 => n as u64,
            _ => 0,
        })
    }

    fn restore(kind: &str, version: &str) -> Result<Option<Vec<String>>> {
        let file = input("INPUT_TARGETS-FILE")?;
        let mut targets = Vec::new();
        if !file.is_empty() {
            if String::from_utf8_lossy(&fs::read(&file)?)
                .trim_matches(|c: char| c.is_whitespace() || c == '\u{feff}')
                .is_empty()
            {
                return Ok(None);
            }
            targets.extend(["--targets-file".to_string(), file]);
        } else {
            let raw = input("INPUT_TARGETS")?;
            let mut names = raw.split_whitespace().peekable();
            if names.peek().is_some() {
                targets.push("--targets".to_string());
                targets.extend(names.map(String::from));
            }
        }
        let staged = input("INPUT_STAGED")? == "true";
        let job = input("GITHUB_JOB")?;
        let seed = lake_seed(
            input("INPUT_LAKE-SEED")? == "true",
            input("GITHUB_EVENT_NAME")? == "pull_request",
            job == "current",
            job == "omega-batch",
            kind == "report",
            staged,
            !version.is_empty(),
            !kind.is_empty(),
        );
        if !restore_inputs(
            staged,
            !kind.is_empty(),
            !version.is_empty(),
            seed,
            !targets.is_empty(),
            version.ends_with("-report"),
        ) {
            return Err(if staged {
                "--staged requires --kind and --version"
            } else {
                "--lake-seed requires a normal published restore with --targets or --targets-file"
            }
            .into());
        }
        let mut args = vec!["restore".to_string()];
        if !kind.is_empty() {
            args.extend(["--kind".into(), kind.into()]);
        }
        if staged {
            args.push("--staged".into());
        }
        if !version.is_empty() {
            args.extend(["--version".into(), version.into()]);
        }
        if seed {
            args.push("--lake-seed".into());
        }
        args.extend(targets);
        Ok(Some(args))
    }

    pub(crate) fn report_capacity() -> Result<u64> {
        if input("INPUT_KIND")? != "report" {
            return Err("expected a report publication".into());
        }
        check_publisher(true)?;
        capacity(number("SHARD_MIB", 256)?)
            .ok_or_else(|| "shard_mib must be between 1 and 2047".into())
    }

    // verus-boundary 7f47cc2498280160246c6d3892be72b0a63cfb7d7d2d93229571540b09055d49 Project CLI strings, build-time binding and workspace file metadata into checkout_capable.
    pub(crate) fn checkout_supported(kind: &str, op: &str) -> bool {
        checkout_capable(
            kind == "compiler",
            op == "module-plan",
            std::path::Path::new("src/D5Checks/host_lake.py").is_file(),
            option_env!("LEAN_CACHE_REPOSITORY").is_some(),
            std::path::Path::new("lakefile.toml").is_file(),
            std::path::Path::new("src/OmegaChecks/strict_lake.py").is_file(),
        )
    }

    pub(crate) fn admit_compiler_plan() -> Result<()> {
        if !matches!(input("INPUT_KIND")?.as_str(), "" | "compiler") {
            return Err("expected compiler plan".into());
        }
        request("module-plan", "compiler", "")?;
        Ok(())
    }

    pub(crate) fn compiler_limits() -> Result<(u64, usize)> {
        admit_compiler_plan()?;
        let bytes = capacity(number("SHARD_MIB", 256)?).ok_or("invalid shard size")?;
        let workers = usize::try_from(number("LEAN_COMPILER_WORKERS", 500)?)?;
        Ok((bytes, workers))
    }

    fn request(op: &str, kind: &str, version: &str) -> Result<Option<Vec<String>>> {
        if op == "restore-published" {
            return restore(kind, version);
        }
        check_publisher(kind == "report")?;
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let plan = temp.join("module-plan.json").to_string_lossy().into_owned();
        let mut args = Vec::<String>::new();
        match op {
            "module-plan" => {
                let mib = number("SHARD_MIB", 256)?;
                let bytes = capacity(mib).ok_or("shard_mib must be between 1 and 2047")?;
                let publication = if kind.is_empty() { "compiler" } else { kind };
                args.extend([
                    "plan".into(),
                    "--kind".into(),
                    publication.into(),
                    "--capacity".into(),
                    bytes.to_string(),
                    "--output".into(),
                    plan,
                    "--prepare-release".into(),
                ]);
                if publication == "compiler" {
                    let workers = number("LEAN_COMPILER_WORKERS", 500)?;
                    if !valid_workers(workers) {
                        return Err("LEAN_COMPILER_WORKERS must be a positive safe integer".into());
                    }
                    args.extend([
                        "--compiler-dag".into(),
                        "--legacy-checkpoints".into(),
                        "--workers".into(),
                        workers.to_string(),
                    ]);
                }
            }
            "module-stage" => {
                args.extend([
                    "finish".into(),
                    "--stage-only".into(),
                    "--plan".into(),
                    plan,
                    "--output".into(),
                    temp.join("module-index.json")
                        .to_string_lossy()
                        .into_owned(),
                ]);
            }
            "module-promote" => {
                if kind.is_empty() || version.is_empty() {
                    return Err("promotion requires kind and version".into());
                }
                args.extend([
                    "promote".into(),
                    "--kind".into(),
                    kind.into(),
                    "--version".into(),
                    version.into(),
                ]);
            }
            _ => return Err("unsupported module operation".into()),
        }
        Ok(Some(args))
    }

    fn report_promotion(version: &str) -> Result<()> {
        let mut output = Vec::new();
        io::stdin().read_to_end(&mut output)?;
        io::stdout().write_all(&output)?;
        let text = String::from_utf8_lossy(&output);
        let Some(record) = text
            .trim()
            .lines()
            .last()
            .and_then(|s| serde_json::from_str::<Value>(s).ok())
        else {
            eprintln!("No compiler promotion status was reported.");
            return Ok(());
        };
        let message = match promotion(
            !version.is_empty() && record["version"].as_str() == Some(version),
            record["status"] == "published",
            record["status"] == "superseded",
        ) {
            Promotion::Published => "Compiler cache release published and verified (100%).",
            Promotion::Superseded => "A newer compiler cache release superseded this version.",
            Promotion::Unknown => {
                eprintln!("Unrecognized compiler promotion status.");
                return Ok(());
            }
        };
        println!("{message}");
        if let Some(path) = env::var_os("GITHUB_STEP_SUMMARY").filter(|p| !p.is_empty()) {
            if let Err(error) = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .and_then(|mut f| writeln!(f, "{message}"))
            {
                eprintln!("Could not write the compiler cache job summary: {error}");
            }
        }
        Ok(())
    }

    fn execute(args: &[OsString]) -> Result<ExitCode> {
        let kind = input("INPUT_KIND")?;
        if !matches!(kind.as_str(), "" | "compiler" | "report") {
            return Err("invalid publication kind".into());
        }
        let version = input("INPUT_VERSION")?;
        let op = args
            .get(1)
            .and_then(|s| s.to_str())
            .ok_or("expected module operation")?;
        if !matches!(
            op,
            "module-plan" | "module-stage" | "module-promote" | "restore-published"
        ) {
            return Err("unsupported module operation".into());
        }
        match args {
            [command, _] if command == "module-request" => {
                let args = request(op, &kind, &version)?;
                let mut response = json!({"args":args});
                // Omit the field on older layouts so the controller can use
                // the same request protocol after rolling back this pin.
                if checkout_supported(&kind, op) {
                    response["checkout"] = json!(true);
                }
                println!("{response}");
            }
            [command, _, code] if command == "module-result" => {
                let status: u8 = code.to_str().ok_or("invalid exit code")?.parse()?;
                if optional_miss(op == "restore-published", status, !version.is_empty()) {
                    println!(
                        "No published module cache yet. Continuing with the local Lean build."
                    );
                } else if status != 0 {
                    return Ok(ExitCode::FAILURE);
                } else if op == "module-promote" && kind == "compiler" {
                    report_promotion(&version)?;
                }
            }
            _ => {
                return Err(
                    "expected module-request OPERATION or module-result OPERATION STATUS".into(),
                );
            }
        }
        Ok(ExitCode::SUCCESS)
    }

    // verus-boundary e0de06f81104dab6551cb3391d752c3e64b7dadd176bb0a1aa77f877650ce666 Forward OS arguments and map execution errors to stderr and the CLI failure code.
    pub fn run(args: &[OsString]) -> ExitCode {
        execute(args).unwrap_or_else(|error| {
            eprintln!("{error}");
            ExitCode::FAILURE
        })
    }
}
