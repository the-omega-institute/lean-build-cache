//! Compiler operations in run.mjs:739–842,1178,1239–1244 at
//! the-omega-institute/trureturing@22368a348c494f2659568ee1ad264788e1609cbf.
//! Copyright 2026 The Omega Institute. Apache-2.0.
//! The publication binary and its sibling coordinator replace mise and the
//! Python launcher. The pinned selector, workers and their arguments are unchanged.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) enum Operation {
    Prepare,
    Coordinate,
    Assigned,
}

#[cfg_attr(verus_keep_ghost,verus_spec(op => ensures
    (op == Some(Operation::Prepare)) == (name@ == "compiler-coordinate-prepare"@),
    (op == Some(Operation::Coordinate)) == (name@ == "compiler-coordinate"@),
    (op == Some(Operation::Assigned)) == (name@ == "compiler-assigned"@),
    op.is_none() == (name@ != "compiler-coordinate-prepare"@ && name@ != "compiler-coordinate"@ && name@ != "compiler-assigned"@)
))]
pub(crate) fn operation(name: &str) -> Option<Operation> {
    if name == "compiler-coordinate-prepare" {
        Some(Operation::Prepare)
    } else if name == "compiler-coordinate" {
        Some(Operation::Coordinate)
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
        fmt, fs,
        io::Read,
        path::Path,
        process::{Command, ExitCode},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const MAX_BUFFER: usize = 64 * 1024 * 1024;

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
    }

    struct Runner;
    impl Actions for Runner {
        fn execute(&mut self, cmd: &mut Command, capture: bool) -> Result<Vec<u8>> {
            if capture {
                return crate::plan_action::runtime::capture(cmd, MAX_BUFFER)
                    .map_err(|code| format!("compiler command failed: {code}").into());
            }
            let status = cmd.status()?;
            if !status.success() {
                return Err(format!("compiler command failed: {status}").into());
            }
            Ok(Vec::new())
        }
        fn generation(
            &mut self,
            digest: &str,
            path: &Path,
        ) -> Result<std::result::Result<(), CacheError>> {
            assigned_receipts(digest, path)
        }
        fn lookup(&mut self) -> Result<bool> {
            compiler_lookup_in_dev()
        }
    }

    #[derive(Debug)]
    struct Generation(CacheError, String);
    impl fmt::Display for Generation {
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
    fn failure(error: Box<dyn Error>) -> u8 {
        eprintln!("LEAN_ACTIONS_SHARDS {error}");
        error
            .downcast_ref::<Generation>()
            .map_or(1, |e| e.0.exit_code())
    }

    fn generation_index(io: &mut impl Actions, digest: &str, path: &Path) -> Result<()> {
        io.generation(digest, path)?
            .map_err(|e| Generation(e, digest.to_owned()).into())
    }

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

    fn matrix_assignment(
        io: &mut impl Actions,
        launcher: &Path,
        bundle: &str,
        plan: &Path,
        receipts: &Path,
    ) -> Result<Value> {
        let path = plan.with_file_name("compiler-bundle.json");
        if bundle.is_empty() {
            return Err("missing compiler matrix bundle".into());
        }
        if let Some(digest) = bundle.strip_prefix("sha256:") {
            generation_index(io, digest, &path)?;
        } else {
            inline_file(bundle, &path)?;
        }
        let selected = io.execute(
            Command::new(launcher)
                .arg("select-compiler-matrix")
                .arg(plan)
                .arg(path)
                .arg(receipts)
                .env("LEAN_MODULE_ACTIONS_CACHE", "1"),
            true,
        )?;
        Ok(serde_json::from_slice(&selected)?)
    }

    fn run_compiler_dispatch(
        io: &mut impl Actions,
        operation: Operation,
        temp: &Path,
        launcher: &Path,
        env: impl Fn(&str) -> Option<String>,
    ) -> Result<()> {
        let plan = temp.join("module-plan.json");
        let resume = temp.join("compiler-resume");
        let input = |key: &str| env(key).unwrap_or_default();
        if !matches!(operation, Operation::Assigned) {
            let mut controller =
                Command::new(launcher.with_file_name("compiler-release-coordinator"));
            controller.env("LEAN_MODULE_ACTIONS_CACHE", "1");
            if matches!(operation, Operation::Prepare) {
                io.execute(
                    controller
                        .args(["--prepare-only", "--plan"])
                        .arg(plan)
                        .arg("--directory")
                        .arg(&resume),
                    false,
                )?;
                let entries = fs::read_dir(temp)?
                    .map(|entry| entry.map(|e| e.file_name()))
                    .collect::<std::io::Result<Vec<_>>>()?;
                if entries.iter().any(|name| name == "compiler-producer") {
                    let destination = resume.join("compiler-producer");
                    fs::rename(temp.join("compiler-producer"), &destination)?;
                    let attempt = env("GITHUB_RUN_ATTEMPT").unwrap_or_else(|| "undefined".into());
                    fs::write(destination.join("parent-attempt"), format!("{attempt}\n"))?;
                }
            } else {
                controller
                    .arg("--plan")
                    .arg(resume.join("module-plan.json"))
                    .arg("--pending")
                    .arg(resume.join("pending.json"));
                if input("COMPILER_DISPATCH_MATRICES") == "true" {
                    controller.arg("--matrix");
                }
                for (name, flag) in [
                    ("COMPILER_MAX_ACTIVE", "--max-active"),
                    ("COMPILER_UNITS_PER_BATCH", "--units-per-batch"),
                    ("COMPILER_SHARDS_PER_BATCH", "--shards-per-batch"),
                ] {
                    let value = input(name);
                    if !value.is_empty() {
                        controller.arg(flag).arg(value);
                    }
                }
                io.execute(&mut controller, false)?;
            }
            return Ok(());
        }

        let receipts = temp.join("compiler-receipts.json");
        let phase = input("COMPILER_PHASE");
        let matrix = phase == "matrix";
        let (phase, mut assignments) = if matrix {
            let mut selected =
                matrix_assignment(io, launcher, &input("COMPILER_BUNDLE"), &plan, &receipts)?;
            (
                selected["phase"].as_str().unwrap_or_default().to_owned(),
                selected
                    .get_mut("assignment")
                    .ok_or("invalid compiler assignment")?
                    .take(),
            )
        } else {
            (phase, serde_json::from_str(&input("COMPILER_ASSIGNMENT"))?)
        };
        let values = assignments
            .as_array_mut()
            .ok_or("invalid compiler assignment")?;
        // JSON.parse + Number.isSafeInteger accept e.g. 1e1 and -0.
        // Normalize before the original distinctness and safe-integer checks.
        if phase == "shards" {
            for value in values.iter_mut() {
                if let Some(n) = value.as_f64().filter(|n| *n >= 0.0 && n.fract() == 0.0) {
                    *value = Value::from(n as u64);
                }
            }
        }
        let valid = crate::compiler_matrix::runtime::validate_values(&phase, values).is_ok();
        let units = worker_phase(&phase, valid).ok_or("invalid compiler assignment")?;
        let directory = temp.join("compiler-result");
        fs::create_dir_all(&directory)?;
        let result = directory.join("result.json");
        let digest = input("COMPILER_RECEIPT_DIGEST");
        let inline = input("COMPILER_RECEIPTS");
        match receipt_input(!digest.is_empty(), !inline.is_empty(), matrix)
            .ok_or("multiple compiler receipt inputs")?
        {
            Receipts::Digest => generation_index(io, &digest, &receipts)?,
            Receipts::Inline => inline_file(&inline, &receipts)?,
            Receipts::FromPlan => {
                let data = io.execute(
                    Command::new(launcher)
                        .arg("compiler-receipts")
                        .arg(&plan)
                        .env("LEAN_MODULE_ACTIONS_CACHE", "1"),
                    true,
                )?;
                fs::write(&receipts, data)?;
            }
            Receipts::Selected => {}
        }
        let assignment = temp.join("compiler-assignment.json");
        fs::write(&assignment, serde_json::to_vec(values)?)?;
        let mut cmd = Command::new(launcher);
        cmd.env("LEAN_MODULE_ACTIONS_CACHE", "1");
        if units {
            cmd.env(
                "LEAN_COMPILER_UNIT_LOOKUP",
                if io.lookup()? { "1" } else { "0" },
            );
            cmd.arg("run-compiler-units");
        } else {
            cmd.arg("run-compiler-shard-batch");
        }
        io.execute(
            cmd.arg(plan).arg(assignment).arg(receipts).arg(result),
            false,
        )?;
        Ok(())
    }

    pub(crate) fn job(operation: Operation) -> ExitCode {
        let execute = || -> Result<()> {
            let branch = format!("refs/heads/{BRANCH}");
            let refs = publisher(&branch);
            with_job(|job| {
                require_compiler_dispatch(&refs, job, matches!(operation, Operation::Assigned))
            })?
            .map_err(|e| match e {
                Denied::PublisherRequired => {
                    format!("shared cache writes require the protected {BRANCH} Release publisher")
                }
                Denied::CompilerChildRequired => {
                    "compiler assignment requires the protected child workflow".to_owned()
                }
            })?;
            let temp = env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?;
            run_compiler_dispatch(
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

    // test-generation.mjs:1268–1418. The Rust command mock observes the
    // production argv, environment and files without calling external tools.
    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;
        use flate2::{Compression, write::GzEncoder};
        use serde_json::json;
        use std::{collections::BTreeMap, io::Write, path::PathBuf};

        #[derive(Default)]
        struct Mock {
            calls: Vec<String>,
            selected: Option<Value>,
            generation: Option<CacheError>,
            reject: bool,
            lookup: bool,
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
                            fs::write(args[4], serde_json::to_vec(&assignments)?)?;
                        } else {
                            assert!(!env.contains_key("LEAN_COMPILER_UNIT_LOOKUP"));
                            assert_eq!(receipts, json!({}));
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
        }

        fn fixture() -> Scratch {
            Scratch::named(&env::temp_dir(), &uuid::Uuid::new_v4().to_string()).unwrap()
        }
        fn run(mock: &mut Mock, op: Operation, root: &Path, vars: &[(&str, &str)]) -> Result<()> {
            run_compiler_dispatch(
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
