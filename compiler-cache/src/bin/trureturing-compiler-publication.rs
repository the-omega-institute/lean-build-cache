//! JSON interface for exact.py. Each operation reads one request from stdin and
//! returns one JSON value on success. The producer probe accepts a directory
//! and writes the physical DLL path when that bundle can be reused. Exit 2 signals a request for the rolling
//! reader, and exit 1 refuses the publication or reports an observation error.
//! The compiler operation reads the authenticated index and plan from private
//! files, retaining the fields needed by the staged compiler admission.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../git_inventory.rs"]
mod git_inventory;

#[path = "../publication_policy.rs"]
mod publication_policy;

#[path = "../module_publication.rs"]
mod module_publication;

#[path = "../module_promotion.rs"]
mod module_promotion;

#[path = "../module_shard.rs"]
mod module_shard;

#[path = "../assigned_units.rs"]
mod assigned_units;

#[path = "../artifact_facets.rs"]
mod artifact_facets;

#[path = "../operation_budget.rs"]
mod operation_budget;

#[path = "../report_glob.rs"]
mod report_glob;

#[path = "../report_selection.rs"]
mod report_selection;

#[path = "../utility_inputs.rs"]
mod utility_inputs;

#[path = "../lean_imports.rs"]
mod lean_imports;

#[path = "../utility_workspace.rs"]
mod utility_workspace;

#[path = "../compiler_dispatch.rs"]
mod compiler_dispatch;
#[path = "../compiler_jobs.rs"]
mod compiler_jobs;
#[path = "../compiler_matrix.rs"]
mod compiler_matrix;
#[path = "../compiler_pending.rs"]
mod compiler_pending;
#[path = "../compiler_pin.rs"]
mod compiler_pin;
#[path = "../pin_selection.rs"]
mod pin_selection;
#[path = "../pin_transport.rs"]
mod pin_transport;
#[path = "../compiler_ready.rs"]
mod compiler_ready;
#[path = "../compiler_receipts.rs"]
mod compiler_receipts;

#[path = "../compiler_archive.rs"]
mod compiler_archive;
#[path = "../generated_product.rs"]
mod generated_product;
#[path = "../compiler_checkout.rs"]
mod compiler_checkout;
#[path = "../plan_action.rs"]
mod plan_action;
#[path = "../publication_action.rs"]
mod publication_action;
#[path = "../dispatch_action.rs"]
mod dispatch_action;
#[path = "../compiler_imports.rs"]
mod compiler_imports;
#[path = "../compiler_layout.rs"]
mod compiler_layout;
#[path = "../compiler_legacy.rs"]
mod compiler_legacy;
#[path = "../compiler_recovery.rs"]
mod compiler_recovery;
#[path = "../compiler_schedule.rs"]
mod compiler_schedule;
#[path = "../compiler_selection.rs"]
mod compiler_selection;
#[path = "../compiler_workers.rs"]
mod compiler_workers;
#[path = "../compiler_writer.rs"]
mod compiler_writer;
#[path = "../../../tools/shared/scoped_install.rs"]
mod scoped_install;

#[path = "../module_page.rs"]
mod module_page;

#[path = "../custom_v4.rs"]
mod custom_v4;

#[path = "../preparation_adopt.rs"]
mod preparation_adopt;

#[path = "../preparation_pack.rs"]
mod preparation_pack;

#[path = "../pr_preparation.rs"]
mod pr_preparation;

#[path = "../public_preflight.rs"]
mod public_preflight;

#[path = "../write_snapshot.rs"]
mod write_snapshot;

#[path = "../observer_io.rs"]
mod observer_io;

#[path = "../checkpoint.rs"]
mod checkpoint;

#[path = "../release_catalog.rs"]
mod release_catalog;
#[path = "../catalog_rate.rs"]
mod catalog_rate;
#[path = "../catalog_transport.rs"]
mod catalog_transport;
#[path = "../sparse_manifest.rs"]
mod sparse_manifest;

#[path = "../staged_asset.rs"]
mod staged_asset;
#[path = "../staged_compiler.rs"]
mod staged_compiler;

#[path = "../shard_plan.rs"]
mod shard_plan;

#[path = "../report_matrix.rs"]
mod report_matrix;

#[path = "../source_graph.rs"]
mod source_graph;

#[path = "../module_settings.rs"]
mod module_settings;

#[path = "../compiler_alias.rs"]
mod compiler_alias;

#[path = "../compiler_keys.rs"]
mod compiler_keys;
#[path = "../legacy_discovery.rs"]
mod legacy_discovery;
#[path = "../legacy_keys.rs"]
mod legacy_keys;
#[path = "../legacy_receipt.rs"]
mod legacy_receipt;
#[path = "../legacy_frames.rs"]
mod legacy_frames;
#[path = "../legacy_install.rs"]
mod legacy_install;

#[path = "../sparse_base.rs"]
mod sparse_base;

#[path = "../lake_seed.rs"]
mod lake_seed;

#[path = "../cold_support.rs"]
mod cold_support;

// This Cargo integration suite runs the publication binary with release fixtures.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/publication.rs"]
mod publication_fixtures;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/staged_compiler.rs"]
mod staged_compiler_fixtures;

// The installed-package regressions execute these external inputs in Cargo.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/package_replays.rs"]
mod package_replays;

use publication_policy as policy;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::ffi::{OsStr, OsString};
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, BufReader, Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, ExitCode, Stdio};

use publication_policy::PLAN_ASSET;
const INDEX_ASSET: &str = "index.json";
#[cfg(not(verus_keep_ghost))]
const INPUT_PATHS: &[&str] = &[
    "*.lean",
    "lean-toolchain",
    "*lake-manifest.json",
    "*lakefile.toml",
    "Meta/tools-release.json",
    "lean-report-inputs.json",
    "src/D5Checks/*.py",
    "src/OmegaChecks/*.py",
];

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec, string::StringSliceAdditionalSpecFns};

enum PublicationFailure<E> {
    Unsupported(String),
    Refused(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == PublicationFailure::Refused(error),
))]
fn refused<E>(error: E) -> PublicationFailure<E> {
    PublicationFailure::Refused(error)
}

#[cfg(not(verus_keep_ghost))]
type Failure = PublicationFailure<Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
impl<E: Into<Box<dyn Error>>> From<E> for Failure {
    // verus-boundary 5ca3e911956b0fa37c55c597f2a3fd1ea7551d88a5506980d33475f80134211e Box the original native error through Into and pass it to refused without converting it to text.
    fn from(error: E) -> Self {
        refused(error.into())
    }
}

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Failure>;

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match out {
        Err(PublicationFailure::Unsupported(message)) => message@ == reason@,
        _ => false,
    },
))]
fn unsupported<T, E>(reason: &str) -> std::result::Result<T, PublicationFailure<E>> {
    Err(PublicationFailure::Unsupported(reason.to_string()))
}

// The addressed reader retries only an explicit unsupported result, never an I/O error.
#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires
        forall|value: T| emit.requires((value,)),
        forall|message: String| retry.requires((message,)),
        forall|error: E| reject.requires((error,)),
    ensures match result {
        Ok(value) => code == 0 && emit.ensures((value,), ()),
        Err(PublicationFailure::Unsupported(message)) => code == 2 && retry.ensures((message,), ()),
        Err(PublicationFailure::Refused(error)) => code == 1 && reject.ensures((error,), ()),
    },
))]
fn finish_publication<T, E, O: FnOnce(T), U: FnOnce(String), R: FnOnce(E)>(
    result: std::result::Result<T, PublicationFailure<E>>,
    emit: O,
    retry: U,
    reject: R,
) -> u8 {
    match result {
        Ok(value) => {
            emit(value);
            0
        }
        Err(PublicationFailure::Unsupported(message)) => {
            retry(message);
            2
        }
        Err(PublicationFailure::Refused(error)) => {
            reject(error);
            1
        }
    }
}

type Environment = (String, Vec<String>, String);
type Assets<V> = BTreeMap<String, V>;

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Platform {
    system: String,
    machine: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
struct Input {
    source: String,
    compiler_input: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
struct Checkout {
    source: String,
    environment: Environment,
    input: Input,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Manifest {
    packages: Vec<Package>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Package {
    name: String,
    rev: Option<String>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn unique_mathlib(rows: Seq<Package>, i: int) -> bool {
    &&& 0 <= i < rows.len()
    &&& vstd::utf8::encode_utf8(rows[i].name@) == "mathlib".spec_bytes()
    &&& forall|j: int| 0 <= j < rows.len() && j != i ==>
        vstd::utf8::encode_utf8((#[trigger] rows[j]).name@) != "mathlib".spec_bytes()
}

spec fn package_rev(rows: Seq<Package>) -> Option<Seq<char>> {
    if exists |i:int| unique_mathlib(rows, i) {
        let i = choose |i:int| unique_mathlib(rows, i);
        match rows[i].rev { Some(s) => Some(s@), None => None }
    } else { None }
}

spec fn host_partitions(rev: Seq<char>, os: Seq<char>, arch: Seq<char>) -> Seq<Seq<char>> {
    let machine = if arch == "aarch64"@ { "arm64"@ }
        else if arch == "x86_64"@ || arch == "amd64"@ { "x64"@ } else { arch };
    let host = os + "-"@ + machine;
    if host == "darwin-arm64"@ || host == "linux-arm64"@ {
        seq![rev + "/darwin-arm64"@, rev + "/linux-arm64"@]
    } else { seq![rev + "/"@ + host] }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (match out { Some(s) => Some(s@), None => None }) == package_rev(packages@),
))]
fn manifest_revision(packages: &[Package]) -> Option<&str> {
    let mut names = Vec::with_capacity(packages.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= packages.len(), names.len() == i,
            forall|k:int| 0 <= k < i ==> (#[trigger] names@[k])@
                == vstd::utf8::encode_utf8(packages@[k].name@),
        decreases packages.len() - i,
    ))]
    while i < packages.len() {
        names.push(packages[i].name.as_str().as_bytes());
        i += 1;
    }
    match publication_policy::resolved_mathlib(&names) {
        Some(index) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j:int| 0 <= j < packages.len() && j != index implies
                    vstd::utf8::encode_utf8((#[trigger] packages@[j]).name@) != "mathlib".spec_bytes() by {
                    assert(names@[j]@ != "mathlib".spec_bytes());
                }
                assert(unique_mathlib(packages@, index as int));
                let k = choose |k:int| unique_mathlib(packages@, k);
                assert(k == index);
            }
            match &packages[index].rev {
                Some(rev) => Some(rev.as_str()),
                None => None,
            }
        }
        None => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k:int| !unique_mathlib(packages@, k) by {
                    if unique_mathlib(packages@, k) {
                        assert(names@[k]@ == "mathlib".spec_bytes());
                        let other = choose|j:int| 0 <= j < names.len() && j != k
                            && (#[trigger] names@[j])@ == "mathlib".spec_bytes();
                        assert(vstd::utf8::encode_utf8(packages@[other].name@) == "mathlib".spec_bytes());
                    }
                }
            }
            None
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.deep_view() == host_partitions(revision@, system@, machine@),
))]
fn environment_partitions(revision: &str, system: &str, machine: &str) -> Vec<String> {
    let machine = if machine == "aarch64" {
        "arm64"
    } else if machine == "x86_64" || machine == "amd64" {
        "x64"
    } else {
        machine
    };
    let mut host = system.to_string();
    host.push_str("-");
    host.push_str(machine);
    let mut partitions = Vec::new();
    let mut first = revision.to_string();
    if host.as_str() == "darwin-arm64" || host.as_str() == "linux-arm64" {
        first.push_str("/darwin-arm64");
        partitions.push(first);
        let mut second = revision.to_string();
        second.push_str("/linux-arm64");
        partitions.push(second);
    } else {
        first.push_str("/");
        first.push_str(host.as_str());
        partitions.push(first);
    }
    partitions
}

// Every variable and file is sampled once per environment. Checkout and recheck
// use separate observations, including separate toolchain and manifest reads.
#[cfg(verus_keep_ghost)]
verus! {
trait EnvironmentSource {
    type Error;
    type Variable;
    type Lock;
    spec fn observed(&self, name: Seq<char>) -> Self::Variable;
    spec fn encoded(v: Self::Variable) -> Seq<u8>;
    spec fn decoded(v: Self::Variable) -> Option<String>;
    spec fn packages(&self, name: Seq<char>) -> Result<(Vec<Package>, Self::Lock), Self::Error>;
    spec fn key(&self, lock: Self::Lock) -> Result<Option<String>, Self::Error>;
    spec fn trimmed(&self, name: Seq<char>) -> Result<String, Self::Error>;
    spec fn lowercase(value: Seq<char>) -> String;
    spec fn failure(message: Seq<char>) -> Self::Error;
    fn variable(&self, name: &str) -> (v: Self::Variable) ensures v == self.observed(name@);
    fn bytes(v: &Self::Variable) -> (s: &[u8]) ensures s@ == Self::encoded(*v);
    fn text(v: Self::Variable) -> (s: Option<String>) ensures s == Self::decoded(v);
    fn manifest(&self, name: &str) -> (r: Result<(Vec<Package>, Self::Lock), Self::Error>) ensures r == self.packages(name@);
    fn standalone(&self, lock: &Self::Lock) -> (r: Result<Option<String>, Self::Error>)
        ensures r == self.key(*lock);
    fn toolchain(&self, name: &str) -> (r: Result<String, Self::Error>) ensures r == self.trimmed(name@);
    fn lower(s: &str) -> (r: String) ensures r == Self::lowercase(s@);
    fn error(message: &'static str) -> (e: Self::Error) ensures e == Self::failure(message@);
}

spec fn env_revision<I: EnvironmentSource>(io: &I) -> Result<Seq<char>, I::Error> {
    if I::encoded(io.observed("LEAN_PATH"@)).len() != 0
        || I::encoded(io.observed("LEAN_SRC_PATH"@)).len() != 0
        || I::encoded(io.observed("LEAN_SYSROOT"@)).len() != 0
        || I::encoded(io.observed("LEAN_OPTS"@)).len() != 0 {
        Err(I::failure("overridden compiler environment"@))
    } else {
        match io.packages("lake-manifest.json"@) {
            Err(e) => Err(e),
            Ok((rows, lock)) => match io.key(lock) {
                Err(e) => Err(e),
                Ok(Some(key)) => Ok(key@),
                Ok(None) => match package_rev(rows@) {
                    Some(rev) if module_page::revision(vstd::utf8::encode_utf8(rev)) => Ok(rev),
                    _ => Err(I::failure("invalid resolved mathlib revision"@)),
                },
            },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait EnvironmentSource {
    type Error;
    type Variable;
    type Lock;
    fn variable(&self, name: &str) -> Self::Variable;
    fn bytes(v: &Self::Variable) -> &[u8];
    fn text(v: Self::Variable) -> Option<String>;
    fn manifest(&self, name: &str) -> std::result::Result<(Vec<Package>, Self::Lock), Self::Error>;
    fn standalone(&self, lock: &Self::Lock) -> std::result::Result<Option<String>, Self::Error>;
    fn toolchain(&self, name: &str) -> std::result::Result<String, Self::Error>;
    fn lower(s: &str) -> String;
    fn error(message: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match env_revision(io) {
        Err(e) => out == Err::<Environment, I::Error>(e),
        Ok(rev) => match io.trimmed("lean-toolchain"@) {
            Err(e) => out == Err::<Environment, I::Error>(e),
            Ok(tool) => match I::decoded(io.observed("ELAN_TOOLCHAIN"@)) {
                None => out == Err::<Environment, I::Error>(I::failure("invalid ELAN_TOOLCHAIN"@)),
                Some(elan) => out matches Ok((t, parts, e)) && t == tool && e == elan
                    && parts.deep_view() == host_partitions(rev, I::lowercase(platform.system@)@,
                        I::lowercase(platform.machine@)@),
            },
        },
    },
))]
fn read_environment<I: EnvironmentSource>(
    io: &I,
    platform: Platform,
) -> std::result::Result<Environment, I::Error> {
    let path = io.variable("LEAN_PATH");
    let src = io.variable("LEAN_SRC_PATH");
    let root = io.variable("LEAN_SYSROOT");
    let opts = io.variable("LEAN_OPTS");
    if !publication_policy::unoverridden(
        I::bytes(&path),
        I::bytes(&src),
        I::bytes(&root),
        I::bytes(&opts),
    ) {
        return Err(I::error("overridden compiler environment"));
    }
    let (packages, lock) = io.manifest("lake-manifest.json")?;
    let partition = io.standalone(&lock)?;
    let key = match &partition {
        Some(value) => Some(value.as_str()),
        None => None,
    };
    let resolved = manifest_revision(&packages);
    let revision = match module_page::compiler_revision(key, resolved) {
        Ok(rev) => rev,
        Err(message) => return Err(I::error(message)),
    };
    let machine = I::lower(platform.machine.as_str());
    let system = I::lower(platform.system.as_str());
    let partitions = environment_partitions(revision, system.as_str(), machine.as_str());
    let elan = io.variable("ELAN_TOOLCHAIN");
    let toolchain = io.toolchain("lean-toolchain")?;
    match I::text(elan) {
        Some(name) => Ok((toolchain, partitions, name)),
        None => Err(I::error("invalid ELAN_TOOLCHAIN")),
    }
}

#[cfg(not(verus_keep_ghost))]
struct CheckoutFiles<'a>(&'a Path);

#[cfg(not(verus_keep_ghost))]
impl EnvironmentSource for CheckoutFiles<'_> {
    type Error = Failure;
    type Variable = OsString;
    type Lock = serde_json::Value;

    // verus-boundary 080584a603ec03eca5c2da0b4eda399ac73b5aad10a9018084ce867cb731b881 Read one OS variable, treating an unset value as the original empty OsString.
    fn variable(&self, name: &str) -> OsString {
        std::env::var_os(name).unwrap_or_default()
    }

    // verus-boundary a4624be50ce586ce58c6134efa3af4f143b0ea3a1f3834716e5dedc650b7acc1 Borrow the platform encoding of the observed OsString without loss.
    fn bytes(v: &OsString) -> &[u8] {
        v.as_encoded_bytes()
    }

    // verus-boundary bc164acd88031f123cb16f5efe5ba23596ea959c3042fbac29b33d34a34509ea Convert the saved ELAN_TOOLCHAIN value to Unicode with the native OsString conversion.
    fn text(v: OsString) -> Option<String> {
        v.into_string().ok()
    }

    // verus-boundary 5574c3d9739237ca543c77fd200807be663414da138c179033bf67ce24f1507e Decode the original typed rows and the complete JSON lock from one read at the checkout root.
    fn manifest(&self, name: &str) -> Result<(Vec<Package>, Self::Lock)> {
        let bytes = fs::read(self.0.join(name))?;
        let rows = serde_json::from_slice::<Manifest>(&bytes)?.packages;
        Ok((rows, serde_json::from_slice(&bytes)?))
    }

    // verus-boundary ba819cb73388d315a38e620b6d6c31ab8eeee066239b26b5f6edda4915f61134 Forward the checkout root and observed lock to the shared compiler partition reader.
    fn standalone(&self, lock: &Self::Lock) -> Result<Option<String>> {
        Ok(module_page::runtime::standalone_partition(
            self.0, true, lock,
        )?)
    }

    // verus-boundary 5efee7872cea9ff0eaa7d98ca9a467f0d8ed3dc2b89914896b07ac96ff4b53cc Read the named UTF-8 file relative to the checkout and apply standard whitespace trimming.
    fn toolchain(&self, name: &str) -> Result<String> {
        Ok(fs::read_to_string(self.0.join(name))?.trim().to_owned())
    }

    // verus-boundary 0b77fde0ff08d2b383b0631f5e81bda681ac654315af7b4be19a1205f4dfccfe Apply the standard library Unicode lowercase conversion.
    fn lower(s: &str) -> String {
        s.to_lowercase()
    }

    // verus-boundary 2db49768f0048f27b0b955966f6ccf40bcbcdab44e43f6dc146596a57c5da2bd Box the supplied native error message through the existing refusal conversion.
    fn error(message: &'static str) -> Failure {
        message.into()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4695f06381ab2994d52f7aff8be47d670d2afe8cca4f6da0bedbca17881cad17 Bind the given checkout root and platform to read_environment, preserving the complete result.
fn environment(root: &Path, platform: Platform) -> Result<Environment> {
    read_environment(&CheckoutFiles(root), platform)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        launch.requires(("git", "--no-optional-locks", "-C")),
        forall|bytes: Vec<u8>| decode.requires((bytes,)) && failure.requires((bytes,)),
    ensures exists |response: std::result::Result<(bool, Vec<u8>, Vec<u8>), E>|
        #[trigger] launch.ensures(("git", "--no-optional-locks", "-C"), response) &&
        match response {
            Err(e) => out == Err::<String, E>(e),
            Ok((ok, stdout, stderr)) => if ok { decode.ensures((stdout,), out) }
                else { match out { Err(e) => failure.ensures((stderr,), e), Ok(_) => false } },
        },
))]
fn git_response<E, L, D, F>(launch: L, decode: D, failure: F) -> std::result::Result<String, E>
where
    L: FnOnce(
        &'static str,
        &'static str,
        &'static str,
    ) -> std::result::Result<(bool, Vec<u8>, Vec<u8>), E>,
    D: FnOnce(Vec<u8>) -> std::result::Result<String, E>,
    F: FnOnce(Vec<u8>) -> E,
{
    let (ok, stdout, stderr) = launch("git", "--no-optional-locks", "-C")?;
    if !ok {
        return Err(failure(stderr));
    }
    decode(stdout)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a11e192ad995b7fd19a938778c24862329a9a7d88d21c6d6ca21ad9cecd61ca5 Launch the supplied Git program, flags, checkout root, command and ordered path list, returning the native streams and status.
fn git(root: &Path, command: &[&str], paths: &[&str]) -> Result<String> {
    git_result(command, |program, locks, directory| {
        let output = Command::new(program)
            .arg(locks)
            .arg(directory)
            .arg(root)
            .args(command)
            .args(paths)
            .output()?;
        Ok((output.status.success(), output.stdout, output.stderr))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9d4d6a23fb409bdacbdc06fe7e9263cfcc259cada7e49f1aeafd277f7b9fe43e Bind git_response to strict UTF-8 stdout decoding and the original trimmed lossy stderr format. Callers provide a nonempty command.
fn git_result(
    command: &[&str],
    launch: impl FnOnce(&'static str, &'static str, &'static str) -> Result<(bool, Vec<u8>, Vec<u8>)>,
) -> Result<String> {
    git_response(
        launch,
        |bytes| Ok(String::from_utf8(bytes)?.trim().to_owned()),
        |bytes| {
            format!(
                "git {}: {}",
                command[0],
                String::from_utf8_lossy(&bytes).trim()
            )
            .into()
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 620622cf8c909e4fdf4cc408bb6f89c45416c055aa3c425f729cca0c0b1ae8c6 Supply Git status and index reads with the same fixed checkout inputs and declared outer Lean paths.
fn with_input_paths<T>(
    root: &Path,
    observe: impl FnOnce(&[&str]) -> T,
) -> Result<T> {
    let outer = source_graph::runtime::outer_lean_paths(root)?;
    let mut paths = INPUT_PATHS.to_vec();
    paths.extend(outer.iter().map(String::as_str));
    Ok(observe(&paths))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a26387db6d1335fea7aada617181fc2fd9e8765f0e808049f8f457390a4c0903 Forward Git porcelain status and the original workspace lookup errors.
fn input_status(
    root: &Path,
    observe_git: impl FnOnce(&Path, &[&str], &[&str]) -> Result<String>,
) -> Result<String> {
    with_input_paths(root, |paths| {
        observe_git(
            root,
            &["status", "--porcelain=v1", "--untracked-files=all", "--"],
            paths,
        )
    })?
}

struct LeafReply {
    code: Option<i32>,
    success: bool,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {
trait LeafReader: Sized {
    type Child;
    type Pipe;
    type Error;
    type Value;
    spec fn started(self, verb: Seq<char>) -> (Self, Result<(Self::Child, Self::Pipe), Self::Error>);
    spec fn sent(self, pipe: Self::Pipe, bytes: Seq<u8>) -> (Self, Result<(), Self::Error>);
    spec fn waited(self, child: Self::Child) -> (Self, Result<LeafReply, Self::Error>);
    spec fn trimmed(bytes: Seq<u8>) -> String;
    spec fn problem(prefix: Seq<char>, bytes: Seq<u8>) -> Self::Error;
    spec fn parsed(bytes: Seq<u8>) -> Result<Self::Value, Self::Error>;
    fn start(&mut self, verb: &str) -> (r: Result<(Self::Child, Self::Pipe), Self::Error>)
        ensures (*final(self), r) == old(self).started(verb@);
    fn write_close(&mut self, pipe: Self::Pipe, bytes: &[u8]) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).sent(pipe, bytes@);
    fn wait(&mut self, child: Self::Child) -> (r: Result<LeafReply, Self::Error>)
        ensures (*final(self), r) == old(self).waited(child);
    fn diagnostic(bytes: &[u8]) -> (s: String) ensures s == Self::trimmed(bytes@);
    fn error(prefix: &str, bytes: &[u8]) -> (e: Self::Error) ensures e == Self::problem(prefix@, bytes@);
    fn decode(bytes: &[u8]) -> (r: Result<Self::Value, Self::Error>) ensures r == Self::parsed(bytes@);
}

spec fn leaf_result<L: LeafReader>(io: L, request: Seq<u8>, initial: bool)
    -> (L, Result<L::Value, PublicationFailure<L::Error>>)
{
    let (started, handles) = io.started("leaf-input"@);
    match handles {
        Err(e) => (started, Err(PublicationFailure::Refused(e))),
        Ok((child, pipe)) => {
            let (sent, write) = started.sent(pipe, request);
            let (ended, response) = sent.waited(child);
            (ended, match response {
                Err(e) => Err(PublicationFailure::Refused(e)),
                Ok(out) => if initial && out.code == Some(2i32) {
                    Err(PublicationFailure::Unsupported(L::trimmed(out.stderr@)))
                } else if !out.success {
                    Err(PublicationFailure::Refused(L::problem("compiler input: "@, out.stderr@)))
                } else {
                    match write {
                        Err(e) => Err(PublicationFailure::Refused(e)),
                        Ok(()) => match L::parsed(out.stdout@) {
                            Err(e) => Err(PublicationFailure::Refused(e)),
                            Ok(v) => Ok(v),
                        },
                    }
                }
            })
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait LeafReader {
    type Child;
    type Pipe;
    type Error;
    type Value;
    fn start(&mut self, verb: &str) -> std::result::Result<(Self::Child, Self::Pipe), Self::Error>;
    fn write_close(
        &mut self,
        pipe: Self::Pipe,
        bytes: &[u8],
    ) -> std::result::Result<(), Self::Error>;
    fn wait(&mut self, child: Self::Child) -> std::result::Result<LeafReply, Self::Error>;
    fn diagnostic(bytes: &[u8]) -> String;
    fn error(prefix: &str, bytes: &[u8]) -> Self::Error;
    fn decode(bytes: &[u8]) -> std::result::Result<Self::Value, Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (*final(io), result) == leaf_result(*old(io), request@, initial),
))]
fn read_leaf<L: LeafReader>(
    io: &mut L,
    request: &[u8],
    initial: bool,
) -> std::result::Result<L::Value, PublicationFailure<L::Error>> {
    let (child, pipe) = match io.start("leaf-input") {
        Ok(handles) => handles,
        Err(e) => return Err(refused(e)),
    };
    // A failed write still requires a wait. The child's diagnostic takes priority.
    let written = io.write_close(pipe, request);
    let output = match io.wait(child) {
        Ok(output) => output,
        Err(e) => return Err(refused(e)),
    };
    if initial && output.code == Some(2) {
        return Err(PublicationFailure::Unsupported(L::diagnostic(
            &output.stderr,
        )));
    }
    if !output.success {
        return Err(refused(L::error("compiler input: ", &output.stderr)));
    }
    if let Err(e) = written {
        return Err(refused(e));
    }
    match L::decode(&output.stdout) {
        Ok(input) => Ok(input),
        Err(e) => Err(refused(e)),
    }
}

#[cfg(not(verus_keep_ghost))]
struct Admission<'a> {
    program: &'a Path,
    root: &'a Path,
    module: &'a OsStr,
}

#[cfg(not(verus_keep_ghost))]
impl LeafReader for Admission<'_> {
    type Child = std::process::Child;
    type Pipe = std::process::ChildStdin;
    type Error = Box<dyn Error>;
    type Value = Input;

    // verus-boundary ef14b95f80b5b42f397435544eb1866a0b4d368c1e69f68c3fae4bc6cd446ada Start the requested admission verb with the original root and module. Stdio::piped supplies the retained child stdin.
    fn start(&mut self, verb: &str) -> std::result::Result<(Self::Child, Self::Pipe), Self::Error> {
        let mut child = Command::new(self.program)
            .arg(verb)
            .arg(self.root)
            .arg(self.module)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let pipe = child.stdin.take().unwrap();
        Ok((child, pipe))
    }

    // verus-boundary 2176c9ef668d4a676fce2aca003e95cf9d3bcc54aee17b76d9f36805f8b2c02e Write the request to the owned ChildStdin, which closes on return even on a write error.
    fn write_close(
        &mut self,
        mut pipe: Self::Pipe,
        bytes: &[u8],
    ) -> std::result::Result<(), Self::Error> {
        Ok(pipe.write_all(bytes)?)
    }

    // verus-boundary 955e7f977abacbf6f306838ce4f4ebdde24afd80dd22b6773c8eae97887ef326 Wait for the child, returning its native exit code, success flag and both byte streams.
    fn wait(&mut self, child: Self::Child) -> std::result::Result<LeafReply, Self::Error> {
        let out = child.wait_with_output()?;
        Ok(LeafReply {
            code: out.status.code(),
            success: out.status.success(),
            stdout: out.stdout,
            stderr: out.stderr,
        })
    }

    // verus-boundary 3c25cbc9ee1823744d057f4f275c477f2b73fe723a264c0b25fab2cd351d891b Decode native stderr lossily and trim whitespace using the standard library.
    fn diagnostic(bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).trim().to_owned()
    }

    // verus-boundary 6f0e46e4f92cf32e7b992fa5f23d867006b69c4b7e4b5b56b7b789dcd83e0112 Format the supplied prefix with the trimmed lossy stderr for the native diagnostic.
    fn error(prefix: &str, bytes: &[u8]) -> Self::Error {
        format!("{prefix}{}", String::from_utf8_lossy(bytes).trim()).into()
    }

    // verus-boundary 1864b011ac4b1d7576fb4d1a5a8be951b020a87a8d512cd719c6d60a4d56ab05 Deserialize the successful admission stdout with the original serde_json schema.
    fn decode(bytes: &[u8]) -> std::result::Result<Input, Self::Error> {
        Ok(serde_json::from_slice(bytes)?)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1d95541249305be2f99cb2d8188d7e618233686a0af2c2ff73837531ae8354d Serialize the original environment and bind read_leaf to the native paths and process handles.
fn leaf(
    root: &Path,
    module: &OsStr,
    admission: &Path,
    env: &Environment,
    initial: bool,
) -> Result<Input> {
    let request = serde_json::to_vec(env)?;
    read_leaf(
        &mut Admission {
            program: admission,
            root,
            module,
        },
        &request,
        initial,
    )
}

const REQUIRES_SOURCE: &str = "requires the producing checkout and an addressed ordinary module";
const DIRTY_INPUTS: &str = "current compiler inputs differ from the checkout";
const INPUT_CHANGED: &str = "compiler input changed during restore";

type CheckoutResult<T, E> = std::result::Result<T, PublicationFailure<E>>;

#[cfg(verus_keep_ghost)]
verus! {
trait CheckoutReader: Sized {
    type Error;
    spec fn head_read(self) -> (Self, CheckoutResult<String, Self::Error>);
    spec fn status_read(self) -> (Self, CheckoutResult<String, Self::Error>);
    spec fn observed(self, platform: Platform) -> (Self, CheckoutResult<Environment, Self::Error>);
    spec fn encoded(self, env: Environment) -> (Self, CheckoutResult<Vec<u8>, Self::Error>);
    spec fn admitted(self, env: Environment, initial: bool) -> (Self, CheckoutResult<Input, Self::Error>);
    spec fn confirmed(self, source: Seq<char>) -> (Self, CheckoutResult<(), Self::Error>);
    spec fn diagnostic(message: Seq<char>) -> Self::Error;

    fn head(&mut self) -> (r: CheckoutResult<String, Self::Error>)
        ensures (*final(self), r) == old(self).head_read();
    fn status(&mut self) -> (r: CheckoutResult<String, Self::Error>)
        ensures (*final(self), r) == old(self).status_read();
    fn observe(&mut self, platform: Platform) -> (r: CheckoutResult<Environment, Self::Error>)
        ensures (*final(self), r) == old(self).observed(platform);
    fn encode(&mut self, env: &Environment) -> (r: CheckoutResult<Vec<u8>, Self::Error>)
        ensures (*final(self), r) == old(self).encoded(*env);
    fn admit(&mut self, env: &Environment, initial: bool) -> (r: CheckoutResult<Input, Self::Error>)
        ensures (*final(self), r) == old(self).admitted(*env, initial);
    fn confirm(&mut self, source: &str) -> (r: CheckoutResult<(), Self::Error>)
        ensures (*final(self), r) == old(self).confirmed(source@);
    fn message(text: &'static str) -> (e: Self::Error) ensures e == Self::diagnostic(text@);
}

spec fn fallback<T, E>(out: std::result::Result<T, PublicationFailure<E>>, reason: &str) -> bool {
    out matches Err(PublicationFailure::Unsupported(s)) && s@ == reason@
}

spec fn checkout_result<I: CheckoutReader>(
    start: I, end: I, version: &[u8], module: &[u8], source: &str, platform: Platform,
    out: CheckoutResult<Checkout, I::Error>,
) -> bool {
    if !publication_policy::compiler_address(version@, source.spec_bytes())
        || !publication_policy::ordinary_name(module) {
        end == start && fallback(out, REQUIRES_SOURCE)
    } else {
        let (a, head) = start.head_read();
        match head {
            Err(e) => end == a && out == Err(e),
            Ok(h) if vstd::utf8::encode_utf8(h@) != source.spec_bytes() =>
                end == a && fallback(out, REQUIRES_SOURCE),
            Ok(_) => {
                let (b, status) = a.status_read();
                match status {
                    Err(e) => end == b && out == Err(e),
                    Ok(changes) if vstd::utf8::encode_utf8(changes@).len() != 0 =>
                        end == b && fallback(out, DIRTY_INPUTS),
                    Ok(_) => {
                        let (c, env) = b.observed(platform);
                        match env {
                            Err(e) => end == c && out == Err(e),
                            Ok(current) => {
                                let (d, input) = c.admitted(current, true);
                                end == d && match input {
                                    Err(e) => out == Err(e),
                                    Ok(value) => out matches Ok(check) && check.source@ == source@
                                        && check.environment == current && check.input == value,
                                }
                            },
                        }
                    },
                }
            },
        }
    }
}

spec fn rechecked<I: CheckoutReader>(io: I, original: Checkout, platform: Platform)
    -> (I, CheckoutResult<(), I::Error>)
{
    let (a, current) = io.observed(platform);
    match current {
        Err(e) => (a, Err(e)),
        Ok(env) => {
            let (b, prior) = a.encoded(original.environment);
            match prior {
                Err(e) => (b, Err(e)),
                Ok(old_bytes) => {
                    let (c, now) = b.encoded(env);
                    match now {
                        Err(e) => (c, Err(e)),
                        Ok(bytes) if bytes@ != old_bytes@ =>
                            (c, Err(PublicationFailure::Refused(I::diagnostic(CHECKOUT_CHANGED@)))),
                        Ok(_) => {
                            let (d, input) = c.admitted(env, false);
                            match input {
                                Err(e) => (d, Err(e)),
                                Ok(v) => if vstd::utf8::encode_utf8(v.source@) != vstd::utf8::encode_utf8(original.input.source@)
                                    || vstd::utf8::encode_utf8(v.compiler_input@) != vstd::utf8::encode_utf8(original.input.compiler_input@) {
                                    (d, Err(PublicationFailure::Refused(I::diagnostic(INPUT_CHANGED@))))
                                } else {
                                    d.confirmed(original.source@)
                                },
                            }
                        },
                    }
                },
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait CheckoutReader {
    type Error;
    fn head(&mut self) -> CheckoutResult<String, Self::Error>;
    fn status(&mut self) -> CheckoutResult<String, Self::Error>;
    fn observe(&mut self, platform: Platform) -> CheckoutResult<Environment, Self::Error>;
    fn encode(&mut self, env: &Environment) -> CheckoutResult<Vec<u8>, Self::Error>;
    fn admit(&mut self, env: &Environment, initial: bool) -> CheckoutResult<Input, Self::Error>;
    fn confirm(&mut self, source: &str) -> CheckoutResult<(), Self::Error>;
    fn message(text: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    checkout_result(*old(io), *final(io), version, module, source, platform, out),
))]
fn initial_checkout<I: CheckoutReader>(
    io: &mut I,
    version: &[u8],
    module: &[u8],
    source: &str,
    platform: Platform,
) -> CheckoutResult<Checkout, I::Error> {
    if !publication_policy::compiler_tag(version, source.as_bytes())
        || !publication_policy::ordinary_module(module)
    {
        return unsupported(REQUIRES_SOURCE);
    }
    let head = io.head()?;
    if !publication_policy::equal_bytes(source.as_bytes(), head.as_str().as_bytes()) {
        return unsupported(REQUIRES_SOURCE);
    }
    let status = io.status()?;
    if !publication_policy::clean_checkout(
        source.as_bytes(),
        head.as_str().as_bytes(),
        status.as_str().as_bytes(),
    ) {
        return unsupported(DIRTY_INPUTS);
    }
    let environment = io.observe(platform)?;
    let input = io.admit(&environment, true)?;
    Ok(Checkout {
        source: source.to_string(),
        environment,
        input,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out) == rechecked(*old(io), original, platform),
))]
fn recheck_inputs<I: CheckoutReader>(
    io: &mut I,
    original: Checkout,
    platform: Platform,
) -> CheckoutResult<(), I::Error> {
    let env = io.observe(platform)?;
    let before = io.encode(&original.environment)?;
    let after = io.encode(&env)?;
    if !publication_policy::equal_bytes(&before, &after) {
        return Err(refused(I::message(CHECKOUT_CHANGED)));
    }
    let input = io.admit(&env, false)?;
    if !publication_policy::same_leaf_input(
        original.input.source.as_str().as_bytes(),
        input.source.as_str().as_bytes(),
        original.input.compiler_input.as_str().as_bytes(),
        input.compiler_input.as_str().as_bytes(),
    ) {
        return Err(refused(I::message(INPUT_CHANGED)));
    }
    io.confirm(original.source.as_str())
}

#[cfg(not(verus_keep_ghost))]
impl CheckoutReader for Admission<'_> {
    type Error = Box<dyn Error>;

    // verus-boundary 3aa165ec5f4cb3abd90e90cced652d25367fe66774a98a64d0cab756ea73a5f8 Forward the fixed rev-parse arguments to the checkout's Git reader.
    fn head(&mut self) -> Result<String> {
        git(self.root, &["rev-parse", "--verify", "HEAD"], &[])
    }

    // verus-boundary 46fb0a21da59334ad7852d0395ef9de9c36c42ae614694ce0a61ead804a7f191 Read the original input status through the bound checkout root and Git reader.
    fn status(&mut self) -> Result<String> {
        input_status(self.root, git)
    }

    // verus-boundary d0bf16387de85ae70b936e5f51658cce3fafdc2cada91f37e5885eed30a479e1 Delegate to the publication environment reader for the same platform and root.
    fn observe(&mut self, platform: Platform) -> Result<Environment> {
        environment(self.root, platform)
    }

    // verus-boundary 0e7c30822cf2d5832122b2e1c20f1d019f5d089bc3157c11ac851b743dd48a30 Serialize one environment tuple with the original serde_json encoder.
    fn encode(&mut self, env: &Environment) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(env)?)
    }

    // verus-boundary ecd380d2bf8a65612bdf038e37be50e603845e4425d017d9e848583086fed014 Pass the original module, program, environment and initial-read flag to the leaf reader.
    fn admit(&mut self, env: &Environment, initial: bool) -> Result<Input> {
        leaf(self.root, self.module, self.program, env, initial)
    }

    // verus-boundary 46208094c9a19bdafec27b2740d3c7e2500a95b23db20f2372a946737c643834 Run the verified final checkout comparison with the native Git reader.
    fn confirm(&mut self, source: &str) -> Result<()> {
        recheck_checkout(self.root, source, git)
    }

    // verus-boundary 0f71a6b821fabaa8cb520d7f2122857ac64359e1221b2839b26348bfb49eeef5 Box the supplied diagnostic without altering its text.
    fn message(text: &'static str) -> Self::Error {
        text.into()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bb016408661ae103e8bab186edefe1ce3776b249a02e7111848979e20fa2a930 Read the compiler source field and workspace setting before handing the full address to initial_checkout.
fn checkout(
    root: &Path,
    version: &str,
    module: &OsStr,
    admission: &Path,
    platform: Platform,
) -> Result<Checkout> {
    let source = version.get(13..53).unwrap_or_default();
    if policy::compiler_tag(version.as_bytes(), source.as_bytes()) {
        policy::check_compiler_workspace_address(version)?;
    }
    initial_checkout(
        &mut Admission {
            program: admission,
            root,
            module,
        },
        version.as_bytes(),
        module.as_encoded_bytes(),
        source,
        platform,
    )
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Recheck {
    original: Checkout,
    platform: Platform,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f5d461e970d6d943a9ab6f6669694e3112e29088d9124329788e2057545516e0 Bind the original checkout and supplied platform to recheck_inputs with the same program, module and root.
fn recheck(root: &Path, module: &OsStr, admission: &Path, request: Recheck) -> Result<()> {
    recheck_inputs(
        &mut Admission {
            program: admission,
            root,
            module,
        },
        request.original,
        request.platform,
    )
}

const CHECKOUT_CHANGED: &str = "checkout changed during compiler restore";

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        status.requires(()),
        changed.requires((CHECKOUT_CHANGED,)),
    ensures match head {
        Err(e) => out == Err::<(), E>(e),
        Ok(actual) => exists |observation: std::result::Result<String, E>|
            #[trigger] status.ensures((), observation) &&
            match observation {
                Err(e) => out == Err::<(), E>(e),
                Ok(changes) => if vstd::utf8::encode_utf8(source@) == vstd::utf8::encode_utf8(actual@)
                    && vstd::utf8::encode_utf8(changes@).len() == 0 {
                    out == Ok::<(), E>(())
                } else {
                    match out { Err(e) => changed.ensures((CHECKOUT_CHANGED,), e), Ok(()) => false }
                },
            },
    },
))]
fn confirm_checkout<E, S, F>(
    source: &str,
    head: std::result::Result<String, E>,
    status: S,
    changed: F,
) -> std::result::Result<(), E>
where
    S: FnOnce() -> std::result::Result<String, E>,
    F: FnOnce(&'static str) -> E,
{
    let head = head?;
    // Status errors take precedence even if HEAD already differs.
    let changes = status()?;
    if !publication_policy::clean_checkout(
        source.as_bytes(),
        head.as_str().as_bytes(),
        changes.as_str().as_bytes(),
    ) {
        return Err(changed(CHECKOUT_CHANGED));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 02fbf67f503ab51327db69cbe661e20bb0d2177b2dbae07abe11e51b2cce236f Pass the HEAD observation, the status reader for the same root and native error conversion to confirm_checkout.
fn recheck_checkout(
    root: &Path,
    source: &str,
    observe_git: impl Fn(&Path, &[&str], &[&str]) -> Result<String>,
) -> Result<()> {
    confirm_checkout(
        source,
        observe_git(root, &["rev-parse", "--verify", "HEAD"], &[]),
        || input_status(root, observe_git),
        Failure::from,
    )
}

#[cfg_attr(
    not(verus_keep_ghost),
    derive(Deserialize),
    serde(rename_all = "lowercase")
)]
enum Kind {
    Compiler,
    Report,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ReleaseRequest<V> {
    version: String,
    source: String,
    kind: Kind,
    release: GitHubRelease<V>,
    reference: GitHubRef,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct GitHubRelease<V> {
    tag_name: String,
    draft: bool,
    prerelease: bool,
    assets: Vec<V>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct GitHubRef {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "ref"))]
    name: String,
    object: GitHubObject,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct GitHubObject {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "type"))]
    kind: String,
    sha: String,
}

use staged_compiler::ReleaseRow;

const BAD_RELEASE: &str = "release does not identify the published source";
const DUPLICATE_ASSET: &str = "duplicate release asset";
const ROLLING_READER: &str = "promotion requires the rolling publication reader";
const NO_PLAN: &str = "publication does not supply a compiler DAG";
type ReleaseResult<V, T> = std::result::Result<T, PublicationFailure<<V as ReleaseRow>::Fault>>;

#[cfg(verus_keep_ghost)]
verus! {
type Directory<V> = Map<Seq<char>, V>;

trait PublishedAsset: ReleaseRow {
    spec fn directory(files: &Assets<Self>) -> Directory<Self>;
    fn empty() -> (files: Assets<Self>) ensures Self::directory(&files) == Map::empty();
    fn put(files: &mut Assets<Self>, name: String, row: Self) -> (replaced: bool)
        ensures replaced == Self::directory(old(files)).contains_key(name@),
            Self::directory(final(files)) == Self::directory(old(files)).insert(name@, row);
    fn lookup<'a>(files: &'a Assets<Self>, name: &str) -> (v: Option<&'a Self>)
        ensures (v is Some) == Self::directory(files).contains_key(name@),
            v is Some ==> *v.unwrap() == Self::directory(files)[name@];
    fn message(text: String) -> (e: Self::Fault) ensures e == Self::diagnostic(text@);
}

proof fn full_reference(path: Seq<u8>, tag: Seq<u8>)
    ensures ({
        let prefix = "refs/tags/".spec_bytes();
        let cut = prefix.len() as int;
        (path == prefix + tag) == (path.len() == prefix.len() + tag.len()
            && path.subrange(0, cut) == prefix && path.subrange(cut, path.len() as int) == tag)
    })
{
    let prefix = "refs/tags/".spec_bytes();
    let cut = prefix.len() as int;
    let end = path.len() as int;
    if path == prefix + tag {
        assert(path.subrange(0, cut) =~= prefix);
        assert(path.subrange(cut, end) =~= tag);
    } else if path.len() == prefix.len() + tag.len() {
        assert(path =~= path.subrange(0, cut) + path.subrange(cut, end));
    }
}

spec fn identified<V>(request: &ReleaseRequest<V>) -> bool {
    let version = vstd::utf8::encode_utf8(request.version@);
    let source = vstd::utf8::encode_utf8(request.source@);
    let release = request.release;
    let reference = request.reference;
    &&& policy::publication_address(version, source, request.kind is Report)
    &&& vstd::utf8::encode_utf8(release.tag_name@) == version
    &&& !release.draft && !release.prerelease
    &&& vstd::utf8::encode_utf8(reference.name@) == "refs/tags/".spec_bytes() + version
    &&& vstd::utf8::encode_utf8(reference.object.kind@) == "commit".spec_bytes()
    &&& vstd::utf8::encode_utf8(reference.object.sha@) == source
}

// Stop on the first malformed name or repeated key, before consulting the index.
spec fn listed<V: PublishedAsset>(rows: Seq<V>, files: Directory<V>) -> ReleaseResult<V, Directory<V>>
    decreases rows.len()
{
    if rows.len() == 0 { Ok(files) }
    else { match rows[0].at("name"@).as_name() {
        None => Err(PublicationFailure::Refused(V::diagnostic("missing or invalid "@ + "name"@))),
        Some(name) => if files.contains_key(name@) {
            Err(PublicationFailure::Refused(V::diagnostic(DUPLICATE_ASSET@)))
        } else {
            listed(rows.drop_first(), files.insert(name@, rows[0]))
        },
    }}
}

spec fn release_result<V: PublishedAsset>(q: &ReleaseRequest<V>, out: ReleaseResult<V, Assets<V>>) -> bool {
    if !identified(q) {
        out == Err(PublicationFailure::Refused(V::diagnostic(BAD_RELEASE@)))
    } else { match listed(q.release.assets@, Map::empty()) {
        Err(e) => out == Err(e),
        Ok(files) => if !files.contains_key(INDEX_ASSET@) { fallback(out, ROLLING_READER) }
        else {
            let index = files[INDEX_ASSET@];
            let report = q.kind is Report;
            let expected = if report { "verified-report-index" } else { "verified-compiler-index" };
            match index.at("name"@).as_name() {
                None => out == Err(PublicationFailure::Refused(V::diagnostic("missing or invalid "@ + "name"@))),
                Some(name) => if name.spec_bytes() != INDEX_ASSET.spec_bytes()
                    || !(index.at("label"@).as_name() matches Some(label) && label.spec_bytes() == expected.spec_bytes()) {
                    fallback(out, ROLLING_READER)
                } else if !report && !files.contains_key(PLAN_ASSET@) {
                    fallback(out, NO_PLAN)
                } else { out matches Ok(table) && V::directory(&table) == files },
            }
        },
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait PublishedAsset: ReleaseRow {
    fn empty() -> Assets<Self>;
    fn put(files: &mut Assets<Self>, name: String, row: Self) -> bool;
    fn lookup<'a>(files: &'a Assets<Self>, name: &str) -> Option<&'a Self>;
    fn message(text: String) -> Self::Fault;
}

#[cfg(not(verus_keep_ghost))]
impl PublishedAsset for Value {
    // verus-boundary 774b6f4dcfe60c3a11b129ff1c5222022a219cd57e63bbcfb0dd819a609572ff Create an empty native map keyed by the asset name.
    fn empty() -> Assets<Self> {
        BTreeMap::new()
    }
    // verus-boundary d12aea0eb10a8c89eac972e99ceff795f6045bfd1479fa50ab68681353e8657d Observe whether native map insertion replaced a row with the same key.
    fn put(files: &mut Assets<Self>, name: String, row: Self) -> bool {
        files.insert(name, row).is_some()
    }
    // verus-boundary 9c39c48e1337d32df227409a08ada306d2fbe2bc92f8d83d386ca30938a7d8ed Borrow the original JSON row by its exact native map key.
    fn lookup<'a>(files: &'a Assets<Self>, name: &str) -> Option<&'a Self> {
        files.get(name)
    }
    // verus-boundary 56e1b1d5ac0f7db1aa054973ab933925e23aae1c2c4e5643c09e759458bae474 Box the supplied diagnostic using the native String error conversion.
    fn message(text: String) -> Self::Fault {
        text.into()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    listed(rows@, Map::empty()) == match out { Err(e) => Err(e), Ok(files) => Ok(V::directory(&files)) },
))]
fn release_directory<V: PublishedAsset>(rows: Vec<V>) -> ReleaseResult<V, Assets<V>> {
    let mut assets = V::empty();
    let mut it = rows.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant listed(it.remaining(), V::directory(&assets)) == listed(rows@, Map::empty()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(asset) = it.next() else {
            return Ok(assets);
        };
        let name = string(&asset, "name")?.to_string();
        if V::put(&mut assets, name, asset) {
            return Err(refused(V::problem(DUPLICATE_ASSET)));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures release_result(&request, out)))]
fn release<V: PublishedAsset>(request: ReleaseRequest<V>) -> ReleaseResult<V, Assets<V>> {
    let report = matches!(request.kind, Kind::Report);
    let version = request.version.as_str().as_bytes();
    let source = request.source.as_str().as_bytes();
    let release = request.release;
    let reference = request.reference;
    #[cfg(verus_keep_ghost)]
    proof! {
        full_reference(vstd::utf8::encode_utf8(reference.name@), version@);
        reveal_strlit("");
        reveal_strlit("verified-report-index");
        reveal_strlit("verified-compiler-index");
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes("verified-report-index");
        vstd::string::is_ascii_spec_bytes("verified-compiler-index");
    }
    if !policy::publication_tag(version, source, report)
        || !policy::release_matches(
            version,
            source,
            &policy::Release {
                tag: release.tag_name.as_str().as_bytes(),
                draft: release.draft,
                prerelease: release.prerelease,
                reference: reference.name.as_str().as_bytes(),
                object_type: reference.object.kind.as_str().as_bytes(),
                object_sha: reference.object.sha.as_str().as_bytes(),
            },
        )
    {
        return Err(refused(V::problem(BAD_RELEASE)));
    }
    let assets = release_directory(release.assets)?;
    let Some(index) = V::lookup(&assets, INDEX_ASSET) else {
        return unsupported(ROLLING_READER);
    };
    let label = match index.text_field("label") {
        Some(s) => s,
        None => "",
    };
    if !policy::verified_index(string(index, "name")?.as_bytes(), label.as_bytes(), report) {
        return unsupported(ROLLING_READER);
    }
    if !report && V::lookup(&assets, PLAN_ASSET).is_none() {
        return unsupported(NO_PLAN);
    }
    Ok(assets)
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
struct Header {
    schema: String,
    kind: String,
    source: String,
    version: String,
    mathlib: String,
}

impl Header {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out.schema@ == vstd::utf8::encode_utf8(self.schema@),
        out.kind@ == vstd::utf8::encode_utf8(self.kind@),
        out.source@ == vstd::utf8::encode_utf8(self.source@),
        out.version@ == vstd::utf8::encode_utf8(self.version@),
        out.mathlib@ == vstd::utf8::encode_utf8(self.mathlib@),
    ))]
    fn facts(&self) -> policy::Header<'_> {
        policy::Header {
            schema: self.schema.as_str().as_bytes(),
            kind: self.kind.as_str().as_bytes(),
            source: self.source.as_str().as_bytes(),
            version: self.version.as_str().as_bytes(),
            mathlib: self.mathlib.as_str().as_bytes(),
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Index<V> {
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    header: Header,
    targets: BTreeMap<String, V>,
    shards: BTreeMap<String, V>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Plan<V> {
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    header: Header,
    targets: BTreeMap<String, V>,
    compiler_dag: CompilerDag<V>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct CompilerDag<V> {
    environment: V,
    modules: BTreeMap<String, V>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct CompilerRequest<V> {
    module: String,
    version: String,
    checkout: Checkout,
    assets: Assets<V>,
}

// The producer's seven-slot compiler DAG module row.
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ModuleRow<V>(String, String, String, Vec<V>, bool, Vec<V>, bool);

#[cfg(verus_keep_ghost)]
verus! {
trait PlanRow: PublishedAsset {
    spec fn decoded(&self) -> Option<ModuleRow<Self>>;
    fn keyed<'a>(rows: &'a BTreeMap<String, Self>, name: &str) -> (entry: Option<(&'a String, &'a Self)>)
        ensures match entry {
            None => !Self::directory(rows).contains_key(name@),
            Some((key, row)) => Self::directory(rows).contains_key(name@)
                && key@ == name@ && *row == Self::directory(rows)[name@],
        };
    fn decode(&self) -> (row: Option<ModuleRow<Self>>) ensures row == self.decoded();
}

spec fn independent_module<V: PlanRow>(plan: &Plan<V>, module: Seq<char>, source: Seq<u8>) -> Option<V> {
    let targets = V::directory(&plan.targets);
    let modules = V::directory(&plan.compiler_dag.modules);
    if !targets.contains_key(module) || !modules.contains_key(module) { None }
    else {
        let graph = targets[module];
        match modules[module].decoded() {
            None => None,
            Some(row) => if (graph.at("deps"@).list() matches Some(deps) && deps.len() == 0)
                && vstd::utf8::encode_utf8(row.0@) == "trureturing".spec_bytes()
                && vstd::utf8::encode_utf8(row.1@) == source
                && vstd::utf8::encode_utf8(row.2@) == ".".spec_bytes()
                && row.3.len() == 0 && !row.4 && row.5.len() == 0 && !row.6 {
                Some(graph)
            } else { None },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanRow: PublishedAsset {
    fn keyed<'a>(rows: &'a BTreeMap<String, Self>, name: &str) -> Option<(&'a String, &'a Self)>;
    fn decode(&self) -> Option<ModuleRow<Self>>;
}

#[cfg(not(verus_keep_ghost))]
impl PlanRow for Value {
    // verus-boundary c340d8ad843d99927ba978f6622e7d633ab08a96b963e80b10cd00d696ffcbcf Borrow the native ordered map's stored key and value for the exact module name.
    fn keyed<'a>(rows: &'a BTreeMap<String, Self>, name: &str) -> Option<(&'a String, &'a Self)> {
        rows.get_key_value(name)
    }

    // verus-boundary 4bd6744299c868fb81f0e727415b0cbf02e7f0f700dc4dc5b888082d70d66c5e Decode the producer's seven-element JSON tuple with serde, preserving absence on a type or arity error.
    fn decode(&self) -> Option<ModuleRow<Self>> {
        serde_json::from_value(self.clone()).ok()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    independent_module(plan, module@, source.spec_bytes()) ==
        match out { Some(graph) => Some(*graph), None => None },
))]
fn ordinary_module<'a, V: PlanRow>(plan: &'a Plan<V>, module: &str, source: &str) -> Option<&'a V> {
    let (graph_name, graph) = V::keyed(&plan.targets, module)?;
    let (dag_name, row) = V::keyed(&plan.compiler_dag.modules, module)?;
    let ModuleRow(package, path, build, extra, conditional, shared, plugin) = row.decode()?;
    let deps = graph.get_field("deps").array()?.len();
    if policy::ordinary_target(
        module.as_bytes(),
        source.as_bytes(),
        &policy::Module {
            graph_name: graph_name.as_str().as_bytes(),
            dag_name: dag_name.as_str().as_bytes(),
            deps,
            package: package.as_str().as_bytes(),
            source: path.as_str().as_bytes(),
            build: build.as_str().as_bytes(),
            extra_builds: extra.len(),
            conditional_backends: conditional,
            shared_builds: shared.len(),
            plugin_input: plugin,
        },
    ) {
        Some(graph)
    } else {
        None
    }
}

const INVALID_REVISION: &str = "invalid resolved mathlib revision";
const WRONG_IDENTITY: &str = "compiler publication identity mismatch";
const NEEDS_BACKENDS: &str = "module has dependency or backend obligations";
const INPUT_MISMATCH: &str = "compiler inputs do not match the published plan";
const NO_SHARD: &str = "shard missing from index";
const OTHER_OWNER: &str = "shard uses a separate publication owner";
const NO_BYTES: &str = "missing shard byte count";
type JsonResult<V, T> = std::result::Result<T, <V as ReleaseRow>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait CompilerRow: PlanRow {
    spec fn local_bytes(env: &Environment) -> JsonResult<Self, Vec<u8>>;
    spec fn wire_bytes(&self) -> JsonResult<Self, Vec<u8>>;
    spec fn encoded(header: Header) -> JsonResult<Self, Self>;
    spec fn response(header: Self, env: Self, asset: &Self, sha: Seq<char>, bytes: &Self) -> Self;

    fn local(env: &Environment) -> (r: JsonResult<Self, Vec<u8>>) ensures r == Self::local_bytes(env);
    fn wire(&self) -> (r: JsonResult<Self, Vec<u8>>) ensures r == self.wire_bytes();
    fn encode_header(header: Header) -> (r: JsonResult<Self, Self>) ensures r == Self::encoded(header);
    fn reply(header: Self, env: Self, asset: &Self, sha: &str, bytes: &Self) -> (r: Self)
        ensures r == Self::response(header, env, asset, sha@, bytes);
}

spec fn revision_prefix(bytes: Seq<u8>, i: int) -> Option<Seq<u8>>
    decreases bytes.len() - i
{
    if i < 0 || i >= bytes.len() { None }
    else if bytes[i] == b'/' { Some(bytes.take(i)) }
    else { revision_prefix(bytes, i + 1) }
}

spec fn revision_of(parts: Seq<String>) -> Option<Seq<u8>> {
    if parts.len() == 0 { None }
    else { revision_prefix(vstd::utf8::encode_utf8(parts[0]@), 0) }
}

spec fn matches_header(h: &Header, source: Seq<u8>, version: Seq<u8>, rev: Seq<u8>) -> bool {
    &&& vstd::utf8::encode_utf8(h.schema@) == "lean-module-shards-v1".spec_bytes()
    &&& vstd::utf8::encode_utf8(h.kind@) == "compiler".spec_bytes()
    &&& vstd::utf8::encode_utf8(h.source@) == source
    &&& vstd::utf8::encode_utf8(h.version@) == version
    &&& vstd::utf8::encode_utf8(h.mathlib@) == rev
}

spec fn rejection<V: CompilerRow>(reason: &str) -> PublicationFailure<V::Fault> {
    PublicationFailure::Refused(V::diagnostic(reason@))
}

spec fn missing_field<V: CompilerRow>(name: &str) -> PublicationFailure<V::Fault> {
    PublicationFailure::Refused(V::diagnostic("missing or invalid "@ + name@))
}

// Both serializations precede the input comparison, even if a key differs.
spec fn matching_inputs<V: CompilerRow>(checkout: &Checkout, env: &V, target: &V, graph: &V,
    input: &str) -> ReleaseResult<V, V> {
    let current = vstd::utf8::encode_utf8(checkout.input.compiler_input@);
    match graph.at("key"@).as_name() {
        None => Err(missing_field::<V>("key")),
        Some(key) => match V::local_bytes(&checkout.environment) {
            Err(e) => Err(PublicationFailure::Refused(e)),
            Ok(local) => match env.wire_bytes() {
                Err(e) => Err(PublicationFailure::Refused(e)),
                Ok(plan) => if key.spec_bytes() == current && input.spec_bytes() == current && plan@ == local@ {
                    Ok(*target)
                } else { Err(rejection::<V>(INPUT_MISMATCH)) },
            },
        },
    }
}

spec fn checked_target<V: CompilerRow>(q: &CompilerRequest<V>, index: &Index<V>, env: &V, graph: &V)
    -> ReleaseResult<V, V> {
    let targets = V::directory(&index.targets);
    if !targets.contains_key(q.module@) { Err(rejection::<V>(INPUT_MISMATCH)) }
    else {
        let t = targets[q.module@];
        match t.at("key"@).as_name() {
            None => Err(missing_field::<V>("key")),
            Some(key) => if t.item("compiler_input"@).is_none() {
                matching_inputs(&q.checkout, env, &t, graph, key)
            } else { match t.at("compiler_input"@).as_name() {
                None => Err(rejection::<V>(INPUT_MISMATCH)),
                Some(input) => matching_inputs(&q.checkout, env, &t, graph, input),
            }},
        }
    }
}

spec fn shard_reply<V: CompilerRow>(plan: &Plan<V>, asset: &V, shard: &V) -> ReleaseResult<V, V> {
    match V::encoded(plan.header) {
        Err(e) => Err(PublicationFailure::Refused(e)),
        Ok(header) => match shard.at("sha256"@).as_name() {
            None => Err(missing_field::<V>("sha256")),
            Some(sha) => if shard.item("bytes"@).is_none() { Err(rejection::<V>(NO_BYTES)) }
                else { Ok(V::response(header, plan.compiler_dag.environment, asset, sha@, shard.at("bytes"@))) },
        },
    }
}

spec fn owner_result<V: CompilerRow>(q: &CompilerRequest<V>, plan: &Plan<V>, shard: &V,
    out: ReleaseResult<V, V>) -> bool {
    let assets = V::directory(&q.assets);
    match shard.at("asset"@).as_name() {
        None => out == Err(missing_field::<V>("asset")),
        Some(name) => if !assets.contains_key(name@) { fallback(out, OTHER_OWNER) }
        else {
            let asset = assets[name@];
            match shard.at("version"@).as_name() {
                None => out == Err(missing_field::<V>("version")),
                Some(owner) => match asset.at("name"@).as_name() {
                    None => out == Err(missing_field::<V>("name")),
                    Some(actual) => if owner.spec_bytes() != vstd::utf8::encode_utf8(q.version@)
                        || actual.spec_bytes() != name.spec_bytes() { fallback(out, OTHER_OWNER) }
                        else { out == shard_reply(plan, &asset, shard) },
                },
            }
        },
    }
}

spec fn shard_result<V: CompilerRow>(q: &CompilerRequest<V>, index: &Index<V>, plan: &Plan<V>,
    target: &V, out: ReleaseResult<V, V>) -> bool {
    let shards = V::directory(&index.shards);
    match target.at("shard"@).as_name() {
        None => out == Err(missing_field::<V>("shard")),
        Some(name) => if !shards.contains_key(name@) { out == Err(rejection::<V>(NO_SHARD)) }
            else { owner_result(q, plan, &shards[name@], out) },
    }
}

spec fn compiler_result<V: CompilerRow>(q: &CompilerRequest<V>, index: &Index<V>, plan: &Plan<V>,
    out: ReleaseResult<V, V>) -> bool {
    let source = vstd::utf8::encode_utf8(q.checkout.source@);
    let version = vstd::utf8::encode_utf8(q.version@);
    match revision_of(q.checkout.environment.1@) {
        None => out == Err(rejection::<V>(INVALID_REVISION)),
        Some(rev) => if !policy::compiler_address(version, source)
            || !matches_header(&index.header, source, version, rev)
            || !matches_header(&plan.header, source, version, rev) {
            out == Err(rejection::<V>(WRONG_IDENTITY))
        } else {
            match independent_module(plan, q.module@, vstd::utf8::encode_utf8(q.checkout.input.source@)) {
                None => fallback(out, NEEDS_BACKENDS),
                Some(graph) => match checked_target(q, index, &plan.compiler_dag.environment, &graph) {
                    Err(e) => out == Err(e),
                    Ok(target) => shard_result(q, index, plan, &target, out),
                },
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait CompilerRow: PlanRow {
    fn local(env: &Environment) -> JsonResult<Self, Vec<u8>>;
    fn wire(&self) -> JsonResult<Self, Vec<u8>>;
    fn encode_header(header: Header) -> JsonResult<Self, Self>;
    fn reply(header: Self, env: Self, asset: &Self, sha: &str, bytes: &Self) -> Self;
}

#[cfg(not(verus_keep_ghost))]
impl CompilerRow for Value {
    // verus-boundary b482992fa1341a77ac7a14b0c56485e30879bcf1c892c148c89c283e03fb5fda Encode the local environment tuple with serde_json and preserve the native error.
    fn local(env: &Environment) -> JsonResult<Self, Vec<u8>> {
        Ok(serde_json::to_vec(env)?)
    }

    // verus-boundary a67398a8a40a071c497fe8bd93288fdf05968ffef0b435adf18804b03332947b Serialize the plan environment value with the same native JSON encoder.
    fn wire(&self) -> JsonResult<Self, Vec<u8>> {
        Ok(serde_json::to_vec(self)?)
    }

    // verus-boundary d8a2a24c1c982fafb4c5cf29c1adb7bb06b5b5020f8f264b020cf864b9a58780 Convert the typed plan header to its serde_json representation.
    fn encode_header(header: Header) -> JsonResult<Self, Self> {
        Ok(serde_json::to_value(header)?)
    }

    // verus-boundary 77dd5cbc878d98c02bc0532df1b9e8aa1fcf31f2ccc0db6c07954e08164c43c7 Pack the selected fields and the plan environment into the original JSON response for exact.py.
    fn reply(mut header: Self, env: Self, asset: &Self, sha: &str, bytes: &Self) -> Self {
        header["compiler_dag"] = json!({"environment": env});
        json!({"asset":asset, "sha256":sha, "bytes":bytes, "plan":header})
    }
}

// Only the first partition supplies the revision. Keep the original first slash rule.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    revision_of(parts@) == match out { Some(rev) => Some(rev@), None => None },
))]
fn partition_revision(parts: &[String]) -> Option<&[u8]> {
    if parts.is_empty() {
        return None;
    }
    let bytes = parts[0].as_str().as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), revision_prefix(bytes@, i as int) == revision_of(parts@),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] == b'/' {
            return Some(&bytes[..i]);
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    checked_target(request, index, env, graph) == match out { Err(e) => Err(e), Ok(target) => Ok(*target) },
))]
fn compiler_target<'a, V: CompilerRow>(
    request: &CompilerRequest<V>,
    index: &'a Index<V>,
    env: &V,
    graph: &V,
) -> ReleaseResult<V, &'a V> {
    let module = request.module.as_str();
    let Some((indexed_module, target)) = V::keyed(&index.targets, module) else {
        return Err(refused(V::problem(INPUT_MISMATCH)));
    };
    let key = string(target, "key")?;
    let index_input = if target.has_field("compiler_input") {
        let Some(input) = target.text_field("compiler_input") else {
            return Err(refused(V::problem(INPUT_MISMATCH)));
        };
        input
    } else {
        key
    };
    let graph_key = string(graph, "key")?;
    let local = match V::local(&request.checkout.environment) {
        Ok(bytes) => bytes,
        Err(e) => return Err(refused(e)),
    };
    let published = match env.wire() {
        Ok(bytes) => bytes,
        Err(e) => return Err(refused(e)),
    };
    if !policy::compiler_inputs(
        module.as_bytes(),
        indexed_module.as_str().as_bytes(),
        request.checkout.input.compiler_input.as_str().as_bytes(),
        graph_key.as_bytes(),
        index_input.as_bytes(),
        &local,
        &published,
    ) {
        return Err(refused(V::problem(INPUT_MISMATCH)));
    }
    Ok(target)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    shard_result(request, index, &plan, target, out),
))]
fn compiler_shard<V: CompilerRow>(
    request: &CompilerRequest<V>,
    index: &Index<V>,
    plan: Plan<V>,
    target: &V,
) -> ReleaseResult<V, V> {
    let target_shard = string(target, "shard")?;
    let Some((shard_id, shard)) = V::keyed(&index.shards, target_shard) else {
        return Err(refused(V::problem(NO_SHARD)));
    };
    let asset_name = string(shard, "asset")?;
    let Some(asset) = V::lookup(&request.assets, asset_name) else {
        return unsupported(OTHER_OWNER);
    };
    if !policy::physical_owner(
        target_shard.as_bytes(),
        shard_id.as_str().as_bytes(),
        string(shard, "version")?.as_bytes(),
        request.version.as_str().as_bytes(),
        asset_name.as_bytes(),
        string(asset, "name")?.as_bytes(),
    ) {
        return unsupported(OTHER_OWNER);
    }
    let header = match V::encode_header(plan.header) {
        Ok(value) => value,
        Err(e) => return Err(refused(e)),
    };
    let sha = string(shard, "sha256")?;
    if !shard.has_field("bytes") {
        return Err(refused(V::problem(NO_BYTES)));
    }
    Ok(V::reply(
        header,
        plan.compiler_dag.environment,
        asset,
        sha,
        shard.get_field("bytes"),
    ))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    compiler_result(&request, &index, &plan, out),
))]
fn compiler<V: CompilerRow>(
    request: CompilerRequest<V>,
    index: Index<V>,
    plan: Plan<V>,
) -> ReleaseResult<V, V> {
    let checkout = &request.checkout;
    let version = request.version.as_str().as_bytes();
    let source = checkout.source.as_str().as_bytes();
    let Some(mathlib) = partition_revision(&checkout.environment.1) else {
        return Err(refused(V::problem(INVALID_REVISION)));
    };
    if !policy::compiler_tag(version, source)
        || !policy::compiler_headers(
            &index.header.facts(),
            &plan.header.facts(),
            source,
            version,
            mathlib,
        )
    {
        return Err(refused(V::problem(WRONG_IDENTITY)));
    }
    let Some(graph) = ordinary_module(
        &plan,
        request.module.as_str(),
        checkout.input.source.as_str(),
    ) else {
        return unsupported(NEEDS_BACKENDS);
    };
    let target = compiler_target(&request, &index, &plan.compiler_dag.environment, graph)?;
    compiler_shard(&request, &index, plan, target)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match row.at(field@).as_name() {
        Some(s) => out == Ok(s),
        None => out == Err(PublicationFailure::Refused(V::diagnostic("missing or invalid "@ + field@))),
    },
))]
fn string<'a, V: PublishedAsset>(row: &'a V, field: &str) -> ReleaseResult<V, &'a str> {
    match row.text_field(field) {
        Some(s) => Ok(s),
        None => {
            let mut error = String::new();
            error.push_str("missing or invalid ");
            error.push_str(field);
            Err(refused(V::message(error)))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires match opened {
        Ok(reader) => decode.requires((reader,)),
        Err(_) => true,
    },
    ensures match opened {
        Err(e) => out == Err(PublicationFailure::Refused(e)),
        Ok(reader) => exists |decoded: std::result::Result<T, E>|
            #[trigger] decode.ensures((reader,), decoded) &&
            match decoded {
                Ok(value) => out == Ok(value),
                Err(e) => out == Err(PublicationFailure::Refused(e)),
            },
    },
))]
fn decode_stream<R, T, E, D>(
    opened: std::result::Result<R, E>,
    decode: D,
) -> std::result::Result<T, PublicationFailure<E>>
where
    D: FnOnce(R) -> std::result::Result<T, E>,
{
    let reader = match opened {
        Ok(reader) => reader,
        Err(e) => return Err(refused(e)),
    };
    match decode(reader) {
        Ok(value) => Ok(value),
        Err(e) => Err(refused(e)),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 440eb5dfec3e2b31b5e08c654c283e24801b2be71f4d8f57af5df507f26ce5b9 Bind decode_stream to serde_json::from_reader and box the original I/O and serde errors without string conversion.
fn json_input<T: DeserializeOwned>(opened: io::Result<impl Read>) -> Result<T> {
    decode_stream(opened.map_err(Box::<dyn Error>::from), |reader| {
        serde_json::from_reader(reader).map_err(Into::into)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary aeeb24f88f974b2a84655653a2ea591e7266d209fb74df779e97c14d77a90fbd Open the given path as a buffered native file and pass the open result to the shared JSON reader.
fn read<T: DeserializeOwned>(path: &Path) -> Result<T> {
    json_input(File::open(path).map(BufReader::new))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ae60c43743badfbb63fb2db8b0c37add22771b22b68f70ac981c31c148805cec Supply the native locked standard input to the same JSON reader.
fn request<T: DeserializeOwned>() -> Result<T> {
    json_input(Ok(io::stdin().lock()))
}

const PUBLICATION_USAGE: &str =
    "usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler";
const BAD_VERSION: &str = "invalid compiler version";

#[cfg(verus_keep_ghost)]
verus! {
trait PublicationCli<V: CompilerRow>: Sized {
    type Arg;
    spec fn unicode(arg: &Self::Arg) -> Option<&str>;
    fn text(arg: &Self::Arg) -> (s: Option<&str>) ensures s == Self::unicode(arg);

    spec fn platform_input(self) -> (Self, ReleaseResult<V, Platform>);
    spec fn recheck_input(self) -> (Self, ReleaseResult<V, Recheck>);
    spec fn release_input(self) -> (Self, ReleaseResult<V, ReleaseRequest<V>>);
    spec fn compiler_input(self) -> (Self, ReleaseResult<V, CompilerRequest<V>>);
    spec fn index_at(self, path: Self::Arg) -> (Self, ReleaseResult<V, Index<V>>);
    spec fn plan_at(self, path: Self::Arg) -> (Self, ReleaseResult<V, Plan<V>>);

    fn platform(&mut self) -> (r: ReleaseResult<V, Platform>)
        ensures (*final(self), r) == old(self).platform_input();
    fn recheck_request(&mut self) -> (r: ReleaseResult<V, Recheck>)
        ensures (*final(self), r) == old(self).recheck_input();
    fn release_request(&mut self) -> (r: ReleaseResult<V, ReleaseRequest<V>>)
        ensures (*final(self), r) == old(self).release_input();
    fn compiler_request(&mut self) -> (r: ReleaseResult<V, CompilerRequest<V>>)
        ensures (*final(self), r) == old(self).compiler_input();
    fn index(&mut self, path: &Self::Arg) -> (r: ReleaseResult<V, Index<V>>)
        ensures (*final(self), r) == old(self).index_at(*path);
    fn plan(&mut self, path: &Self::Arg) -> (r: ReleaseResult<V, Plan<V>>)
        ensures (*final(self), r) == old(self).plan_at(*path);

    spec fn checked(self, root: Self::Arg, version: Seq<char>, module: Self::Arg,
        admission: Self::Arg, p: Platform) -> (Self, ReleaseResult<V, Checkout>);
    spec fn observed(self, root: Self::Arg, p: Platform) -> (Self, ReleaseResult<V, Environment>);
    spec fn rechecked(self, root: Self::Arg, module: Self::Arg, admission: Self::Arg, q: Recheck)
        -> (Self, ReleaseResult<V, ()>);
    fn checkout(&mut self, root: &Self::Arg, version: &str, module: &Self::Arg, admission: &Self::Arg,
        p: Platform) -> (r: ReleaseResult<V, Checkout>)
        ensures (*final(self), r) == old(self).checked(*root, version@, *module, *admission, p);
    fn environment(&mut self, root: &Self::Arg, p: Platform) -> (r: ReleaseResult<V, Environment>)
        ensures (*final(self), r) == old(self).observed(*root, p);
    fn recheck(&mut self, root: &Self::Arg, module: &Self::Arg, admission: &Self::Arg,
        q: Recheck) -> (r: ReleaseResult<V, ()>)
        ensures (*final(self), r) == old(self).rechecked(*root, *module, *admission, q);

    spec fn checkout_json(v: Checkout) -> ReleaseResult<V, V>;
    spec fn environment_json(v: Environment) -> ReleaseResult<V, V>;
    spec fn assets_json(v: Assets<V>) -> ReleaseResult<V, V>;
    spec fn json_null() -> V;
    fn encode_checkout(v: Checkout) -> (r: ReleaseResult<V, V>) ensures r == Self::checkout_json(v);
    fn encode_environment(v: Environment) -> (r: ReleaseResult<V, V>) ensures r == Self::environment_json(v);
    fn encode_assets(v: Assets<V>) -> (r: ReleaseResult<V, V>) ensures r == Self::assets_json(v);
    fn null() -> (v: V) ensures v == Self::json_null();
}

spec fn publication_result<V: CompilerRow, C: PublicationCli<V>>(
    start: C, end: C, args: Seq<C::Arg>, out: ReleaseResult<V, V>,
) -> bool {
    let usage = end == start && out == Err(rejection::<V>(PUBLICATION_USAGE));
    if args.len() == 0 { usage } else {
        let verb = match C::unicode(&args[0]) { Some(s) => s.spec_bytes(), None => "".spec_bytes() };
        if args.len() == 5 && verb == "checkout".spec_bytes() {
            match C::unicode(&args[2]) {
                None => end == start && out == Err(rejection::<V>(BAD_VERSION)),
                Some(version) => match start.platform_input() {
                    (a, Err(e)) => end == a && out == Err(e),
                    (a, Ok(p)) => match a.checked(args[1], version@, args[3], args[4], p) {
                        (b, Err(e)) => end == b && out == Err(e),
                        (b, Ok(v)) => end == b && out == C::checkout_json(v),
                    },
                },
            }
        } else if args.len() == 2 && verb == "environment".spec_bytes() {
            match start.platform_input() {
                (a, Err(e)) => end == a && out == Err(e),
                (a, Ok(p)) => match a.observed(args[1], p) {
                    (b, Err(e)) => end == b && out == Err(e),
                    (b, Ok(v)) => end == b && out == C::environment_json(v),
                },
            }
        } else if args.len() == 4 && verb == "recheck".spec_bytes() {
            match start.recheck_input() {
                (a, Err(e)) => end == a && out == Err(e),
                (a, Ok(q)) => match a.rechecked(args[1], args[2], args[3], q) {
                    (b, Err(e)) => end == b && out == Err(e),
                    (b, Ok(())) => end == b && out == Ok(C::json_null()),
                },
            }
        } else if args.len() == 1 && verb == "release".spec_bytes() {
            match start.release_input() {
                (a, Err(e)) => end == a && out == Err(e),
                (a, Ok(q)) => end == a && exists |r: ReleaseResult<V, Assets<V>>|
                    #[trigger] release_result(&q, r) && out == match r {
                        Err(e) => Err(e), Ok(files) => C::assets_json(files),
                    },
            }
        } else if args.len() == 3 && verb == "compiler".spec_bytes() {
            match start.compiler_input() {
                (a, Err(e)) => end == a && out == Err(e),
                (a, Ok(q)) => match a.index_at(args[1]) {
                    (b, Err(e)) => end == b && out == Err(e),
                    (b, Ok(index)) => match b.plan_at(args[2]) {
                        (c, Err(e)) => end == c && out == Err(e),
                        (c, Ok(plan)) => end == c && compiler_result(&q, &index, &plan, out),
                    },
                },
            }
        } else { usage }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    publication_result::<V, C>(*old(cli), *final(cli), args@, out),
))]
fn run<V: CompilerRow, C: PublicationCli<V>>(cli: &mut C, args: &[C::Arg]) -> ReleaseResult<V, V> {
    let verb = if args.is_empty() {
        ""
    } else {
        C::text(&args[0]).unwrap_or("")
    };
    if args.len() == 5 && policy::equal_bytes(verb.as_bytes(), "checkout".as_bytes()) {
        let Some(version) = C::text(&args[2]) else {
            return Err(refused(V::problem(BAD_VERSION)));
        };
        let platform = cli.platform()?;
        let checkout = cli.checkout(&args[1], version, &args[3], &args[4], platform)?;
        C::encode_checkout(checkout)
    } else if args.len() == 2 && policy::equal_bytes(verb.as_bytes(), "environment".as_bytes()) {
        let platform = cli.platform()?;
        C::encode_environment(cli.environment(&args[1], platform)?)
    } else if args.len() == 4 && policy::equal_bytes(verb.as_bytes(), "recheck".as_bytes()) {
        let request = cli.recheck_request()?;
        cli.recheck(&args[1], &args[2], &args[3], request)?;
        Ok(C::null())
    } else if args.len() == 1 && policy::equal_bytes(verb.as_bytes(), "release".as_bytes()) {
        C::encode_assets(release(cli.release_request()?)?)
    } else if args.len() == 3 && policy::equal_bytes(verb.as_bytes(), "compiler".as_bytes()) {
        let request = cli.compiler_request()?;
        let index = cli.index(&args[1])?;
        let plan = cli.plan(&args[2])?;
        compiler(request, index, plan)
    } else {
        Err(refused(V::problem(PUBLICATION_USAGE)))
    }
}

#[cfg(not(verus_keep_ghost))]
trait PublicationCli<V: CompilerRow> {
    type Arg;
    fn text(arg: &Self::Arg) -> Option<&str>;
    fn platform(&mut self) -> ReleaseResult<V, Platform>;
    fn recheck_request(&mut self) -> ReleaseResult<V, Recheck>;
    fn release_request(&mut self) -> ReleaseResult<V, ReleaseRequest<V>>;
    fn compiler_request(&mut self) -> ReleaseResult<V, CompilerRequest<V>>;
    fn index(&mut self, path: &Self::Arg) -> ReleaseResult<V, Index<V>>;
    fn plan(&mut self, path: &Self::Arg) -> ReleaseResult<V, Plan<V>>;
    fn checkout(
        &mut self,
        root: &Self::Arg,
        version: &str,
        module: &Self::Arg,
        admission: &Self::Arg,
        platform: Platform,
    ) -> ReleaseResult<V, Checkout>;
    fn environment(&mut self, root: &Self::Arg, platform: Platform) -> ReleaseResult<V, Environment>;
    fn recheck(
        &mut self,
        root: &Self::Arg,
        module: &Self::Arg,
        admission: &Self::Arg,
        request: Recheck,
    ) -> ReleaseResult<V, ()>;
    fn encode_checkout(v: Checkout) -> ReleaseResult<V, V>;
    fn encode_environment(v: Environment) -> ReleaseResult<V, V>;
    fn encode_assets(v: Assets<V>) -> ReleaseResult<V, V>;
    fn null() -> V;
}

#[cfg(not(verus_keep_ghost))]
struct PublicationFiles;

#[cfg(not(verus_keep_ghost))]
impl PublicationCli<Value> for PublicationFiles {
    type Arg = OsString;

    // verus-boundary f3a63c8545d7cb409acb337e2ac7941953d53c80bf00c399175b89260b2cc837 Borrow the OS argument as UTF-8 through OsStr::to_str without lossy replacement.
    fn text(arg: &OsString) -> Option<&str> {
        arg.to_str()
    }

    // verus-boundary d832a24472b1fd7377bdd17692ae2dd827edf2663b6ad29791f5941196c603f2 Read the platform from standard input through the existing request decoder.
    fn platform(&mut self) -> Result<Platform> {
        request()
    }

    // verus-boundary 6d8f568c4c56203a25f3764ce1a6e64b69185ad132fc70013e9a3faecad25bb5 Read the original checkout and platform from standard input as a typed Recheck.
    fn recheck_request(&mut self) -> Result<Recheck> {
        request()
    }

    // verus-boundary f1f9a3d895162a69931c7916719cb1472078d91a29a2457bc217922ca9e52121 Bind the standard input decoder to the typed release request.
    fn release_request(&mut self) -> Result<ReleaseRequest<Value>> {
        request()
    }

    // verus-boundary 41f1b3c55e46174280041419c1d249c5626fd76c3450f315f569d146faf75ca4 Bind the standard input decoder to the typed compiler request.
    fn compiler_request(&mut self) -> Result<CompilerRequest<Value>> {
        request()
    }

    // verus-boundary be78f0b2c63713055df5a43ab0092b56a8df983aefdab19f67e95fdb364f0ae7 Read the supplied OS path with the original index schema and buffered JSON reader.
    fn index(&mut self, path: &OsString) -> Result<Index<Value>> {
        read(Path::new(path))
    }

    // verus-boundary f325297b8a42fe609e7a08f1e8eb6854ddddfcb5864e9ef4d579f62e817af0a0 Read the supplied OS path with the original compiler plan schema and buffered JSON reader.
    fn plan(&mut self, path: &OsString) -> Result<Plan<Value>> {
        read(Path::new(path))
    }

    // verus-boundary 193778e6c665c7a6a5600dab1f84442cbb7d75129f9b4e57e5096ba4ef31e592 Pass the original checkout root, version, OS module, admission path and platform to the checkout reader.
    fn checkout(
        &mut self,
        root: &OsString,
        version: &str,
        module: &OsString,
        admission: &OsString,
        platform: Platform,
    ) -> Result<Checkout> {
        checkout(Path::new(root), version, module, Path::new(admission), platform)
    }

    // verus-boundary fe8adde5c8d9da38911ba016bb7bc9848016e0f7e94ff24b4752b7d8839e1fff Pass the original root and platform to the checkout environment reader.
    fn environment(&mut self, root: &OsString, platform: Platform) -> Result<Environment> {
        environment(Path::new(root), platform)
    }

    // verus-boundary a763d78c42f5dbebf96b841216c457ae6ea283179a7b17ea6e2da36ddaf708b5 Forward the original root, OS module, admission path and typed request to the checkout recheck.
    fn recheck(
        &mut self,
        root: &OsString,
        module: &OsString,
        admission: &OsString,
        request: Recheck,
    ) -> Result<()> {
        recheck(Path::new(root), module, Path::new(admission), request)
    }

    // verus-boundary 58e400f619627bf5740afffb9c0c3d1d26b9690967ade256dae6c01273f93946 Serialize the successful checkout with serde_json, preserving native errors.
    fn encode_checkout(v: Checkout) -> Result<Value> {
        Ok(serde_json::to_value(v)?)
    }

    // verus-boundary 47e7c59e22b2f0e8624c4df5271029b66de0a1716f11503d91198fedfee04faf Serialize the ordered environment tuple with serde_json, preserving native errors.
    fn encode_environment(v: Environment) -> Result<Value> {
        Ok(serde_json::to_value(v)?)
    }

    // verus-boundary 803c1e11d3c977f8ffa1d606d1aa7433926a11389a6f5f912ed75e993b6001d9 Serialize the original ordered release asset map with serde_json, preserving native errors.
    fn encode_assets(v: Assets<Value>) -> Result<Value> {
        Ok(serde_json::to_value(v)?)
    }

    // verus-boundary 81c656c21262dea79431d3121165df1f9f5a34d9822071fb5eebdbe0b339fbd2 Return serde_json's native null value.
    fn null() -> Value {
        Value::Null
    }
}

const PRODUCER_USAGE: &str = "judge-lean-producer: BUNDLE_DIRECTORY is required";
const PRODUCER_ABSENT: &str = "JUDGE_LEAN_PRODUCER fallback reason=bundle-absent";
const PRODUCER_INCOMPLETE: &str = "JUDGE_LEAN_PRODUCER fallback reason=bundle-incomplete";
const PRODUCER_UNUSABLE: &str = "JUDGE_LEAN_PRODUCER fallback reason=bundle-not-runnable";
const PRODUCER_REUSED: &str = "JUDGE_LEAN_PRODUCER reused";

#[cfg(verus_keep_ghost)]
verus! {
trait ProducerProbe: Sized {
    type Arg;
    type Path;
    type Error;
    type Reader;
    type Writer;
    type Child;
    type Sink;

    spec fn blank(arg: Self::Arg) -> bool;
    spec fn directory(self, arg: Self::Arg) -> (Self, bool);
    spec fn resolved(self, arg: Self::Arg) -> (Self, Result<Self::Path, Self::Error>);
    spec fn joined(path: Self::Path, name: Seq<char>) -> Self::Path;
    spec fn file(self, path: Self::Path) -> (Self, bool);
    spec fn encoded(path: Self::Path) -> Seq<u8>;
    fn empty(arg: &Self::Arg) -> (b: bool) ensures b == Self::blank(*arg);
    fn is_dir(&mut self, arg: &Self::Arg) -> (b: bool)
        ensures (*final(self), b) == old(self).directory(*arg);
    fn canonicalize(&mut self, arg: &Self::Arg) -> (r: Result<Self::Path, Self::Error>)
        ensures (*final(self), r) == old(self).resolved(*arg);
    fn join(path: &Self::Path, name: &str) -> (v: Self::Path) ensures v == Self::joined(*path, name@);
    fn is_file(&mut self, path: &Self::Path) -> (b: bool)
        ensures (*final(self), b) == old(self).file(*path);
    fn bytes(path: &Self::Path) -> (s: &[u8]) ensures s@ == Self::encoded(*path);

    spec fn opened(self) -> (Self, Result<(Self::Reader, Self::Writer), Self::Error>);
    spec fn cloned(self, writer: Self::Writer) -> (Self, Result<Self::Writer, Self::Error>);
    spec fn launched(self, program: Seq<char>, dll: Self::Path, stdout: Self::Writer, stderr: Self::Writer)
        -> (Self, Result<Self::Child, Self::Error>);
    spec fn drained(self, reader: Self::Reader) -> (Self, Result<Vec<u8>, Self::Error>);
    spec fn waited(self, child: Self::Child) -> (Self, Result<Option<i32>, Self::Error>);
    fn pipe(&mut self) -> (r: Result<(Self::Reader, Self::Writer), Self::Error>)
        ensures (*final(self), r) == old(self).opened();
    fn duplicate(&mut self, writer: &Self::Writer) -> (r: Result<Self::Writer, Self::Error>)
        ensures (*final(self), r) == old(self).cloned(*writer);
    fn spawn(&mut self, program: &str, dll: &Self::Path, stdout: Self::Writer, stderr: Self::Writer)
        -> (r: Result<Self::Child, Self::Error>)
        ensures (*final(self), r) == old(self).launched(program@, *dll, stdout, stderr);
    fn read(&mut self, reader: &mut Self::Reader) -> (r: Result<Vec<u8>, Self::Error>)
        ensures (*final(self), r) == old(self).drained(*old(reader));
    fn wait(&mut self, child: Self::Child) -> (r: Result<Option<i32>, Self::Error>)
        ensures (*final(self), r) == old(self).waited(child);

    spec fn logged(self, text: Seq<char>) -> Self;
    spec fn locked(self) -> (Self, Self::Sink);
    spec fn written(self, sink: Self::Sink, data: Seq<u8>) -> (Self, Self::Sink, Result<(), Self::Error>);
    fn log(&mut self, text: &str) ensures *final(self) == old(self).logged(text@);
    fn stdout(&mut self) -> (s: Self::Sink) ensures (*final(self), s) == old(self).locked();
    fn write(&mut self, sink: &mut Self::Sink, data: &[u8]) -> (r: Result<(), Self::Error>)
        ensures (*final(self), *final(sink), r) == old(self).written(*old(sink), data@);
}

spec fn strip_lf(bytes: Seq<u8>) -> Seq<u8>
    decreases bytes.len()
{
    if bytes.len() > 0 && bytes.last() == 10u8 { strip_lf(bytes.drop_last()) } else { bytes }
}

spec fn execution<P: ProducerProbe>(io: P, dll: P::Path) -> (P, Result<bool, P::Error>) {
    let (a, pipe) = io.opened();
    match pipe {
        Err(e) => (a, Err(e)),
        Ok((reader, writer)) => match a.cloned(writer) {
            (b, Err(e)) => (b, Err(e)),
            (b, Ok(copy)) => match b.launched("dotnet"@, dll, copy, writer) {
                (c, Err(_)) => (c, Ok(false)),
                (c, Ok(child)) => {
                    let (d, read) = c.drained(reader);
                    let (end, waited) = d.waited(child);
                    (end, match waited {
                        Err(e) => Err(e),
                        Ok(status) => match read {
                            Err(e) => Err(e),
                            Ok(msg) => Ok(status == Some(2i32) && strip_lf(msg@) ==
                                "LEAN_PRODUCER_FAILED expected lean-utility-input, ensure-cache, with-cache-reader or with-cache-writer".spec_bytes()),
                        },
                    })
                },
            },
        },
    }
}

spec fn probe_reply<P: ProducerProbe>(io: P, dll: P::Path) -> (P, Result<u8, P::Error>) {
    match execution(io, dll) {
        (end, Err(e)) => (end, Err(e)),
        (end, Ok(false)) => (end.logged(PRODUCER_UNUSABLE@), Ok(0u8)),
        (end, Ok(true)) => {
            let (a, sink) = end.logged(PRODUCER_REUSED@).locked();
            match a.written(sink, P::encoded(dll)) {
                (b, _, Err(e)) => (b, Err(e)),
                (b, next, Ok(())) => {
                    let (c, _, line) = b.written(next, "\n".spec_bytes());
                    (c, match line { Err(e) => Err(e), Ok(()) => Ok(0u8) })
                },
            }
        },
    }
}

spec fn checked_bundle<P: ProducerProbe>(io: P, directory: P::Path) -> (P, Result<u8, P::Error>) {
    let dll = P::joined(directory, "StrataLint.Lean.dll"@);
    let (a, binary) = io.file(dll);
    if !binary { (a.logged(PRODUCER_INCOMPLETE@), Ok(0u8)) } else {
        let (b, deps) = a.file(P::joined(directory, "StrataLint.Lean.deps.json"@));
        if !deps { (b.logged(PRODUCER_INCOMPLETE@), Ok(0u8)) } else {
            let (c, config) = b.file(P::joined(directory, "StrataLint.Lean.runtimeconfig.json"@));
            if !config { (c.logged(PRODUCER_INCOMPLETE@), Ok(0u8)) } else { probe_reply(c, dll) }
        }
    }
}

spec fn producer_result<P: ProducerProbe>(io: P, args: Seq<P::Arg>) -> (P, Result<u8, P::Error>) {
    if args.len() != 1 || P::blank(args[0]) { (io.logged(PRODUCER_USAGE@), Ok(2u8)) }
    else {
        let (a, found) = io.directory(args[0]);
        if !found { (a.logged(PRODUCER_ABSENT@), Ok(0u8)) }
        else { match a.resolved(args[0]) {
            (b, Err(e)) => (b, Err(e)),
            (b, Ok(dir)) => checked_bundle(b, dir),
        }}
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == strip_lf(message@)))]
fn producer_message(mut message: Vec<u8>) -> Vec<u8> {
    #[cfg(verus_keep_ghost)]
    let original: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(message@));
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant strip_lf(message@) == strip_lf(original@),
        decreases message.len(),
    ))]
    while !message.is_empty() && message[message.len() - 1] == b'\n' {
        #[cfg(verus_keep_ghost)]
        proof! { assert(strip_lf(message@) == strip_lf(message@.drop_last())); }
        message.pop();
    }
    message
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out) == execution(*old(io), *dll),
))]
fn try_producer<P: ProducerProbe>(
    io: &mut P,
    dll: &P::Path,
) -> std::result::Result<bool, P::Error> {
    // Clone one writer so stdout and stderr keep their original interleaving.
    let (mut reader, writer) = io.pipe()?;
    let stdout = io.duplicate(&writer)?;
    let Ok(child) = io.spawn("dotnet", dll, stdout, writer) else {
        return Ok(false);
    };
    let read = io.read(&mut reader);
    let status = io.wait(child)?;
    let message = producer_message(read?);
    Ok(policy::runnable_producer(true, status.unwrap_or(-1), &message))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out) == probe_reply(*old(io), *dll),
))]
fn report_producer<P: ProducerProbe>(
    io: &mut P,
    dll: &P::Path,
) -> std::result::Result<u8, P::Error> {
    if try_producer(io, dll)? {
        io.log(PRODUCER_REUSED);
        let mut out = io.stdout();
        io.write(&mut out, P::bytes(dll))?;
        io.write(&mut out, "\n".as_bytes())?;
    } else {
        io.log(PRODUCER_UNUSABLE);
    }
    Ok(0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out) == producer_result(*old(io), args@),
))]
fn probe_producer<P: ProducerProbe>(
    io: &mut P,
    args: &[P::Arg],
) -> std::result::Result<u8, P::Error> {
    if args.len() != 1 || P::empty(&args[0]) {
        io.log(PRODUCER_USAGE);
        return Ok(2);
    }
    if !io.is_dir(&args[0]) {
        io.log(PRODUCER_ABSENT);
        return Ok(0);
    }
    let directory = io.canonicalize(&args[0])?;
    let dll = P::join(&directory, "StrataLint.Lean.dll");
    if !io.is_file(&dll)
        || !io.is_file(&P::join(&directory, "StrataLint.Lean.deps.json"))
        || !io.is_file(&P::join(&directory, "StrataLint.Lean.runtimeconfig.json"))
    {
        io.log(PRODUCER_INCOMPLETE);
        return Ok(0);
    }
    report_producer(io, &dll)
}

#[cfg(not(verus_keep_ghost))]
trait ProducerProbe {
    type Arg;
    type Path;
    type Error;
    type Reader;
    type Writer;
    type Child;
    type Sink;

    fn empty(arg: &Self::Arg) -> bool;
    fn is_dir(&mut self, arg: &Self::Arg) -> bool;
    fn canonicalize(&mut self, arg: &Self::Arg) -> std::result::Result<Self::Path, Self::Error>;
    fn join(path: &Self::Path, name: &str) -> Self::Path;
    fn is_file(&mut self, path: &Self::Path) -> bool;
    fn bytes(path: &Self::Path) -> &[u8];
    fn pipe(&mut self) -> std::result::Result<(Self::Reader, Self::Writer), Self::Error>;
    fn duplicate(&mut self, writer: &Self::Writer) -> std::result::Result<Self::Writer, Self::Error>;
    fn spawn(
        &mut self,
        program: &str,
        dll: &Self::Path,
        stdout: Self::Writer,
        stderr: Self::Writer,
    ) -> std::result::Result<Self::Child, Self::Error>;
    fn read(&mut self, reader: &mut Self::Reader) -> std::result::Result<Vec<u8>, Self::Error>;
    fn wait(&mut self, child: Self::Child) -> std::result::Result<Option<i32>, Self::Error>;
    fn log(&mut self, text: &str);
    fn stdout(&mut self) -> Self::Sink;
    fn write(&mut self, sink: &mut Self::Sink, data: &[u8]) -> std::result::Result<(), Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
struct NativeProbe;

#[cfg(not(verus_keep_ghost))]
impl ProducerProbe for NativeProbe {
    type Arg = OsString;
    type Path = std::path::PathBuf;
    type Error = io::Error;
    type Reader = io::PipeReader;
    type Writer = io::PipeWriter;
    type Child = std::process::Child;
    type Sink = io::StdoutLock<'static>;

    // verus-boundary da03e9facb5ae7eff54ae5552336a5022f0140bfc581cab1bb8c3a993e602542 Use the native OsString emptiness observation.
    fn empty(arg: &OsString) -> bool {
        arg.is_empty()
    }

    // verus-boundary cebd6627bc9589e519a7c596e691f8d2dafbbc4452c0f42497dfef1e157d5284 Observe the given OS path with Path::is_dir, including its false result on metadata errors.
    fn is_dir(&mut self, arg: &OsString) -> bool {
        Path::new(arg).is_dir()
    }

    // verus-boundary c3c8128ed26556fcd63e7ae0ccd24182e33c92d23c8985bdd515e41f306b6b68 Return the canonical bundle path or the original filesystem error.
    fn canonicalize(&mut self, arg: &OsString) -> io::Result<Self::Path> {
        Path::new(arg).canonicalize()
    }

    // verus-boundary 10a0cad1c1fc9332e2dc00e18db769113ec2e0074472ceffeb455888010832f9 Join the supplied filename to a native path using PathBuf::join.
    fn join(path: &Self::Path, name: &str) -> Self::Path {
        path.join(name)
    }

    // verus-boundary dd9ed7fa89f38928ed9a78e97a047af4ef9a2f37d7ad5beca272caad904bd9e7 Observe Path::is_file for the given bundle entry.
    fn is_file(&mut self, path: &Self::Path) -> bool {
        path.is_file()
    }

    // verus-boundary 213a552873fd06fc1123bd72ae5c97b178de07da2c617c5a65a7e323246e89d8 Borrow the native encoded path bytes without a Unicode conversion.
    fn bytes(path: &Self::Path) -> &[u8] {
        path.as_os_str().as_encoded_bytes()
    }

    // verus-boundary 21f94da33f33a9c22290344665c7144cb3273ede45bf63ff8b8d519423984f45 Request a single connected pair of native pipe handles.
    fn pipe(&mut self) -> io::Result<(Self::Reader, Self::Writer)> {
        io::pipe()
    }

    // verus-boundary 6d297e24461739979b9d604a2cc6f1177a17eb7e714c401fddef1609c69c5e78 Duplicate the write end of the same OS pipe, preserving the OS error.
    fn duplicate(&mut self, writer: &Self::Writer) -> io::Result<Self::Writer> {
        writer.try_clone()
    }

    // verus-boundary 51850d769ecf85ce95d1dcced0c130d0df726cb86a6d9b8ec569852990996659 Pass the supplied DLL as the sole argument and transfer both supplied descriptors to Command::spawn.
    fn spawn(
        &mut self,
        program: &str,
        dll: &Self::Path,
        stdout: Self::Writer,
        stderr: Self::Writer,
    ) -> io::Result<Self::Child> {
        Command::new(program).arg(dll).stdout(stdout).stderr(stderr).spawn()
    }

    // verus-boundary 976cc1cb28019a8b8e2795b862518fbce13547af6dc225ffabbba60f50dada9b Read the combined pipe into a fresh native byte buffer through EOF, retaining read errors.
    fn read(&mut self, reader: &mut Self::Reader) -> io::Result<Vec<u8>> {
        let mut data = Vec::new();
        reader.read_to_end(&mut data).map(|_| data)
    }

    // verus-boundary a693524544bd74c01684cb714996fff2564c9ec3c2c858e70cf18b12d6f022a1 Wait for the owned child and observe its optional exit code or the original wait error.
    fn wait(&mut self, mut child: Self::Child) -> io::Result<Option<i32>> {
        child.wait().map(|exit| exit.code())
    }

    // verus-boundary 53fee500c267c412788eb5aebe8a963f7f1b9f27c9bdce07c0592d6291483f2f Write one supplied diagnostic line to stderr.
    fn log(&mut self, text: &str) {
        eprintln!("{text}");
    }

    // verus-boundary 1d15df763263c9ff57f90feb273c63309011298e246be7c12d620a2175ba9521 Lock standard output for both writes of a successful reply.
    fn stdout(&mut self) -> Self::Sink {
        io::stdout().lock()
    }

    // verus-boundary b68d9308fdffd686854b425bbce2c3eab050dc80a70facf4f824e140cf6bea52 Write the supplied bytes on the existing stdout lock, preserving write_all errors.
    fn write(&mut self, sink: &mut Self::Sink, data: &[u8]) -> io::Result<()> {
        sink.write_all(data)
    }
}

// Keep OS arguments borrowed. Only the verb is interpreted as text.
enum Invocation<'a, A> {
    Pin,
    Assignment(&'a [A]),
    Generation(&'a [A]),
    PackShard(&'a [A]),
    PackUnit(&'a [A], bool),
    RestoreMembers(&'a [A]),
    Fetch(&'a [A]),
    Inventory(&'a [A], Option<&'a A>, Option<(&'a A, bool)>),
    Lane(&'a [A]),
    Worker(&'a [A]),
    Scope(&'a A),
    ScheduleCheck(&'a A),
    Ready(&'a A),
    Dispatch(&'a [A]),
    Artifact(&'a A, Option<&'a A>),
    Jobs(&'a A, &'a A),
    ComposeMatrix(&'a A, &'a A),
    SelectMatrix(&'a A, &'a A, &'a A),
    Batch(&'a [A]),
    CheckReceipts(&'a A, &'a A, Option<&'a A>),
    Results(&'a A, bool),
    Pending(&'a [A]),
    Receipts(&'a A),
    Discover(&'a A),
    LegacyReceipt(&'a A, &'a A),
    LegacyKeys(&'a [A]),
    SourceKeys(&'a [A]),
    Graph(&'a [A]),
    ArtifactFacets(&'a [A]),
    UtilityInputs(&'a A),
    UtilityWorkspace(&'a [A]),
    SelectReports,
    ReportKeys(&'a A, bool),
    ReportCheckout(&'a A),
    Shards(&'a A, bool),
    Schedule(&'a A),
    Recover(&'a A),
    Publish(&'a A, bool),
    Workers(&'a A, bool),
    SelectInputs(&'a A),
    LegacyInputs(&'a A),
    Archive(&'a A),
    Imports(&'a A),
    Groups(&'a A),
    ReportPlan(&'a A),
    ObservePlan(&'a A),
    PublishPlan(&'a A),
    PlanReports,
    ModulePlan,
    Publication(publication_action::Action),
    Coordinate(dispatch_action::Operation),
    LocalBatch(&'a [A]),
    PlanCompiler,
    RecoverReceipts(&'a [A]),
    Baseline(&'a [A]),
    Published(&'a [A], bool),
    ShardRecovery(&'a [A]),
    ReportPair(&'a A),
    Layout(&'a A),
    Replay,
    Stage(&'a [A]),
    ModuleIndex(&'a [A], bool),
    Promote(&'a [A]),
    Module(&'a [A]),
    Adopt(&'a [A]),
    Pack(&'a [A]),
    Context(&'a A, &'a A),
    ReportDigest(&'a [A]),
    Approved(&'a A, &'a A),
    GeneratedProduct(&'a [A], bool),
    PackageSeed(&'a [A]),
    RestoreSeed(&'a [A]),
    Custom(&'a [A], bool, bool),
    Preflight(&'a [A], bool),
    Snapshot(&'a [A], bool),
    ReleaseBase(&'a [A]),
    VerificationBase(&'a [A], bool),
    InstallSparse(&'a [A]),
    Marker(&'a [A]),
    PrepareRelease(&'a [A]),
    PrepareSparse(&'a [A]),
    InstallBase(&'a [A]),
    ColdSupport(&'a [A]),
    Catalog(&'a [A]),
    Staged(&'a [A]),
    Checkpoint(&'a [A]),
    Probe(&'a [A]),
    Json(&'a [A]),
}

type Route<'a, A> = Option<Invocation<'a, A>>;

#[cfg(verus_keep_ghost)]
verus! {
spec fn worker_route<'a, A>(name: &str, a: &'a [A], rest: &'a [A], files: &'a [A]) -> Route<'a, A> {
    let n = a.len();
    if name@ == "pin-compiler"@ && n == 1 { Some(Invocation::Pin) }
    else if name@ == "run-compiler-units"@ { Some(Invocation::Assignment(rest)) }
    else if name@ == "compiler-receipts-put"@ || name@ == "generation-get"@ { Some(Invocation::Generation(a)) }
    else if name@ == "pack-compiler-shard"@ || name@ == "measure-compiler-shards"@
        || name@ == "publish-compiler-shards"@ { Some(Invocation::PackShard(a)) }
    else if name@ == "pack-compiler-unit"@ { Some(Invocation::PackUnit(rest, false)) }
    else if name@ == "publish-compiler-unit"@ { Some(Invocation::PackUnit(rest, true)) }
    else if name@ == "restore-compiler-members"@ { Some(Invocation::RestoreMembers(rest)) }
    else if name@ == "fetch-compiler-archive"@ { Some(Invocation::Fetch(rest)) }
    else if name@ == "compiler-archive-inventory"@ { Some(Invocation::Inventory(rest, None, None)) }
    else if name@ == "select-compiler-archive"@ && n == 6 {
        Some(Invocation::Inventory(files, Some(&a[5]), None))
    } else if name@ == "stage-compiler-archive"@ && n == 7 {
        Some(Invocation::Inventory(files, Some(&a[5]), Some((&a[6], false))))
    } else if name@ == "restore-compiler-archive"@ && n == 7 {
        Some(Invocation::Inventory(files, Some(&a[5]), Some((&a[6], true))))
    } else if name@ == "compiler-lane-layout"@ { Some(Invocation::Lane(rest)) }
    else if name@ == "run-compiler-shard-lane"@ { Some(Invocation::Worker(rest)) }
    else if name@ == "compiler-receipt-scopes"@ && n == 2 { Some(Invocation::Scope(&a[1])) }
    else if name@ == "check-compiler-schedule"@ && n == 2 { Some(Invocation::ScheduleCheck(&a[1])) }
    else if name@ == "ready-compiler-batches"@ && n == 2 { Some(Invocation::Ready(&a[1])) }
    else { None }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == worker_route(name, a, rest, files)))]
fn worker_command<'a, A>(name: &str, a: &'a [A], rest: &'a [A], files: &'a [A]) -> Route<'a, A> {
    use Invocation::*;
    if a.len() == 1 && name == "pin-compiler" {
        Some(Pin)
    } else if name == "run-compiler-units" {
        Some(Assignment(rest))
    } else if name == "compiler-receipts-put" || name == "generation-get" {
        Some(Generation(a))
    } else if name == "pack-compiler-shard" || name == "measure-compiler-shards" || name == "publish-compiler-shards" {
        Some(PackShard(a))
    } else if name == "pack-compiler-unit" || name == "publish-compiler-unit" {
        Some(PackUnit(rest, name == "publish-compiler-unit"))
    } else if name == "restore-compiler-members" {
        Some(RestoreMembers(rest))
    } else if name == "fetch-compiler-archive" {
        Some(Fetch(rest))
    } else if name == "compiler-archive-inventory" {
        Some(Inventory(rest, None, None))
    } else if a.len() == 6 && name == "select-compiler-archive" {
        Some(Inventory(files, Some(&a[5]), None))
    } else if a.len() == 7 && (name == "stage-compiler-archive" || name == "restore-compiler-archive") {
        Some(Inventory(files, Some(&a[5]), Some((&a[6], name == "restore-compiler-archive"))))
    } else if name == "compiler-lane-layout" {
        Some(Lane(rest))
    } else if name == "run-compiler-shard-lane" {
        Some(Worker(rest))
    } else if a.len() == 2 && name == "compiler-receipt-scopes" {
        Some(Scope(&a[1]))
    } else if a.len() == 2 && name == "check-compiler-schedule" {
        Some(ScheduleCheck(&a[1]))
    } else if a.len() == 2 && name == "ready-compiler-batches" {
        Some(Ready(&a[1]))
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn receipt_route<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    let n = a.len();
    if (n == 2 && (name@ == "plan-compiler-dispatch"@ || name@ == "recover-compiler-dispatch"@
        || name@ == "check-compiler-release"@)) || (n == 3 && name@ == "encode-compiler-dispatch"@) {
        Some(Invocation::Dispatch(a))
    } else if n == 2 && name@ == "compiler-result-artifact"@ { Some(Invocation::Artifact(&a[1], None)) }
    else if n == 3 && name@ == "compiler-result-artifact"@ { Some(Invocation::Artifact(&a[1], Some(&a[2]))) }
    else if n == 2 && (name@ == "select-compiler-runs"@ || name@ == "resolve-compiler-dispatch"@
        || name@ == "compiler-job-results"@) { Some(Invocation::Jobs(&a[1], &a[0])) }
    else if n == 3 && name@ == "compose-compiler-matrix"@ { Some(Invocation::ComposeMatrix(&a[1], &a[2])) }
    else if n == 4 && name@ == "select-compiler-matrix"@ { Some(Invocation::SelectMatrix(&a[1], &a[2], &a[3])) }
    else if name@ == "run-compiler-shard-batch"@ { Some(Invocation::Batch(rest)) }
    else if n == 4 && name@ == "compiler-restore-inputs"@ { Some(Invocation::CheckReceipts(&a[1], &a[3], Some(&a[2]))) }
    else if n == 2 && name@ == "check-compiler-results"@ { Some(Invocation::Results(&a[1], false)) }
    else if n == 2 && name@ == "check-compiler-batch"@ { Some(Invocation::Results(&a[1], true)) }
    else if n == 3 && name@ == "check-compiler-receipts"@ { Some(Invocation::CheckReceipts(&a[1], &a[2], None)) }
    else if name@ == "compiler-pending-shards"@ { Some(Invocation::Pending(rest)) }
    else if n == 2 && name@ == "compiler-receipts"@ { Some(Invocation::Receipts(&a[1])) }
    else if n == 2 && name@ == "discover-legacy-inputs"@ { Some(Invocation::Discover(&a[1])) }
    else if n == 3 && name@ == "check-legacy-receipt"@ { Some(Invocation::LegacyReceipt(&a[1], &a[2])) }
    else if name@ == "legacy-checkpoint-keys"@ { Some(Invocation::LegacyKeys(rest)) }
    else if name@ == "compiler-source-keys"@ { Some(Invocation::SourceKeys(rest)) }
    else if name@ == "compiler-source-graph"@ { Some(Invocation::Graph(rest)) }
    else if name@ == "compiler-artifact-facets"@ { Some(Invocation::ArtifactFacets(rest)) }
    else { None }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == receipt_route(name, a, rest)))]
fn receipt_command<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    use Invocation::*;
    let n = a.len();
    if (n == 2 && (name == "plan-compiler-dispatch" || name == "recover-compiler-dispatch"
        || name == "check-compiler-release")) || (n == 3 && name == "encode-compiler-dispatch") {
        Some(Dispatch(a))
    } else if (n == 2 || n == 3) && name == "compiler-result-artifact" {
        Some(Artifact(&a[1], a.get(2)))
    } else if n == 2 && (name == "select-compiler-runs" || name == "resolve-compiler-dispatch"
        || name == "compiler-job-results") {
        Some(Jobs(&a[1], &a[0]))
    } else if n == 3 && name == "compose-compiler-matrix" {
        Some(ComposeMatrix(&a[1], &a[2]))
    } else if n == 4 && name == "select-compiler-matrix" {
        Some(SelectMatrix(&a[1], &a[2], &a[3]))
    } else if name == "run-compiler-shard-batch" {
        Some(Batch(rest))
    } else if n == 4 && name == "compiler-restore-inputs" {
        Some(CheckReceipts(&a[1], &a[3], Some(&a[2])))
    } else if n == 2 && (name == "check-compiler-results" || name == "check-compiler-batch") {
        Some(Results(&a[1], name == "check-compiler-batch"))
    } else if n == 3 && name == "check-compiler-receipts" {
        Some(CheckReceipts(&a[1], &a[2], None))
    } else if name == "compiler-pending-shards" {
        Some(Pending(rest))
    } else if n == 2 && name == "compiler-receipts" {
        Some(Receipts(&a[1]))
    } else if n == 2 && name == "discover-legacy-inputs" {
        Some(Discover(&a[1]))
    } else if n == 3 && name == "check-legacy-receipt" {
        Some(LegacyReceipt(&a[1], &a[2]))
    } else if name == "legacy-checkpoint-keys" {
        Some(LegacyKeys(rest))
    } else if name == "compiler-source-keys" {
        Some(SourceKeys(rest))
    } else if name == "compiler-source-graph" {
        Some(Graph(rest))
    } else if name == "compiler-artifact-facets" {
        Some(ArtifactFacets(rest))
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn plan_route<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    if name@ == "report-utility-workspace"@ { Some(Invocation::UtilityWorkspace(rest)) }
    else if a.len() == 1 && name@ == "select-report-modules"@ { Some(Invocation::SelectReports) }
    else if a.len() != 2 { None }
    else {
        let p = &a[1];
        if name@ == "report-utility-inputs"@ { Some(Invocation::UtilityInputs(p)) }
        else if name@ == "project-report-targets"@ { Some(Invocation::ReportKeys(p, false)) }
        else if name@ == "checkout-report-targets"@ { Some(Invocation::ReportCheckout(p)) }
        else if name@ == "report-target-scope"@ { Some(Invocation::ReportKeys(p, true)) }
        else if name@ == "plan-module-shards"@ { Some(Invocation::Shards(p, false)) }
        else if name@ == "schedule-compiler-units"@ { Some(Invocation::Schedule(p)) }
        else if name@ == "recover-compiler-candidates"@ { Some(Invocation::Recover(p)) }
        else if name@ == "publish-compiler-catalog"@ { Some(Invocation::Publish(p, false)) }
        else if name@ == "publish-compiler-plan"@ { Some(Invocation::Publish(p, true)) }
        else if name@ == "snapshot-compiler-workers"@ { Some(Invocation::Workers(p, false)) }
        else if name@ == "read-compiler-workers"@ { Some(Invocation::Workers(p, true)) }
        else if name@ == "select-compiler-inputs"@ { Some(Invocation::SelectInputs(p)) }
        else if name@ == "select-legacy-compiler-inputs"@ { Some(Invocation::LegacyInputs(p)) }
        else if name@ == "read-compiler-archive"@ { Some(Invocation::Archive(p)) }
        else if name@ == "classify-compiler-imports"@ { Some(Invocation::Imports(p)) }
        else if name@ == "recover-compiler-groups"@ { Some(Invocation::Groups(p)) }
        else if name@ == "plan-report-shards"@ { Some(Invocation::Shards(p, true)) }
        else if name@ == "report-publication-plan"@ { Some(Invocation::ReportPlan(p)) }
        else if name@ == "observe-report-plan"@ { Some(Invocation::ObservePlan(p)) }
        else if name@ == "publish-report-plan"@ { Some(Invocation::PublishPlan(p)) }
        else { None }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == plan_route(name, a, rest)))]
fn plan_command<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    use Invocation::*;
    if name == "report-utility-workspace" {
        return Some(UtilityWorkspace(rest));
    }
    if a.len() == 1 && name == "select-report-modules" {
        return Some(SelectReports);
    }
    if a.len() != 2 {
        return None;
    }
    let p = &a[1];
    if name == "report-utility-inputs" { Some(UtilityInputs(p)) }
    else if name == "project-report-targets" { Some(ReportKeys(p, false)) }
    else if name == "checkout-report-targets" { Some(ReportCheckout(p)) }
    else if name == "report-target-scope" { Some(ReportKeys(p, true)) }
    else if name == "plan-module-shards" { Some(Shards(p, false)) }
    else if name == "schedule-compiler-units" { Some(Schedule(p)) }
    else if name == "recover-compiler-candidates" { Some(Recover(p)) }
    else if name == "publish-compiler-catalog" { Some(Publish(p, false)) }
    else if name == "publish-compiler-plan" { Some(Publish(p, true)) }
    else if name == "snapshot-compiler-workers" || name == "read-compiler-workers" {
        Some(Workers(p, name == "read-compiler-workers"))
    } else if name == "select-compiler-inputs" { Some(SelectInputs(p)) }
    else if name == "select-legacy-compiler-inputs" { Some(LegacyInputs(p)) }
    else if name == "read-compiler-archive" { Some(Archive(p)) }
    else if name == "classify-compiler-imports" { Some(Imports(p)) }
    else if name == "recover-compiler-groups" { Some(Groups(p)) }
    else if name == "plan-report-shards" { Some(Shards(p, true)) }
    else if name == "report-publication-plan" { Some(ReportPlan(p)) }
    else if name == "observe-report-plan" { Some(ObservePlan(p)) }
    else if name == "publish-report-plan" { Some(PublishPlan(p)) }
    else { None }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn publication_route<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    let n = a.len();
    if n == 1 && name@ == "plan-report-checkout"@ { Some(Invocation::PlanReports) }
    else if n == 1 && name@ == "module-plan"@ { Some(Invocation::ModulePlan) }
    else if n == 1 && name@ == "module-stage"@ { Some(Invocation::Publication(publication_action::Action::Stage)) }
    else if n == 1 && name@ == "module-promote"@ { Some(Invocation::Publication(publication_action::Action::Promote)) }
    else if n == 1 && name@ == "compiler-coordinate-prepare"@ { Some(Invocation::Coordinate(dispatch_action::Operation::Prepare)) }
    else if n == 1 && name@ == "compiler-coordinate"@ { Some(Invocation::Coordinate(dispatch_action::Operation::Coordinate)) }
    else if n == 1 && name@ == "compiler-coordinate-local"@ { Some(Invocation::Coordinate(dispatch_action::Operation::Local)) }
    else if n == 1 && name@ == "compiler-assigned"@ { Some(Invocation::Coordinate(dispatch_action::Operation::Assigned)) }
    else if (n == 1 || n == 6) && name@ == "compiler-coordinate-batch"@ { Some(Invocation::LocalBatch(rest)) }
    else if n == 1 && name@ == "plan-compiler-checkout"@ { Some(Invocation::PlanCompiler) }
    else if name@ == "recover-module-receipts"@ { Some(Invocation::RecoverReceipts(rest)) }
    else if name@ == "read-published-index"@ { Some(Invocation::Baseline(rest)) }
    else if name@ == "select-published-compiler"@ { Some(Invocation::Published(rest, false)) }
    else if name@ == "restore-published-compiler"@ { Some(Invocation::Published(rest, true)) }
    else if name@ == "module-shard-recovery"@ { Some(Invocation::ShardRecovery(rest)) }
    else if n == 2 && name@ == "read-published-report-pair"@ { Some(Invocation::ReportPair(&a[1])) }
    else if n == 2 && name@ == "recover-publication-layout"@ { Some(Invocation::Layout(&a[1])) }
    else if n == 1 && name@ == "replay-compiler-plan"@ { Some(Invocation::Replay) }
    else if name@ == "stage-module-index"@ { Some(Invocation::Stage(rest)) }
    else if name@ == "reuse-module-index"@ { Some(Invocation::ModuleIndex(rest, true)) }
    else if name@ == "assemble-module-index"@ { Some(Invocation::ModuleIndex(rest, false)) }
    else if name@ == "promote-module-index"@ { Some(Invocation::Promote(rest)) }
    else if name@ == "module-request"@ || name@ == "module-result"@ { Some(Invocation::Module(a)) }
    else { None }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == publication_route(name, a, rest)))]
fn publication_command<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    use Invocation::*;
    if a.len() == 1 {
        if name == "plan-report-checkout" { return Some(PlanReports); }
        if name == "module-plan" { return Some(ModulePlan); }
        if name == "module-stage" { return Some(Publication(publication_action::Action::Stage)); }
        if name == "module-promote" { return Some(Publication(publication_action::Action::Promote)); }
        if let Some(op) = dispatch_action::operation(name) { return Some(Coordinate(op)); }
        if name == "plan-compiler-checkout" { return Some(PlanCompiler); }
    }
    if (a.len() == 1 || a.len() == 6) && name == "compiler-coordinate-batch" { Some(LocalBatch(rest)) }
    else if name == "recover-module-receipts" { Some(RecoverReceipts(rest)) }
    else if name == "read-published-index" { Some(Baseline(rest)) }
    else if name == "select-published-compiler" { Some(Published(rest, false)) }
    else if name == "restore-published-compiler" { Some(Published(rest, true)) }
    else if name == "module-shard-recovery" { Some(ShardRecovery(rest)) }
    else if a.len() == 2 && name == "read-published-report-pair" { Some(ReportPair(&a[1])) }
    else if a.len() == 2 && name == "recover-publication-layout" { Some(Layout(&a[1])) }
    else if a.len() == 1 && name == "replay-compiler-plan" { Some(Replay) }
    else if name == "stage-module-index" { Some(Stage(rest)) }
    else if name == "reuse-module-index" { Some(ModuleIndex(rest, true)) }
    else if name == "assemble-module-index" { Some(ModuleIndex(rest, false)) }
    else if name == "promote-module-index" { Some(Promote(rest)) }
    else if name == "module-request" || name == "module-result" { Some(Module(a)) }
    else { None }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn preparation_route<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    if name@ == "adopt-preparation"@ { Some(Invocation::Adopt(rest)) }
    else if name@ == "pack-preparation"@ { Some(Invocation::Pack(rest)) }
    else if name@ == "preparation-context"@ && a.len() == 3 { Some(Invocation::Context(&a[1], &a[2])) }
    else if name@ == "report-index-digest"@ { Some(Invocation::ReportDigest(rest)) }
    else if name@ == "--match-approved-producer"@ && a.len() == 3 { Some(Invocation::Approved(&a[1], &a[2])) }
    else if name@ == "stage-generated-product"@ || name@ == "restore-generated-product"@ { Some(Invocation::GeneratedProduct(rest, name@ == "restore-generated-product"@)) }
    else if name@ == "--package-lake-seed"@ { Some(Invocation::PackageSeed(rest)) }
    else if name@ == "restore-lake-seed"@ { Some(Invocation::RestoreSeed(rest)) }
    else if name@ == "publish-candidate-v4"@ { Some(Invocation::Custom(rest, false, true)) }
    else if name@ == "--candidate-v4-sequence"@ { Some(Invocation::Custom(rest, true, true)) }
    else if name@ == "publish-custom-v4"@ { Some(Invocation::Custom(rest, false, false)) }
    else if name@ == "--custom-v4-sequence"@ { Some(Invocation::Custom(rest, true, false)) }
    else if name@ == "public-production-preflight"@ { Some(Invocation::Preflight(rest, false)) }
    else if name@ == "--public-preflight-policy"@ { Some(Invocation::Preflight(rest, true)) }
    else if name@ == "publish-verified-indexed"@ { Some(Invocation::Snapshot(rest, false)) }
    else if name@ == "--verification-write-sequence"@ { Some(Invocation::Snapshot(rest, true)) }
    else { None }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == preparation_route(name, a, rest)))]
fn preparation_command<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Route<'a, A> {
    use Invocation::*;
    if name == "adopt-preparation" { Some(Adopt(rest)) }
    else if name == "pack-preparation" { Some(Pack(rest)) }
    else if a.len() == 3 && name == "preparation-context" { Some(Context(&a[1], &a[2])) }
    else if name == "report-index-digest" { Some(ReportDigest(rest)) }
    else if a.len() == 3 && name == "--match-approved-producer" { Some(Approved(&a[1], &a[2])) }
    else if name == "stage-generated-product" || name == "restore-generated-product" { Some(GeneratedProduct(rest, name == "restore-generated-product")) }
    else if name == "--package-lake-seed" { Some(PackageSeed(rest)) }
    else if name == "restore-lake-seed" { Some(RestoreSeed(rest)) }
    else if name == "publish-candidate-v4" { Some(Custom(rest, false, true)) }
    else if name == "--candidate-v4-sequence" { Some(Custom(rest, true, true)) }
    else if name == "publish-custom-v4" { Some(Custom(rest, false, false)) }
    else if name == "--custom-v4-sequence" { Some(Custom(rest, true, false)) }
    else if name == "public-production-preflight" { Some(Preflight(rest, false)) }
    else if name == "--public-preflight-policy" { Some(Preflight(rest, true)) }
    else if name == "publish-verified-indexed" { Some(Snapshot(rest, false)) }
    else if name == "--verification-write-sequence" { Some(Snapshot(rest, true)) }
    else { None }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn restore_route<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Invocation<'a, A> {
    if name@ == "select-release-base"@ { Invocation::ReleaseBase(rest) }
    else if name@ == "select-sparse-verification"@ { Invocation::VerificationBase(rest, true) }
    else if name@ == "select-verification-base"@ { Invocation::VerificationBase(rest, false) }
    else if name@ == "install-release-base"@ || name@ == "install-sparse-base"@ { Invocation::InstallSparse(rest) }
    else if name@ == "check-sparse-marker"@ { Invocation::Marker(rest) }
    else if name@ == "prepare-release-compiler"@ { Invocation::PrepareRelease(rest) }
    else if name@ == "prepare-sparse-base"@ { Invocation::PrepareSparse(rest) }
    else if name@ == "install-verification-base"@ { Invocation::InstallBase(rest) }
    else if name@ == "cold-compiler-support"@ { Invocation::ColdSupport(rest) }
    else if name@ == "open-release-catalog"@ { Invocation::Catalog(rest) }
    else if name@ == "check-staged-compiler"@ { Invocation::Staged(rest) }
    else if name@ == "checkpoint-pack"@ || name@ == "checkpoint-restore"@ { Invocation::Checkpoint(a) }
    else if name@ == "probe-producer"@ { Invocation::Probe(rest) }
    else { Invocation::Json(a) }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == restore_route(name, a, rest)))]
fn restore_command<'a, A>(name: &str, a: &'a [A], rest: &'a [A]) -> Invocation<'a, A> {
    use Invocation::*;
    if name == "select-release-base" { ReleaseBase(rest) }
    else if name == "select-sparse-verification" { VerificationBase(rest, true) }
    else if name == "select-verification-base" { VerificationBase(rest, false) }
    else if name == "install-release-base" || name == "install-sparse-base" { InstallSparse(rest) }
    else if name == "check-sparse-marker" { Marker(rest) }
    else if name == "prepare-release-compiler" { PrepareRelease(rest) }
    else if name == "prepare-sparse-base" { PrepareSparse(rest) }
    else if name == "install-verification-base" { InstallBase(rest) }
    else if name == "cold-compiler-support" { ColdSupport(rest) }
    else if name == "open-release-catalog" { Catalog(rest) }
    else if name == "check-staged-compiler" { Staged(rest) }
    else if name == "checkpoint-pack" || name == "checkpoint-restore" { Checkpoint(a) }
    else if name == "probe-producer" { Probe(rest) }
    else { Json(a) }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn command_for<'a, A>(name: &str, a: &'a [A], rest: &'a [A], files: &'a [A]) -> Invocation<'a, A> {
    if let Some(cmd) = worker_route(name, a, rest, files) { cmd }
    else if let Some(cmd) = receipt_route(name, a, rest) { cmd }
    else if let Some(cmd) = plan_route(name, a, rest) { cmd }
    else if let Some(cmd) = publication_route(name, a, rest) { cmd }
    else if let Some(cmd) = preparation_route(name, a, rest) { cmd }
    else { restore_route(name, a, rest) }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == command_for(name, a, rest, files)))]
fn classify<'a, A>(name: &str, a: &'a [A], rest: &'a [A], files: &'a [A]) -> Invocation<'a, A> {
    if let Some(cmd) = worker_command(name, a, rest, files) {
        return cmd;
    }
    if let Some(cmd) = receipt_command(name, a, rest) {
        return cmd;
    }
    if let Some(cmd) = plan_command(name, a, rest) {
        return cmd;
    }
    if let Some(cmd) = publication_command(name, a, rest) {
        return cmd;
    }
    if let Some(cmd) = preparation_command(name, a, rest) {
        return cmd;
    }
    restore_command(name, a, rest)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    if a.len() == 0 { out == Invocation::Json(a) }
    else { match C::unicode(&a[0]) {
        None => out == Invocation::Json(a),
        Some(name) => exists|rest: &[C::Arg], files: &[C::Arg]|
            rest@ == a@.subrange(1, a.len() as int)
            && files@ == (if a.len() >= 5 { a@.subrange(1, 5) } else { rest@ })
            && #[trigger] command_for(name, a, rest, files) == out,
    } },
))]
fn invocation<V: CompilerRow, C: PublicationCli<V>>(a: &[C::Arg]) -> Invocation<'_, C::Arg> {
    if a.is_empty() {
        return Invocation::Json(a);
    }
    let Some(name) = C::text(&a[0]) else {
        return Invocation::Json(a);
    };
    let rest = &a[1..a.len()];
    // Inventory takes four fixed inputs before the optional request and destination.
    let files = if a.len() >= 5 { &a[1..5] } else { rest };
    classify(name, a, rest, files)
}

// Declining adoption is silent. Only an error emits PR_CACHE_ERROR.
#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires
        forall|value: T| accept.requires((value,)),
        forall|error: E| report.requires((error,)),
    ensures match result {
        Ok(value) => exists|accepted: bool| #[trigger] accept.ensures((value,), accepted)
            && code == (if accepted { 0u8 } else { 2u8 }),
        Err(error) => code == 2 && report.ensures((error,), ()),
    },
))]
fn finish_preparation<T, E, A: FnOnce(T) -> bool, F: FnOnce(E)>(
    result: std::result::Result<T, E>,
    accept: A,
    report: F,
) -> u8 {
    match result {
        Ok(value) => if accept(value) { 0 } else { 2 },
        Err(error) => {
            report(error);
            2
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires forall|error: E| report.requires((error,)),
    ensures match result {
        Ok(status) => code == status,
        Err(error) => code == 1 && report.ensures((error,), ()),
    },
))]
fn finish_probe<E, F: FnOnce(E)>(result: std::result::Result<u8, E>, report: F) -> u8 {
    match result {
        Ok(status) => status,
        Err(error) => {
            report(error);
            1
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    code == if requested@ == observed@ && requested@.len() == 40
        && (forall|i: int| 0 <= i < requested@.len() ==>
            (48 <= (#[trigger] requested@[i]) <= 57 || 97 <= requested@[i] <= 102))
        { 0u8 } else { 1u8 },
))]
fn approval_exit(requested: &[u8], observed: &[u8]) -> u8 {
    if policy::approved_producer(requested, observed) { 0 } else { 1 }
}

mod graph_summary {
    #[cfg(verus_keep_ghost)]
    use super::*;
    use crate::compiler_schedule::runtime::GraphDiagnostic;
    use std::result::Result;

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn plain_byte(b: u8) -> bool {
        (b'0' <= b <= b'9') || (b'A' <= b <= b'Z') || (b'a' <= b <= b'z')
            || b == b'.' || b == b'_' || b == b'-'
    }

    spec fn hex_character(n: u8) -> char {
        (if n < 10 { (b'0' + n) as u8 } else { (55 + n) as u8 }) as char
    }

    spec fn literal_bytes(bytes: Seq<u8>, n: nat) -> Seq<char>
        decreases n,
    {
        if n == 0 { Seq::empty() } else {
            let before = literal_bytes(bytes, (n - 1) as nat);
            let b = bytes[n - 1];
            if plain_byte(b) { before.push(b as char) }
            else { before + ("\\x"@).push(hex_character(b / 16)).push(hex_character(b % 16)) }
        }
    }

    spec fn quoted(bytes: Seq<u8>) -> Seq<char> {
        "\""@ + literal_bytes(bytes, bytes.len()) + "\""@
    }

    spec fn path_text(path: Seq<String>, n: nat) -> Seq<char>
        decreases n,
    {
        if n == 0 { Seq::empty() } else {
            path_text(path, (n - 1) as nat)
                + (if n == 1 { Seq::empty() } else { " -> "@ })
                + quoted(vstd::utf8::encode_utf8(path[n - 1]@))
        }
    }

    spec fn summary_text(diagnostic: &GraphDiagnostic) -> Seq<char> {
        match diagnostic {
            GraphDiagnostic::MissingEdge { importer, dependency } =>
                "\n\n    Compiler graph: missing dependency "@
                    + quoted(vstd::utf8::encode_utf8(importer@)) + " -> "@
                    + quoted(vstd::utf8::encode_utf8(dependency@)) + "\n"@,
            GraphDiagnostic::Cycle { path } =>
                "\n\n    Compiler graph: cycle "@ + path_text(path@, path@.len()) + "\n"@,
        }
    }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => requires n < 16, ensures out == hex_character(n)))]
    fn hex(n: u8) -> char {
        (if n < 10 { b'0' + n } else { 55 + n }) as char
    }

    // Escape the original UTF-8 bytes losslessly. Node data never supplies
    // a raw quote, newline, Markdown delimiter, or HTML character.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures final(text)@ == old(text)@ + quoted(name.spec_bytes()),
    ))]
    fn push_node(text: &mut String, name: &str) {
        text.push_str("\"");
        let bytes = name.as_bytes();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= bytes.len(),
                bytes@ == name.spec_bytes(),
                text@ == old(text)@ + "\""@ + literal_bytes(bytes@, i as nat),
            decreases bytes.len() - i,
        ))]
        while i < bytes.len() {
            let b = bytes[i];
            match b {
                b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'.' | b'_' | b'-' => text.push(b as char),
                _ => {
                    text.push_str("\\x");
                    text.push(hex(b / 16));
                    text.push(hex(b % 16));
                }
            }
            i += 1;
        }
        text.push_str("\"");
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == summary_text(diagnostic)))]
    fn render(diagnostic: &GraphDiagnostic) -> String {
        let mut text = String::new();
        match diagnostic {
            GraphDiagnostic::MissingEdge { importer, dependency } => {
                text.push_str("\n\n    Compiler graph: missing dependency ");
                push_node(&mut text, importer.as_str());
                text.push_str(" -> ");
                push_node(&mut text, dependency.as_str());
            }
            GraphDiagnostic::Cycle { path } => {
                text.push_str("\n\n    Compiler graph: cycle ");
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant i <= path.len(),
                        text@ == "\n\n    Compiler graph: cycle "@ + path_text(path@, i as nat),
                    decreases path.len() - i,
                ))]
                while i < path.len() {
                    if i != 0 {
                        text.push_str(" -> ");
                    }
                    push_node(&mut text, path[i].as_str());
                    i += 1;
                }
            }
        }
        text.push_str("\n");
        text
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires forall|e:E, d:GraphDiagnostic| wrap.requires((e,d)),
        ensures match (result, diagnostic) {
            (Err(e), Some(d)) => out matches Err(tagged) && wrap.ensures((e,d),tagged),
            _ => out == result,
        },
    ))]
    fn attach_if_failed<T, E, F: FnOnce(E, GraphDiagnostic) -> E>(
        result: Result<T, E>,
        diagnostic: Option<GraphDiagnostic>,
        wrap: F,
    ) -> Result<T, E> {
        match (result, diagnostic) {
            (Err(error), Some(detail)) => Err(wrap(error, detail)),
            (result, _) => result,
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Summary: Sized {
        type Path;
        spec fn observed_path(self) -> (Self, Option<Self::Path>);
        spec fn attempted_append(self, path: Self::Path, text: Seq<char>) -> Self;
        fn path(&mut self) -> (out: Option<Self::Path>)
            ensures (*final(self), out) == old(self).observed_path();
        fn append(&mut self, path: Self::Path, text: &str)
            ensures *final(self) == old(self).attempted_append(path, text@);
    }

    spec fn summary_effect<S: Summary>(io: S, diagnostic: Option<&GraphDiagnostic>) -> S {
        match diagnostic {
            None => io,
            Some(d) => {
                let (observed, path) = io.observed_path();
                match path {
                    None => observed,
                    Some(path) => observed.attempted_append(path, summary_text(d)),
                }
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Summary: Sized {
        type Path;
        fn path(&mut self) -> Option<Self::Path>;
        fn append(&mut self, path: Self::Path, text: &str);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(io) == summary_effect(*old(io), diagnostic)))]
    fn append_diagnostic<S: Summary>(io: &mut S, diagnostic: Option<&GraphDiagnostic>) {
        if let Some(diagnostic) = diagnostic {
            if let Some(path) = io.path() {
                io.append(path, render(diagnostic).as_str());
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) mod runtime {
        use super::*;
        use std::{env, error::Error, ffi::OsString, fmt, fs::OpenOptions, io::Write};

        #[derive(Debug)]
        struct GraphFailure {
            error: Box<dyn Error>,
            diagnostic: GraphDiagnostic,
        }

        impl fmt::Display for GraphFailure {
            // verus-boundary 32e0f80da887d9b64adc9c67b9012ad8436ddd9dfea55103b625e3bb59cb5083 Delegate the original failure's Display to the same formatter.
            fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                fmt::Display::fmt(self.error.as_ref(), formatter)
            }
        }

        impl Error for GraphFailure {
            // verus-boundary 6958c2c32a194c3e8f30fc7290ecb4539dd6347ee0c20649df658ed67bcf656b Expose the original boxed error as the diagnostic wrapper's source.
            fn source(&self) -> Option<&(dyn Error + 'static)> {
                Some(self.error.as_ref())
            }
        }

        // verus-boundary 7f1deae94b05b07e01234d0a185924102edc77098a1d1b977e9ad875fabdadd5 Retain the supplied diagnostic and move the original boxed error unchanged.
        pub(crate) fn with_diagnostic(error: Box<dyn Error>, diagnostic: GraphDiagnostic) -> Box<dyn Error> {
            Box::new(GraphFailure { error, diagnostic })
        }

        // verus-boundary 558462309691289138ffdfaeaf354f600b898e21e9f73bd9a57ecde5b0d6ac38 Bind the verified attachment decision to the native boxed error adapter.
        pub(crate) fn attach<T>(
            result: Result<T, Box<dyn Error>>,
            diagnostic: Option<GraphDiagnostic>,
        ) -> Result<T, Box<dyn Error>> {
            attach_if_failed(result, diagnostic, with_diagnostic)
        }

        struct NativeSummary;

        impl Summary for NativeSummary {
            type Path = OsString;

            // verus-boundary bea2b63aa2f201ee59673058430361e034746b065cafb44ff6d195335a237758 Observe a nonempty native Actions summary path without decoding it as Unicode.
            fn path(&mut self) -> Option<OsString> {
                env::var_os("GITHUB_STEP_SUMMARY").filter(|path| !path.is_empty())
            }

            // verus-boundary c80cbc0174490651a83f17dce5b7937c3f6f9c97ca0359cd9ca52e918381432e Attempt one append of the verified text; leave OS failures out of both streams and the exit status.
            fn append(&mut self, path: OsString, text: &str) {
                if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path) {
                    let _ = file.write_all(text.as_bytes());
                }
            }
        }

        // verus-boundary c162b846648c8eadd7f654ce358e6b22a730f688a7dd38b4b5e6adf22e34e439 Borrow the diagnostic only from the actual native error being reported.
        pub(crate) fn diagnostic<'a>(error: &'a (dyn Error + 'static)) -> Option<&'a GraphDiagnostic> {
            error.downcast_ref::<GraphFailure>().map(|failure| &failure.diagnostic)
        }

        // verus-boundary 67754d0bf8e247a348357b6f096da4a5f55e81d7563ca0c1e2fdc68338a2eb51 Bind the error's graph diagnostic to the verified summary writer at an existing CLI failure exit.
        pub(crate) fn record_failure(error: &(dyn Error + 'static)) {
            append_diagnostic(&mut NativeSummary, diagnostic(error));
        }

        #[cfg(test)]
        pub(crate) fn assert_failure_summary_contract() {
            struct ObservedSummary {
                enabled: bool,
                write_fails: bool,
                lookups: usize,
                attempts: Vec<String>,
                text: String,
            }

            impl Summary for ObservedSummary {
                type Path = ();

                fn path(&mut self) -> Option<()> {
                    self.lookups += 1;
                    self.enabled.then_some(())
                }

                fn append(&mut self, _: (), text: &str) {
                    self.attempts.push(text.into());
                    if !self.write_fails {
                        self.text.push_str(text);
                    }
                }
            }

            let dependency = "X\n```<>&\"\\\r\u{202e}";
            let expected = concat!(
                "\n\n    Compiler graph: missing dependency ",
                r#""Alpha" -> "X\x0A\x60\x60\x60\x3C\x3E\x26\x22\x5C\x0D\xE2\x80\xAE""#,
                "\n",
            );
            for (enabled, write_fails) in [(false, false), (true, true), (true, false)] {
                let mut summary = ObservedSummary {
                    enabled,
                    write_fails,
                    lookups: 0,
                    attempts: Vec::new(),
                    text: "previous summary\n".into(),
                };
                let selection = crate::compiler_selection::runtime::selection(
                    serde_json::json!({
                        "kind":"compiler", "targets":{"Alpha":{"deps":[dependency]}}, "inherited":{}
                    }),
                    serde_json::Value::Null,
                    &serde_json::json!({"Alpha": {}}),
                );
                let mut stdout = Vec::new();
                let mut stderr = Vec::new();
                let status = crate::compiler_workers::finish(
                    selection,
                    |plan| stdout.push(plan),
                    |err| {
                        stderr.push(format!("compiler selection: {err}\n"));
                        append_diagnostic(&mut summary, diagnostic(err.as_ref()));
                    },
                );
                assert_eq!(status, 1);
                assert!(stdout.is_empty());
                assert_eq!(stderr, ["compiler selection: unknown compiler dependency\n"]);
                assert_eq!(summary.lookups, 1);
                if enabled {
                    assert_eq!(summary.attempts, [expected]);
                } else {
                    assert!(summary.attempts.is_empty());
                }
                assert_eq!(summary.text, if enabled && !write_fails {
                    format!("previous summary\n{expected}")
                } else {
                    "previous summary\n".into()
                });
            }

            let selection = serde_json::json!({
                "plan": {"kind":"compiler","targets":{"A":{"key":"A"},"B":{"key":"B"}},"mathlib":"m"},
                "graph":{"A":["B"],"B":["A"]},"seeds":{"owners":{},"rows":{}},
                "cold":["A","B"],"basis":[],"foundation":[]
            });
            let failed = crate::compiler_schedule::runtime::scheduled(
                selection, &serde_json::json!({"A":{}, "B":{}}), 1,
            ).unwrap_err();
            assert_eq!(failed.to_string(), "cyclic compiler schedule");
            assert_eq!(
                render(diagnostic(failed.as_ref()).unwrap()),
                "\n\n    Compiler graph: cycle \"A\" -> \"B\" -> \"A\"\n",
            );

            let mut summary = ObservedSummary {
                enabled: true, write_fails: false, lookups: 0,
                attempts: Vec::new(), text: String::new(),
            };
            let error = std::io::Error::other("original failure");
            let original: Box<dyn Error> = Box::new(error);
            let untagged = attach::<()>(Err(original), None).unwrap_err();
            assert!(untagged.is::<std::io::Error>());
            append_diagnostic(&mut summary, diagnostic(untagged.as_ref()));
            assert_eq!(summary.lookups, 0);
            assert!(summary.attempts.is_empty());

            let edge = || GraphDiagnostic::MissingEdge { importer: "A".into(), dependency: "B".into() };
            assert_eq!(attach(Ok(7), Some(edge())).unwrap(), 7);
            let early = with_diagnostic(Box::new(std::io::Error::other("first failure")), edge());
            assert_eq!(early.to_string(), "first failure");
            assert!(early.source().unwrap().is::<std::io::Error>());
            assert_eq!(diagnostic(early.as_ref()), Some(&edge()));

            let directory = env::temp_dir().join(format!("compiler-summary-{}", uuid::Uuid::new_v4()));
            std::fs::create_dir(&directory).unwrap();
            let path = directory.join("summary");
            std::fs::write(&path, b"existing summary\n").unwrap();
            NativeSummary.append(path.clone().into_os_string(), expected);
            NativeSummary.append(directory.clone().into_os_string(), expected);
            assert_eq!(
                std::fs::read(&path).unwrap(),
                [b"existing summary\n".as_slice(), expected.as_bytes()].concat(),
            );
            std::fs::remove_file(path).unwrap();
            std::fs::remove_dir(directory).unwrap();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 816875333fd8c1036c27ff1ca808ad1d8ab0c0ac2c10e8118b9fa155850f24e0 Forward each typed invocation to its native handler and bind OS paths, standard streams and ExitCode.
fn invoke(command: Invocation<'_, OsString>) -> ExitCode {
    use Invocation::*;
    match command {
        Pin => compiler_pin::runtime::run(),
        Assignment(args) => assigned_units::runtime::assignment_command(args),
        Generation(args) => module_promotion::checkpoint_sdk::runtime::generation_command(args),
        PackShard(args) => module_promotion::runtime::pack_shard_command(args),
        PackUnit(args, publish) => module_promotion::runtime::pack_unit_command(args, publish),
        RestoreMembers(args) => module_promotion::runtime::restore_command(args),
        Fetch(args) => module_promotion::runtime::fetch_command(args),
        Inventory(files, request, destination) => {
            module_promotion::runtime::inventory_command(files, request, destination)
        }
        Lane(args) => compiler_pending::runtime::lane_command(args),
        Worker(args) => compiler_pending::runtime::worker_command(args),
        Scope(path) => compiler_pending::runtime::scope_command(path),
        ScheduleCheck(path) => compiler_pending::runtime::schedule_command(path),
        Ready(path) => compiler_ready::runtime::run(path),
        Dispatch(args) => compiler_dispatch::runtime::run(args),
        Artifact(path, extra) => compiler_jobs::runtime::artifact_command(
            path, extra.map(OsString::as_os_str),
        ),
        Jobs(path, verb) => compiler_jobs::runtime::run(path, verb),
        ComposeMatrix(plan, output) => compiler_matrix::runtime::build(plan, output),
        SelectMatrix(plan, matrix, selection) => compiler_matrix::runtime::run(plan, matrix, selection),
        Batch(args) => compiler_pending::runtime::batch_command(args),
        CheckReceipts(path, receipts, assignment) => compiler_receipts::runtime::check_command(
            path, receipts, assignment.map(OsString::as_os_str),
        ),
        Results(path, batch) => compiler_receipts::runtime::results_command(path, batch),
        Pending(args) => compiler_pending::runtime::run(args),
        Receipts(path) => module_promotion::runtime::receipt_command(path),
        Discover(path) => legacy_discovery::runtime::run(path),
        LegacyReceipt(descriptor, payload) => legacy_receipt::runtime::run(descriptor, payload),
        LegacyKeys(args) => legacy_keys::runtime::run(args),
        SourceKeys(args) => compiler_keys::runtime::run(args),
        Graph(args) => source_graph::runtime::run(args),
        ArtifactFacets(args) => artifact_facets::run(args),
        UtilityInputs(path) => utility_inputs::runtime::run(path),
        UtilityWorkspace(args) => utility_workspace::runtime::run(args),
        SelectReports => report_selection::runtime::run(),
        ReportKeys(path, scope) => compiler_keys::runtime::report(path, scope),
        ReportCheckout(path) => compiler_keys::runtime::checkout(path),
        Shards(path, report) => shard_plan::runtime::run(path, report),
        Schedule(path) => compiler_schedule::runtime::run(path),
        Recover(path) => compiler_recovery::runtime::run(path),
        Publish(path, plan) => compiler_writer::runtime::run(path, plan),
        Workers(path, read) => compiler_workers::runtime::run(path, read),
        SelectInputs(path) => compiler_selection::runtime::run(path),
        LegacyInputs(path) => compiler_legacy::runtime::run(path),
        Archive(path) => compiler_archive::runtime::run(path),
        Imports(path) => compiler_imports::runtime::run(path),
        Groups(path) => compiler_layout::runtime::run(path),
        ReportPlan(path) => report_matrix::runtime::run(path),
        ObservePlan(path) => report_matrix::runtime::observe(path),
        PublishPlan(path) => report_matrix::runtime::publish(path),
        PlanReports => report_matrix::runtime::job(),
        ModulePlan => compiler_checkout::runtime::plan_action(),
        Publication(action) => publication_action::runtime::job(action),
        LocalBatch(args) => dispatch_action::runtime::local_batch(args),
        Coordinate(op) => dispatch_action::runtime::job(op),
        PlanCompiler => compiler_checkout::runtime::job(),
        RecoverReceipts(args) => module_promotion::runtime::recover(args),
        Baseline(args) => module_promotion::runtime::read_baseline(args),
        Published(args, restore) => module_promotion::runtime::select_published(args, restore),
        ShardRecovery(args) => module_shard::runtime::run(args),
        ReportPair(path) => module_promotion::runtime::read_report_pair(path),
        Layout(path) => module_promotion::runtime::recover_layout(path),
        Replay => module_promotion::runtime::replay_compiler_plan(),
        Stage(args) => module_promotion::runtime::stage(args),
        ModuleIndex(args, reuse) => staged_compiler::runtime::module_index(args, reuse),
        Promote(args) => module_promotion::runtime::run(args),
        Module(args) => module_publication::runtime::run(args),
        Adopt(args) => ExitCode::from(finish_preparation(
            preparation_adopt::runtime::run(args),
            |adopted| adopted,
            |error| eprintln!("PR_CACHE_ERROR {error}"),
        )),
        Pack(args) => ExitCode::from(finish_preparation(
            preparation_pack::runtime::run(args),
            |()| true,
            |error| eprintln!("PR_CACHE_ERROR {error}"),
        )),
        Context(root, mode) => ExitCode::from(finish_preparation(
            pr_preparation::runtime::context(Path::new(root), mode),
            |record| {
                println!("{record}");
                true
            },
            |error| eprintln!("PR_CACHE_ERROR {error}"),
        )),
        ReportDigest(args) => staged_compiler::runtime::report_index_digest(args),
        Approved(requested, observed) => ExitCode::from(approval_exit(
            requested.as_encoded_bytes(), observed.as_encoded_bytes(),
        )),
        PackageSeed(args) => ExitCode::from(compiler_workers::finish(
            lake_seed::runtime::package(args),
            |()| (),
            |error| eprintln!("Lake seed packaging: {error}"),
        )),
        GeneratedProduct(args, restoring) => generated_product::runtime::run(args, restoring),
        RestoreSeed(args) => lake_seed::runtime::run(args),
        Custom(args, sequence, candidate) => custom_v4::runtime::run(args, sequence, candidate),
        Preflight(args, policy) => public_preflight::runtime::run(args, policy),
        Snapshot(args, sequence) => write_snapshot::runtime::run(args, sequence),
        ReleaseBase(args) => sparse_base::select_packaged(args),
        VerificationBase(args, sparse) => sparse_base::main(args, sparse),
        InstallSparse(args) => sparse_base::install_sparse(args),
        Marker(args) => sparse_base::check_marker(args),
        PrepareRelease(args) => sparse_base::prepare_release(args),
        PrepareSparse(args) => sparse_base::prepare_sparse(args),
        InstallBase(args) => sparse_base::install(args),
        ColdSupport(args) => cold_support::runtime::run(args),
        Catalog(args) => release_catalog::runtime::run(args),
        Staged(args) => staged_compiler::runtime::run(args),
        Checkpoint(args) => checkpoint::runtime::run(args),
        Probe(args) => ExitCode::from(finish_probe(
            probe_producer(&mut NativeProbe, args),
            |error| eprintln!("{error}"),
        )),
        Json(args) => ExitCode::from(finish_publication(
            run(&mut PublicationFiles, args),
            |value| println!("{value}"),
            |reason| eprintln!("{reason}"),
            |error| eprintln!("{error}"),
        )),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 65986c798a8ff1ee894513ec031d1b949c93fa541628b35e1ada4421ee84d9a0 Read the OS argument vector without argv[0] and pass the verified invocation to the native adapter.
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    invoke(invocation::<Value, PublicationFiles>(&args))
}

#[cfg(test)]
mod tests {
    use super::*;

    const REV: &str = "0123456789abcdef0123456789abcdef01234567";
    const TAG: &[u8] = b"lean-modules-0123456789abcdef0123456789abcdef01234567";

    fn routed(args: &[OsString]) -> Invocation<'_, OsString> {
        invocation::<Value, PublicationFiles>(args)
    }

    #[test]
    fn archive_routes_keep_four_files_separate_from_request_and_destination() {
        use Invocation::*;
        let mut args = ["select-compiler-archive", "plan", "receipts", "owner", "archive",
            "request", "destination"].map(OsString::from);
        assert!(matches!(routed(&args[..6]), Inventory(files, Some(r), None)
            if files == &args[1..5] && r == "request"));
        assert!(matches!(routed(&args), Json(all) if all == args));
        for (verb, restore) in [("stage-compiler-archive", false), ("restore-compiler-archive", true)] {
            args[0] = verb.into();
            assert!(matches!(routed(&args), Inventory(files, Some(r), Some((d, flag)))
                if files == &args[1..5] && r == "request" && d == "destination" && flag == restore));
            assert!(matches!(routed(&args[..6]), Json(all) if all == &args[..6]));
        }
        args[0] = "compiler-archive-inventory".into();
        assert!(matches!(routed(&args), Inventory(files, None, None) if files == &args[1..]));
        args[0] = "publish-compiler-unit".into();
        assert!(matches!(routed(&args), PackUnit(files, true) if files == &args[1..]));
        args[0] = "measure-compiler-shards".into();
        assert!(matches!(routed(&args), PackShard(all) if all == args));
    }

    #[test]
    fn receipt_routes_preserve_assignment_order_and_dispatch_arity() {
        use Invocation::*;
        let args = ["compiler-restore-inputs", "plan", "assignment", "receipts"].map(OsString::from);
        assert!(matches!(routed(&args), CheckReceipts(p, r, Some(a))
            if p == "plan" && r == "receipts" && a == "assignment"));
        let args = ["check-compiler-receipts", "plan", "receipts"].map(OsString::from);
        assert!(matches!(routed(&args), CheckReceipts(p, r, None) if p == "plan" && r == "receipts"));
        let args = ["encode-compiler-dispatch", "plan", "output"].map(OsString::from);
        assert!(matches!(routed(&args), Dispatch(all) if all == args));
        assert!(matches!(routed(&args[..2]), Json(all) if all == &args[..2]));
        let args = ["compiler-result-artifact", "file", "archive"].map(OsString::from);
        assert!(matches!(routed(&args[..2]), Artifact(p, None) if p == "file"));
        assert!(matches!(routed(&args), Artifact(p, Some(a)) if p == "file" && a == "archive"));
        let args = ["compiler-job-results", "input"].map(OsString::from);
        assert!(matches!(routed(&args), Jobs(p, cmd) if p == "input" && cmd == "compiler-job-results"));
    }

    #[test]
    fn plans_distinguish_selection_report_scope_and_publication_modes() {
        use Invocation::*;
        let mut args = ["select-compiler-inputs", "data", "extra"].map(OsString::from);
        assert!(matches!(routed(&args[..2]), SelectInputs(path) if path == "data"));
        assert!(matches!(routed(&args), Json(all) if all == args));
        args[0] = "select-legacy-compiler-inputs".into();
        assert!(matches!(routed(&args[..2]), LegacyInputs(path) if path == "data"));
        for (verb, plan) in [("publish-compiler-plan", true), ("publish-compiler-catalog", false)] {
            args[0] = verb.into();
            assert!(matches!(routed(&args[..2]), Publish(p, b) if p == "data" && b == plan));
        }
        for (verb, scope) in [("project-report-targets", false), ("report-target-scope", true)] {
            args[0] = verb.into();
            assert!(matches!(routed(&args[..2]), ReportKeys(p, b) if p == "data" && b == scope));
        }
        args[0] = "recover-compiler-groups".into();
        assert!(matches!(routed(&args[..2]), Groups(path) if path == "data"));
    }

    #[test]
    fn publication_jobs_require_a_single_verb_and_preserve_index_modes() {
        use Invocation::*;
        use dispatch_action::Operation;
        use publication_action::Action;
        let mut args = ["module-stage", "extra"].map(OsString::from);
        assert!(matches!(routed(&args[..1]), Publication(Action::Stage)));
        assert!(matches!(routed(&args), Json(_)));
        args[0] = "module-promote".into();
        assert!(matches!(routed(&args[..1]), Publication(Action::Promote)));
        args[0] = "compiler-coordinate-prepare".into();
        assert!(matches!(routed(&args[..1]), Coordinate(Operation::Prepare)));
        args[0] = "compiler-coordinate".into();
        assert!(matches!(routed(&args[..1]), Coordinate(Operation::Coordinate)));
        assert!(matches!(routed(&args), Json(_)));
        args[0] = "compiler-coordinate-local".into();
        assert!(matches!(routed(&args[..1]), Coordinate(Operation::Local)));
        assert!(matches!(routed(&args), Json(_)));
        args[0] = "compiler-assigned".into();
        assert!(matches!(routed(&args[..1]), Coordinate(Operation::Assigned)));
        let local = ["compiler-coordinate-batch", "units", "plan", "order", "receipts", "result"]
            .map(OsString::from);
        assert!(matches!(routed(&local[..1]), LocalBatch(paths) if paths.is_empty()));
        assert!(matches!(routed(&local), LocalBatch(paths) if paths == &local[1..]));
        assert!(matches!(routed(&local[..5]), Json(_)));
        for (verb, reuse) in [("reuse-module-index", true), ("assemble-module-index", false)] {
            args[0] = verb.into();
            assert!(matches!(routed(&args), ModuleIndex(input, flag)
                if input == &args[1..] && flag == reuse));
        }
        args[0] = "module-result".into();
        assert!(matches!(routed(&args), Module(all) if all == args));
    }

    #[test]
    fn preparation_keeps_candidate_and_sequence_independent() {
        use Invocation::*;
        for (verb, seq, candidate) in [
            ("publish-candidate-v4", false, true),
            ("--candidate-v4-sequence", true, true),
            ("publish-custom-v4", false, false),
            ("--custom-v4-sequence", true, false),
        ] {
            let args = [verb, "input"].map(OsString::from);
            assert!(matches!(routed(&args), Custom(input, s, c)
                if input == &args[1..] && s == seq && c == candidate));
        }
        let args = ["preparation-context", "root", "mode"].map(OsString::from);
        assert!(matches!(routed(&args), Context(root, mode) if root == "root" && mode == "mode"));
        assert!(matches!(routed(&args[..2]), Json(_)));
        let args = ["--verification-write-sequence", "input"].map(OsString::from);
        assert!(matches!(routed(&args), Snapshot(input, true) if input == &args[1..]));
    }

    #[test]
    fn restore_and_fallback_preserve_raw_arguments_and_checkpoint_verb() {
        use Invocation::*;
        use std::os::unix::ffi::OsStringExt;
        let raw = OsString::from_vec(vec![b'x', 0xff]);
        let mut args = [OsString::from("select-sparse-verification"), raw.clone()];
        assert!(matches!(routed(&args), VerificationBase([p], true) if p == &raw));
        args[0] = "select-verification-base".into();
        assert!(matches!(routed(&args), VerificationBase([p], false) if p == &raw));
        args[0] = "checkpoint-restore".into();
        assert!(matches!(routed(&args), Checkpoint(all) if all == args));
        args[0] = "probe-producer".into();
        assert!(matches!(routed(&args), Probe([p]) if p == &raw));
        for verb in [raw, "checkout".into(), "pin-compiler".into(), "unknown".into()] {
            args[0] = verb;
            assert!(matches!(routed(&args), Json(all) if all == args));
        }
        assert!(matches!(routed(&[]), Json([])));
    }

    #[test]
    fn command_exits_distinguish_silent_decline_errors_and_probe_status() {
        let mut errors = Vec::new();
        for (adopted, code) in [(false, 2), (true, 0)] {
            assert_eq!(finish_preparation(Ok(adopted), |v| v, |e| errors.push(e)), code);
        }
        assert!(errors.is_empty());
        assert_eq!(finish_preparation(Err("bad input"), |(): ()| panic!(), |e| errors.push(e)), 2);
        assert_eq!(finish_probe(Ok(2), |e| errors.push(e)), 2);
        assert_eq!(finish_probe(Ok(0), |e| errors.push(e)), 0);
        assert_eq!(finish_probe(Err("io"), |e| errors.push(e)), 1);
        assert_eq!(errors, ["bad input", "io"]);
        assert_eq!(approval_exit(REV.as_bytes(), REV.as_bytes()), 0);
        assert_eq!(approval_exit(REV.as_bytes(), &[b'0'; 40]), 1);
        assert_eq!(approval_exit(&[b'A'; 40], &[b'A'; 40]), 1);
        graph_summary::runtime::assert_failure_summary_contract();
    }

    fn published(kind: &str, assets: Value) -> ReleaseRequest<Value> {
        let suffix = if kind == "report" { "-report" } else { "" };
        let version = format!("lean-modules-{REV}{suffix}");
        serde_json::from_value(json!({
            "kind":kind, "source":REV, "version":version,
            "release":{"tag_name":version, "draft":false, "prerelease":false, "assets":assets},
            "reference":{"ref":format!("refs/tags/{version}"), "object":{"type":"commit", "sha":REV}}
        }))
        .unwrap()
    }

    #[test]
    fn release_rejects_mismatched_identity_before_asset_errors() {
        for change in 0..7 {
            let mut request = published("compiler", json!([{}]));
            match change {
                0 => request.kind = Kind::Report,
                1 => request.release.tag_name.push('x'),
                2 => request.release.draft = true,
                3 => request.release.prerelease = true,
                4 => request.reference.name = request.version.clone(),
                5 => request.reference.object.kind = "tag".into(),
                _ => request.reference.object.sha.push('0'),
            }
            assert!(matches!(release(request), Err(Failure::Refused(e))
                if e.to_string() == "release does not identify the published source"));
        }
    }

    #[test]
    fn release_stops_at_the_first_invalid_or_duplicate_asset_name() {
        for (rows, reason) in [
            (
                json!([{"name":"β"},{"name":"β"},{}]),
                "duplicate release asset",
            ),
            (
                json!([{"name":1},{"name":"x"},{"name":"x"}]),
                "missing or invalid name",
            ),
            (json!([{}]), "missing or invalid name"),
        ] {
            assert!(
                matches!(release(published("compiler", rows)), Err(Failure::Refused(e))
                if e.to_string() == reason)
            );
        }
    }

    #[test]
    fn release_requires_the_matching_index_and_only_compilers_need_a_plan() {
        let index = json!({"name":"index.json", "label":"verified-compiler-index"});
        let report = json!({"name":"index.json", "label":"verified-report-index"});
        for (kind, rows) in [
            ("compiler", json!([])),
            ("report", json!([index])),
            ("compiler", json!([report])),
            ("compiler", json!([{"name":"index.json", "label":false}])),
        ] {
            assert!(
                matches!(release(published(kind, rows)), Err(Failure::Unsupported(s))
                if s == "promotion requires the rolling publication reader")
            );
        }
        assert!(
            matches!(release(published("compiler", json!([index]))), Err(Failure::Unsupported(s))
            if s == "publication does not supply a compiler DAG")
        );
        let plan = json!({"name":"compiler-plan-v2.json"});
        let other = json!({"name":"分片", "id":19});
        let rows = release(published("compiler", json!([index, plan, other])))
            .ok()
            .unwrap();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows["分片"], other);
        assert_eq!(rows["index.json"], index);
        assert_eq!(rows["compiler-plan-v2.json"], plan);
        let mut named = published("compiler", json!([index, plan]));
        named.version.push_str("-workspace-comparison");
        named.release.tag_name = named.version.clone();
        named.reference.name = format!("refs/tags/{}", named.version);
        assert_eq!(release(named).ok().unwrap()["compiler-plan-v2.json"], plan);
        let rows = release(published("report", json!([report]))).ok().unwrap();
        assert_eq!(rows["index.json"], report);
    }

    #[test]
    fn compiler_fields_preserve_header_bytes_and_missing_field_diagnostics() {
        let header = Header {
            schema: "lean-module-shards-v1".into(),
            kind: "compiler".into(),
            source: REV.into(),
            version: "版本".into(),
            mathlib: "rev/linux-arm64".into(),
        };
        let facts = header.facts();
        assert_eq!(facts.schema, b"lean-module-shards-v1");
        assert_eq!(facts.kind, b"compiler");
        assert_eq!(facts.source, REV.as_bytes());
        assert_eq!(facts.version, "版本".as_bytes());
        assert_eq!(facts.mathlib, b"rev/linux-arm64");
        let row = json!({"shard":false, "key":" α "});
        assert_eq!(string(&row, "key").ok(), Some(" α "));
        for field in ["shard", "sha256"] {
            assert!(matches!(string(&row, field), Err(Failure::Refused(e))
                if e.to_string() == format!("missing or invalid {field}")));
        }
    }

    fn snapshot() -> Checkout {
        Checkout {
            source: REV.into(),
            environment: (
                "lean".into(),
                vec!["no-packages/linux-arm64".into()],
                "elan".into(),
            ),
            input: Input {
                source: "src/A.lean".into(),
                compiler_input: "hash".into(),
            },
        }
    }

    fn module_plan() -> Plan<Value> {
        serde_json::from_value(json!({
            "schema":"lean-module-shards-v1", "kind":"compiler", "version":format!("lean-modules-{REV}"),
            "mathlib":"no-packages", "source":REV,
            "targets":{"A":{"key":"hash", "deps":[]}},
            "compiler_dag":{
                "environment":snapshot().environment,
                "modules":{"A":["trureturing","src/A.lean",".",[],false,[],false]}
            }
        }))
        .unwrap()
    }

    #[test]
    fn ordinary_module_requires_both_entries_and_an_empty_dependency_array() {
        let mut plan = module_plan();
        let graph = plan.targets.remove("A").unwrap();
        assert!(ordinary_module(&plan, "A", "src/A.lean").is_none());
        plan.targets.insert("A".into(), graph);
        let row = plan.compiler_dag.modules.remove("A").unwrap();
        plan.compiler_dag.modules.insert("a".into(), row.clone());
        assert!(ordinary_module(&plan, "A", "src/A.lean").is_none());
        plan.compiler_dag.modules.insert("A".into(), row);
        for graph in [
            json!({}),
            json!({"deps":null}),
            json!({"deps":{}}),
            json!({"deps":["B"]}),
        ] {
            plan.targets.insert("A".into(), graph);
            assert!(ordinary_module(&plan, "A", "src/A.lean").is_none());
        }
    }

    #[test]
    fn ordinary_module_checks_all_seven_slots_and_returns_the_original_graph() {
        let mut plan = module_plan();
        let graph = ordinary_module(&plan, "A", "src/A.lean").unwrap();
        assert!(std::ptr::eq(graph, &plan.targets["A"]));
        let original = plan.compiler_dag.modules["A"].clone();
        for (slot, value) in [
            (0, json!("other")),
            (1, json!("src/a.lean")),
            (2, json!("./")),
            (3, json!(["extra"])),
            (4, json!(true)),
            (5, json!(["shared"])),
            (6, json!(true)),
            (6, json!(0)),
        ] {
            let mut changed = original.clone();
            changed[slot] = value;
            plan.compiler_dag.modules.insert("A".into(), changed);
            assert!(
                ordinary_module(&plan, "A", "src/A.lean").is_none(),
                "slot {slot}"
            );
        }
        let mut short = original.clone();
        short.as_array_mut().unwrap().pop();
        let mut long = original;
        long.as_array_mut().unwrap().push(json!(false));
        for malformed in [short, long] {
            plan.compiler_dag.modules.insert("A".into(), malformed);
            assert!(ordinary_module(&plan, "A", "src/A.lean").is_none());
        }
    }

    #[test]
    fn compiler_checks_identity_before_module_fallback_and_index_lookup() {
        let run = |plan| {
            let request = CompilerRequest {
                module: "A".into(),
                version: format!("lean-modules-{REV}"),
                checkout: snapshot(),
                assets: BTreeMap::new(),
            };
            let index = Index {
                header: module_plan().header,
                targets: BTreeMap::new(),
                shards: BTreeMap::new(),
            };
            compiler(request, index, plan)
        };
        let mut invalid = module_plan();
        invalid.header.kind = "report".into();
        invalid.compiler_dag.modules.clear();
        assert!(matches!(run(invalid), Err(Failure::Refused(e))
            if e.to_string() == "compiler publication identity mismatch"));
        let mut extra = module_plan();
        extra.compiler_dag.modules.get_mut("A").unwrap()[4] = json!(true);
        assert!(matches!(run(extra), Err(Failure::Unsupported(s))
            if s == "module has dependency or backend obligations"));
        assert!(matches!(run(module_plan()), Err(Failure::Refused(e))
            if e.to_string() == "compiler inputs do not match the published plan"));
    }

    fn compiler_case() -> (CompilerRequest<Value>, Index<Value>, Plan<Value>) {
        let plan = module_plan();
        let request = CompilerRequest {
            module: "A".into(),
            version: plan.header.version.clone(),
            checkout: snapshot(),
            assets: BTreeMap::from([("part.tgz".into(), json!({"name":"part.tgz","id":13}))]),
        };
        let index = Index {
            header: module_plan().header,
            targets: BTreeMap::from([("A".into(), json!({"key":"hash","shard":"group"}))]),
            shards: BTreeMap::from([(
                "group".into(),
                json!({
                    "asset":"part.tgz", "version":request.version, "sha256":"digest", "bytes":42
                }),
            )]),
        };
        (request, index, plan)
    }

    fn refused_with(result: Result<Value>, expected: &str) {
        assert!(matches!(result, Err(Failure::Refused(e)) if e.to_string() == expected));
    }

    const EXPECTED_PROBE: &[u8] =
        b"LEAN_PRODUCER_FAILED expected lean-utility-input, ensure-cache, with-cache-reader or with-cache-writer";

    struct ProbeScript {
        status: Option<i32>,
        message: Vec<u8>,
        missing: &'static str,
        errors: Vec<&'static str>,
        calls: Vec<String>,
        output: Vec<u8>,
    }

    impl ProbeScript {
        fn ready() -> Self {
            Self {
                status: Some(2),
                message: EXPECTED_PROBE.to_vec(),
                missing: "",
                errors: vec![],
                calls: vec![],
                output: vec![],
            }
        }

        fn directory() -> std::path::PathBuf {
            use std::os::unix::ffi::OsStringExt;
            OsString::from_vec(b"/physical/probe \xff".to_vec()).into()
        }

        fn step(&mut self, name: &'static str) -> io::Result<()> {
            self.calls.push(name.into());
            if self.errors.contains(&name) {
                return Err(io::Error::other(name));
            }
            Ok(())
        }

        fn probe(&mut self) -> io::Result<u8> {
            probe_producer(self, &["relative bundle".into()])
        }
    }

    impl ProducerProbe for ProbeScript {
        type Arg = OsString;
        type Path = std::path::PathBuf;
        type Error = io::Error;
        type Reader = u8;
        type Writer = u8;
        type Child = u8;
        type Sink = u8;

        fn empty(arg: &OsString) -> bool {
            NativeProbe::empty(arg)
        }

        fn is_dir(&mut self, arg: &OsString) -> bool {
            assert_eq!(arg, "relative bundle");
            self.calls.push("directory".into());
            self.missing != "directory"
        }

        fn canonicalize(&mut self, arg: &OsString) -> io::Result<Self::Path> {
            assert_eq!(arg, "relative bundle");
            self.step("resolve")?;
            Ok(Self::directory())
        }

        fn join(path: &Self::Path, name: &str) -> Self::Path {
            NativeProbe::join(path, name)
        }

        fn is_file(&mut self, path: &Self::Path) -> bool {
            assert_eq!(path.parent(), Some(Self::directory().as_path()));
            let name = path.file_name().unwrap().to_str().unwrap();
            self.calls.push(name.into());
            self.missing != name
        }

        fn bytes(path: &Self::Path) -> &[u8] {
            NativeProbe::bytes(path)
        }

        fn pipe(&mut self) -> io::Result<(u8, u8)> {
            self.step("pipe")?;
            Ok((1, 2))
        }

        fn duplicate(&mut self, writer: &u8) -> io::Result<u8> {
            assert_eq!(*writer, 2);
            self.step("clone")?;
            Ok(3)
        }

        fn spawn(&mut self, program: &str, dll: &Self::Path, out: u8, err: u8) -> io::Result<u8> {
            assert_eq!(program, "dotnet");
            assert_eq!(dll, &Self::directory().join("StrataLint.Lean.dll"));
            assert_eq!((out, err), (3, 2));
            self.step("spawn")?;
            Ok(4)
        }

        fn read(&mut self, reader: &mut u8) -> io::Result<Vec<u8>> {
            assert_eq!(*reader, 1);
            self.step("read")?;
            Ok(self.message.clone())
        }

        fn wait(&mut self, child: u8) -> io::Result<Option<i32>> {
            assert_eq!(child, 4);
            self.step("wait")?;
            Ok(self.status)
        }

        fn log(&mut self, text: &str) {
            self.calls.push(text.into());
        }

        fn stdout(&mut self) -> u8 {
            self.calls.push("lock".into());
            0
        }

        fn write(&mut self, sink: &mut u8, data: &[u8]) -> io::Result<()> {
            *sink += 1;
            self.step(if *sink == 1 { "path" } else { "newline" })?;
            self.output.extend_from_slice(data);
            Ok(())
        }
    }

    #[test]
    fn producer_probe_checks_arguments_then_canonical_files_in_order() {
        for args in [vec![], vec!["".into()], vec!["a".into(), "b".into()]] {
            let mut io = ProbeScript::ready();
            assert_eq!(probe_producer(&mut io, &args).unwrap(), 2);
            assert_eq!(io.calls, ["judge-lean-producer: BUNDLE_DIRECTORY is required"]);
        }
        let checks = [
            "directory", "resolve", "StrataLint.Lean.dll", "StrataLint.Lean.deps.json",
            "StrataLint.Lean.runtimeconfig.json",
        ];
        for i in [0, 2, 3, 4] {
            let mut io = ProbeScript::ready();
            io.missing = checks[i];
            assert_eq!(io.probe().unwrap(), 0);
            let mut expected = checks[..=i].to_vec();
            expected.push(if i == 0 {
                "JUDGE_LEAN_PRODUCER fallback reason=bundle-absent"
            } else {
                "JUDGE_LEAN_PRODUCER fallback reason=bundle-incomplete"
            });
            assert_eq!(io.calls, expected);
            assert!(io.output.is_empty());
        }
    }

    #[test]
    fn producer_probe_requires_exact_status_and_message_and_only_strips_lf() {
        for (status, extra) in [
            (Some(0), ""), (None, ""), (Some(2), "\r\n"), (Some(2), " \n"), (Some(2), "\nextra"),
        ] {
            let mut io = ProbeScript::ready();
            io.status = status;
            io.message.extend_from_slice(extra.as_bytes());
            assert_eq!(io.probe().unwrap(), 0);
            assert_eq!(io.calls[5..], [
                "pipe", "clone", "spawn", "read", "wait",
                "JUDGE_LEAN_PRODUCER fallback reason=bundle-not-runnable",
            ]);
            assert!(io.output.is_empty());
        }
        let mut io = ProbeScript::ready();
        io.message.extend_from_slice(b"\n\n\n");
        assert_eq!(io.probe().unwrap(), 0);
        assert_eq!(io.calls[10], "JUDGE_LEAN_PRODUCER reused");
        let mut io = ProbeScript::ready();
        io.errors.push("spawn");
        assert_eq!(io.probe().unwrap(), 0);
        assert_eq!(io.calls[5..], [
            "pipe", "clone", "spawn", "JUDGE_LEAN_PRODUCER fallback reason=bundle-not-runnable",
        ]);
        assert!(io.output.is_empty());
    }

    #[test]
    fn producer_probe_waits_after_read_failure_and_prefers_wait_errors() {
        for failure in ["resolve", "pipe", "clone"] {
            let mut io = ProbeScript::ready();
            io.errors.push(failure);
            assert_eq!(io.probe().unwrap_err().to_string(), failure);
            assert_eq!(io.calls.last().unwrap(), failure);
        }
        for (errors, first) in [
            (vec!["read"], "read"), (vec!["wait"], "wait"), (vec!["read", "wait"], "wait"),
        ] {
            let mut io = ProbeScript::ready();
            io.errors = errors;
            assert_eq!(io.probe().unwrap_err().to_string(), first);
            assert_eq!(io.calls[5..], ["pipe", "clone", "spawn", "read", "wait"]);
            assert!(io.output.is_empty());
        }
    }

    #[test]
    fn producer_probe_writes_the_raw_canonical_path_and_stops_on_output_error() {
        let path = b"/physical/probe \xff/StrataLint.Lean.dll";
        for failure in ["path", "newline", ""] {
            let mut io = ProbeScript::ready();
            io.errors.push(failure);
            let result = io.probe();
            let mut expected = vec!["JUDGE_LEAN_PRODUCER reused", "lock", "path"];
            if failure != "path" {
                expected.push("newline");
            }
            assert_eq!(io.calls[10..], expected);
            if failure.is_empty() {
                assert_eq!(result.unwrap(), 0);
                assert_eq!(io.output, [path.as_slice(), b"\n"].concat());
            } else {
                assert_eq!(result.unwrap_err().to_string(), failure);
                if failure == "path" {
                    assert!(io.output.is_empty());
                } else {
                    assert_eq!(io.output, path);
                }
            }
        }
    }

    #[derive(Default)]
    struct PublicationScript {
        calls: Vec<&'static str>,
        fail: &'static str,
        missing_index: bool,
    }

    impl PublicationScript {
        fn step(&mut self, name: &'static str) -> Result<()> {
            self.calls.push(name);
            if name == self.fail {
                return Err(name.into());
            }
            Ok(())
        }
    }

    impl PublicationCli<Value> for PublicationScript {
        type Arg = OsString;

        fn text(arg: &OsString) -> Option<&str> {
            PublicationFiles::text(arg)
        }

        fn platform(&mut self) -> Result<Platform> {
            self.step("platform")?;
            Ok(platform("Linux", "arm"))
        }

        fn recheck_request(&mut self) -> Result<Recheck> {
            self.step("original")?;
            Ok(Recheck {
                original: snapshot(),
                platform: platform("Linux", "arm"),
            })
        }

        fn release_request(&mut self) -> Result<ReleaseRequest<Value>> {
            self.step("release")?;
            let mut assets = vec![];
            if !self.missing_index {
                assets.push(json!({"name":"index.json","label":"verified-report-index","id":5}));
            }
            Ok(published("report", Value::Array(assets)))
        }

        fn compiler_request(&mut self) -> Result<CompilerRequest<Value>> {
            self.step("request")?;
            Ok(compiler_case().0)
        }

        fn index(&mut self, path: &OsString) -> Result<Index<Value>> {
            assert_eq!(path, "inputs/i");
            self.step("index")?;
            Ok(compiler_case().1)
        }

        fn plan(&mut self, path: &OsString) -> Result<Plan<Value>> {
            assert_eq!(path, "inputs/p");
            self.step("plan")?;
            Ok(module_plan())
        }

        fn checkout(
            &mut self,
            root: &OsString,
            version: &str,
            module: &OsString,
            admission: &OsString,
            p: Platform,
        ) -> Result<Checkout> {
            assert_eq!(root, "src");
            assert_eq!(module, "A");
            assert_eq!(admission, "bin/a");
            assert_eq!(version, "版本");
            assert_eq!(p.system, "Linux");
            self.step("checkout")?;
            Ok(snapshot())
        }

        fn environment(&mut self, root: &OsString, p: Platform) -> Result<Environment> {
            assert_eq!(root, "src");
            assert_eq!(p.machine, "arm");
            self.step("environment")?;
            Ok(snapshot().environment)
        }

        fn recheck(
            &mut self,
            root: &OsString,
            module: &OsString,
            admission: &OsString,
            q: Recheck,
        ) -> Result<()> {
            assert_eq!(root, "src");
            assert_eq!(module, "A");
            assert_eq!(admission, "bin/a");
            assert_eq!(q.original.source, REV);
            assert_eq!(q.platform.machine, "arm");
            self.step("recheck")
        }

        fn encode_checkout(v: Checkout) -> Result<Value> {
            PublicationFiles::encode_checkout(v)
        }

        fn encode_environment(v: Environment) -> Result<Value> {
            PublicationFiles::encode_environment(v)
        }

        fn encode_assets(v: Assets<Value>) -> Result<Value> {
            PublicationFiles::encode_assets(v)
        }

        fn null() -> Value {
            PublicationFiles::null()
        }
    }

    #[test]
    fn publication_cli_rejects_bad_arity_and_version_before_reading_any_input() {
        let mut cli = PublicationScript::default();
        for (name, arity) in [("checkout", 5), ("environment", 2), ("recheck", 4),
            ("release", 1), ("compiler", 3), ("compiler ", 0)] {
            for n in 1..=6 {
                if n != arity {
                    refused_with(run(&mut cli, &vec![OsString::from(name); n]), PUBLICATION_USAGE);
                }
            }
        }
        refused_with(run(&mut cli, &[]), PUBLICATION_USAGE);
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            let mut argv = ["checkout", "src", "v", "A", "bin/a"].map(OsString::from);
            argv[2] = OsString::from_vec(vec![0xff]);
            refused_with(run(&mut cli, &argv), "invalid compiler version");
            argv.swap(0, 2);
            refused_with(run(&mut cli, &argv), PUBLICATION_USAGE);
        }
        assert!(cli.calls.is_empty());
    }

    #[test]
    fn publication_cli_preserves_checkout_environment_and_recheck_arguments() {
        let mut cli = PublicationScript::default();
        let checkout = ["checkout", "src", "版本", "A", "bin/a"].map(OsString::from);
        let env = ["environment", "src"].map(OsString::from);
        let check = ["recheck", "src", "A", "bin/a"].map(OsString::from);
        assert_eq!(run(&mut cli, &checkout).ok(), Some(json!(snapshot())));
        assert_eq!(run(&mut cli, &env).ok(), Some(json!(snapshot().environment)));
        assert_eq!(run(&mut cli, &check).ok(), Some(Value::Null));
        assert_eq!(cli.calls, ["platform", "checkout", "platform", "environment", "original", "recheck"]);
        cli.calls.clear();
        cli.fail = "platform";
        refused_with(run(&mut cli, &checkout), "platform");
        cli.fail = "recheck";
        refused_with(run(&mut cli, &check), "recheck");
        assert_eq!(cli.calls, ["platform", "original", "recheck"]);
    }

    #[test]
    fn publication_cli_distinguishes_release_fallback_from_input_failure() {
        let mut cli = PublicationScript::default();
        let args = ["release".into()];
        let index = json!({"name":"index.json","label":"verified-report-index","id":5});
        assert_eq!(run(&mut cli, &args).ok(), Some(json!({"index.json":index})));
        cli.missing_index = true;
        assert!(matches!(run(&mut cli, &args), Err(Failure::Unsupported(s)) if s == ROLLING_READER));
        cli.fail = "release";
        refused_with(run(&mut cli, &args), "release");
        assert_eq!(cli.calls, ["release"; 3]);
    }

    #[test]
    fn publication_cli_reads_request_index_and_plan_in_order_and_stops_on_error() {
        let args = ["compiler", "inputs/i", "inputs/p"].map(OsString::from);
        let steps = ["request", "index", "plan"];
        for (i, fail) in steps.into_iter().enumerate() {
            let mut cli = PublicationScript { fail, ..Default::default() };
            refused_with(run(&mut cli, &args), fail);
            assert_eq!(cli.calls, steps[..=i]);
        }
        let mut cli = PublicationScript::default();
        let reply = run(&mut cli, &args).ok().unwrap();
        assert_eq!(reply["asset"]["id"], 13);
        assert_eq!(reply["sha256"], "digest");
        assert_eq!(cli.calls, steps);
    }

    #[test]
    fn publication_input_refuses_open_errors_before_decoding() {
        let failed = decode_stream(Err::<(), _>("open"), |()| -> std::result::Result<(), _> {
            panic!("decoder called without a reader")
        });
        assert!(matches!(failed, Err(PublicationFailure::Refused("open"))));
        let denied = io::Error::new(io::ErrorKind::PermissionDenied, "index");
        let result = json_input::<Value>(Err::<&[u8], _>(denied));
        assert!(matches!(result, Err(Failure::Refused(e))
            if e.downcast_ref::<io::Error>().is_some_and(|e|
                e.kind() == io::ErrorKind::PermissionDenied && e.to_string() == "index")));
    }

    #[test]
    fn publication_input_requires_one_complete_json_value_and_keeps_serde_errors() {
        let input = br#"{"rows":[null,7]} "#;
        let decoded = json_input::<Value>(Ok(BufReader::new(input.as_slice())));
        assert!(matches!(decoded, Ok(v) if v == json!({"rows":[null,7]})));
        for bytes in ["", "{", "null true", "[] !"] {
            let expected = serde_json::from_reader::<_, Value>(bytes.as_bytes()).unwrap_err();
            let result = json_input::<Value>(Ok(bytes.as_bytes()));
            assert!(matches!(result, Err(Failure::Refused(e))
                if e.is::<serde_json::Error>() && e.to_string() == expected.to_string()));
        }
    }

    #[test]
    fn compiler_uses_the_first_partition_and_first_slash_before_matching_headers() {
        let parts = ["版本/linux/arm64".into(), "second/host".into()];
        assert_eq!(partition_revision(&parts), Some("版本".as_bytes()));
        assert_eq!(partition_revision(&["/".into()]), Some("".as_bytes()));
        for parts in [vec![], vec!["invalid".into(), "no-packages/host".into()]] {
            let (mut request, mut index, plan) = compiler_case();
            request.checkout.environment.1 = parts;
            index.header.source.clear();
            refused_with(
                compiler(request, index, plan),
                "invalid resolved mathlib revision",
            );
        }
        let (request, mut index, plan) = compiler_case();
        index.header.mathlib = "different".into();
        refused_with(
            compiler(request, index, plan),
            "compiler publication identity mismatch",
        );
    }

    #[test]
    fn compiler_requires_the_key_and_only_defaults_an_absent_compiler_input() {
        let (request, mut index, plan) = compiler_case();
        index.targets.insert(
            "A".into(),
            json!({"key":"old","compiler_input":"hash","shard":"group"}),
        );
        assert!(compiler(request, index, plan).is_ok());
        let (request, mut index, plan) = compiler_case();
        index
            .targets
            .insert("A".into(), json!({"compiler_input":"hash"}));
        refused_with(compiler(request, index, plan), "missing or invalid key");
        for value in [json!(null), json!(false), json!("old")] {
            let (request, mut index, plan) = compiler_case();
            index.targets.get_mut("A").unwrap()["compiler_input"] = value;
            refused_with(
                compiler(request, index, plan),
                "compiler inputs do not match the published plan",
            );
        }
        let (request, index, mut plan) = compiler_case();
        plan.compiler_dag.environment[2] = json!("other");
        refused_with(
            compiler(request, index, plan),
            "compiler inputs do not match the published plan",
        );
        let (request, index, mut plan) = compiler_case();
        plan.targets.get_mut("A").unwrap()["key"] = json!("stale");
        refused_with(
            compiler(request, index, plan),
            "compiler inputs do not match the published plan",
        );
    }

    #[test]
    fn compiler_distinguishes_missing_shards_from_separate_asset_owners() {
        let (request, mut index, plan) = compiler_case();
        index.shards.clear();
        refused_with(compiler(request, index, plan), "shard missing from index");
        for case in 0..3 {
            let (mut request, mut index, plan) = compiler_case();
            let shard = index.shards.get_mut("group").unwrap();
            match case {
                0 => {
                    request.assets.clear();
                    *shard = json!({"asset":"part.tgz"});
                }
                1 => shard["version"] = json!("other"),
                _ => request.assets.get_mut("part.tgz").unwrap()["name"] = json!("other"),
            }
            assert!(
                matches!(compiler(request, index, plan), Err(Failure::Unsupported(s))
                if s == "shard uses a separate publication owner")
            );
        }
        let (mut request, mut index, plan) = compiler_case();
        request.assets.insert("part.tgz".into(), json!({}));
        index.shards.get_mut("group").unwrap()["version"] = json!("other");
        refused_with(compiler(request, index, plan), "missing or invalid name");
    }

    #[test]
    fn compiler_preserves_the_selected_json_and_checks_digest_before_byte_count() {
        let (request, index, plan) = compiler_case();
        assert_eq!(
            compiler(request, index, plan).ok(),
            Some(json!({
                "asset":{"name":"part.tgz","id":13},"sha256":"digest","bytes":42,
                "plan":{"schema":"lean-module-shards-v1","kind":"compiler","source":REV,
                    "version":format!("lean-modules-{REV}"),"mathlib":"no-packages",
                    "compiler_dag":{"environment":snapshot().environment}}
            }))
        );
        let (request, mut index, plan) = compiler_case();
        index.shards.get_mut("group").unwrap()["bytes"] = Value::Null;
        assert_eq!(
            compiler(request, index, plan).ok().unwrap().get("bytes"),
            Some(&Value::Null)
        );
        for (remove_hash, reason) in [
            (true, "missing or invalid sha256"),
            (false, "missing shard byte count"),
        ] {
            let (request, mut index, plan) = compiler_case();
            let fields = index
                .shards
                .get_mut("group")
                .unwrap()
                .as_object_mut()
                .unwrap();
            fields.remove("bytes");
            if remove_hash {
                fields.remove("sha256");
            }
            refused_with(compiler(request, index, plan), reason);
        }
    }

    #[derive(Default)]
    struct Observations {
        fail: &'static str,
        change: &'static str,
        events: Vec<&'static str>,
    }

    impl Observations {
        fn record(&mut self, name: &'static str) -> CheckoutResult<(), &'static str> {
            self.events.push(name);
            if name == self.fail {
                return Err(PublicationFailure::Refused(name));
            }
            Ok(())
        }

        fn initial(&mut self) -> CheckoutResult<Checkout, &'static str> {
            initial_checkout(self, TAG, b"A.B_1", REV, platform("Linux", "arm64"))
        }

        fn recheck(&mut self) -> CheckoutResult<(), &'static str> {
            recheck_inputs(self, snapshot(), platform("Linux", "arm64"))
        }
    }

    impl CheckoutReader for Observations {
        type Error = &'static str;

        fn head(&mut self) -> CheckoutResult<String, Self::Error> {
            self.record("head")?;
            Ok(if self.change == "head" { "other" } else { REV }.into())
        }

        fn status(&mut self) -> CheckoutResult<String, Self::Error> {
            self.record("status")?;
            Ok(if self.change == "status" {
                " M A.lean"
            } else {
                ""
            }
            .into())
        }

        fn observe(&mut self, platform: Platform) -> CheckoutResult<Environment, Self::Error> {
            self.record("environment")?;
            assert_eq!(
                (platform.system.as_str(), platform.machine.as_str()),
                ("Linux", "arm64")
            );
            let mut env = snapshot().environment;
            if self.change == "environment" {
                env.2.push('!');
            }
            Ok(env)
        }

        fn encode(&mut self, env: &Environment) -> CheckoutResult<Vec<u8>, Self::Error> {
            let first = self.events.len() == 1;
            self.record(if first { "before" } else { "after" })?;
            assert_eq!(
                env.2,
                if !first && self.change == "environment" {
                    "elan!"
                } else {
                    "elan"
                }
            );
            Ok(serde_json::to_vec(env).unwrap())
        }

        fn admit(
            &mut self,
            env: &Environment,
            initial: bool,
        ) -> CheckoutResult<Input, Self::Error> {
            self.record(if initial { "initial" } else { "repeat" })?;
            assert_eq!(*env, snapshot().environment);
            let mut input = snapshot().input;
            match self.change {
                "source" => input.source.push('!'),
                "compiler_input" => input.compiler_input.push('!'),
                "unsupported" => {
                    return Err(PublicationFailure::Unsupported("leaf unavailable".into()));
                }
                _ => {}
            }
            Ok(input)
        }

        fn confirm(&mut self, source: &str) -> CheckoutResult<(), Self::Error> {
            assert_eq!(source, REV);
            self.record("confirm")
        }

        fn message(text: &'static str) -> Self::Error {
            text
        }
    }

    #[test]
    fn checkout_checks_tag_module_and_head_before_inspecting_the_worktree() {
        let reason = "requires the producing checkout and an addressed ordinary module";
        for (tag, module, rev) in [
            (&b"latest"[..], &b"A"[..], REV),
            (TAG, b"A..B", REV),
            (TAG, b"A.\xff", REV),
            (TAG, b"A", "0123456789abcdef0123456789abcdef01234568"),
        ] {
            let mut io = Observations::default();
            let out = initial_checkout(&mut io, tag, module, rev, platform("Linux", "arm64"));
            assert!(io.events.is_empty(), "unexpected reads for {module:?}: {:?}", io.events);
            assert!(matches!(out, Err(PublicationFailure::Unsupported(e)) if e == reason));
        }
        let mut io = Observations {
            change: "head",
            fail: "status",
            ..Default::default()
        };
        assert!(matches!(io.initial(), Err(PublicationFailure::Unsupported(e)) if e == reason));
        assert_eq!(io.events, ["head"]);
    }

    #[test]
    fn checkout_only_reads_initial_input_after_clean_status_and_environment() {
        let mut dirty = Observations {
            change: "status",
            ..Default::default()
        };
        assert!(
            matches!(dirty.initial(), Err(PublicationFailure::Unsupported(e))
            if e == "current compiler inputs differ from the checkout")
        );
        assert_eq!(dirty.events, ["head", "status"]);
        let expected = ["head", "status", "environment", "initial"];
        for (i, fail) in expected.into_iter().enumerate() {
            let mut io = Observations {
                fail,
                ..Default::default()
            };
            assert!(matches!(io.initial(), Err(PublicationFailure::Refused(e)) if e == fail));
            assert_eq!(io.events, expected[..=i]);
        }
        let mut io = Observations {
            change: "unsupported",
            ..Default::default()
        };
        assert!(
            matches!(io.initial(), Err(PublicationFailure::Unsupported(e)) if e == "leaf unavailable")
        );
        let mut io = Observations::default();
        let Ok(value) = io.initial() else {
            panic!("checkout failed")
        };
        assert_eq!(
            serde_json::to_value(value).unwrap(),
            serde_json::to_value(snapshot()).unwrap()
        );
        assert_eq!(io.events, expected);
    }

    #[test]
    fn recheck_compares_both_encodings_before_reading_the_leaf() {
        let expected = ["environment", "before", "after"];
        for (i, fail) in expected.into_iter().enumerate() {
            let mut io = Observations {
                fail,
                change: "environment",
                ..Default::default()
            };
            assert!(matches!(io.recheck(), Err(PublicationFailure::Refused(e)) if e == fail));
            assert_eq!(io.events, expected[..=i]);
        }
        let mut io = Observations {
            change: "environment",
            ..Default::default()
        };
        assert!(matches!(
            io.recheck(),
            Err(PublicationFailure::Refused(
                "checkout changed during compiler restore"
            ))
        ));
        assert_eq!(io.events, expected);
    }

    #[test]
    fn recheck_compares_source_and_compiler_input_before_the_final_git_check() {
        let expected = ["environment", "before", "after", "repeat", "confirm"];
        for change in ["source", "compiler_input"] {
            let mut io = Observations {
                change,
                fail: "confirm",
                ..Default::default()
            };
            assert!(matches!(
                io.recheck(),
                Err(PublicationFailure::Refused(
                    "compiler input changed during restore"
                ))
            ));
            assert_eq!(io.events, expected[..4]);
        }
        for fail in ["repeat", "confirm"] {
            let mut io = Observations {
                fail,
                ..Default::default()
            };
            assert!(matches!(io.recheck(), Err(PublicationFailure::Refused(e)) if e == fail));
            assert_eq!(io.events.last(), Some(&fail));
        }
        let mut io = Observations::default();
        assert!(io.recheck().is_ok());
        assert_eq!(io.events, expected);
    }

    #[derive(Default)]
    struct Settings {
        events: std::cell::RefCell<Vec<String>>,
        rows: Vec<(&'static str, Option<&'static str>)>,
        overridden: &'static str,
        fail: &'static str,
        invalid_elan: bool,
    }

    impl EnvironmentSource for Settings {
        type Error = &'static str;
        type Variable = Vec<u8>;
        type Lock = usize;

        fn variable(&self, name: &str) -> Vec<u8> {
            self.events.borrow_mut().push(name.to_owned());
            match name {
                "ELAN_TOOLCHAIN" if self.invalid_elan => vec![0xff],
                "ELAN_TOOLCHAIN" => b"custom".to_vec(),
                key if key == self.overridden => vec![0xff],
                _ => Vec::new(),
            }
        }

        fn bytes(v: &Vec<u8>) -> &[u8] {
            v
        }

        fn text(v: Vec<u8>) -> Option<String> {
            String::from_utf8(v).ok()
        }

        fn manifest(&self, name: &str) -> std::result::Result<(Vec<Package>, usize), Self::Error> {
            self.events.borrow_mut().push(name.to_owned());
            if self.fail == "manifest" {
                return Err("manifest");
            }
            Ok((
                self.rows
                    .iter()
                    .map(|&(name, rev)| Package {
                        name: name.into(),
                        rev: rev.map(String::from),
                    })
                    .collect(),
                self.rows.len(),
            ))
        }

        fn standalone(&self, count: &usize) -> std::result::Result<Option<String>, Self::Error> {
            assert_eq!(*count, self.rows.len());
            self.events.borrow_mut().push("standalone".into());
            if self.fail == "standalone" {
                return Err("standalone");
            }
            Ok(self.rows.is_empty().then(|| "no-packages".to_owned()))
        }

        fn toolchain(&self, name: &str) -> std::result::Result<String, Self::Error> {
            self.events.borrow_mut().push(name.to_owned());
            if self.fail == "toolchain" {
                return Err("toolchain");
            }
            Ok("lean".to_owned())
        }

        fn lower(s: &str) -> String {
            s.to_lowercase()
        }

        fn error(message: &'static str) -> Self::Error {
            message
        }
    }

    fn platform(system: &str, machine: &str) -> Platform {
        Platform {
            system: system.into(),
            machine: machine.into(),
        }
    }

    #[test]
    fn environment_preserves_partition_order_and_requires_unique_mathlib() {
        for (os, cpu, expected) in [
            ("Linux", "AArch64", vec!["darwin-arm64", "linux-arm64"]),
            ("Darwin", "ARM64", vec!["darwin-arm64", "linux-arm64"]),
            ("Windows", "AMD64", vec!["windows-x64"]),
            ("Darwin", "X86_64", vec!["darwin-x64"]),
            ("Other", "ARM64", vec!["other-arm64"]),
            ("Linux", "S390x", vec!["linux-s390x"]),
        ] {
            let parts = expected
                .iter()
                .map(|p| format!("no-packages/{p}"))
                .collect();
            assert_eq!(
                read_environment(&Settings::default(), platform(os, cpu)),
                Ok(("lean".into(), parts, "custom".into()))
            );
        }
        let rev = "0123456789abcdef0123456789abcdef01234567";
        let valid = ("mathlib", Some(rev));
        let run = |rows| {
            read_environment(
                &Settings {
                    rows,
                    ..Settings::default()
                },
                platform("Linux", "AMD64"),
            )
        };
        assert_eq!(
            run(vec![("other", None), valid]),
            Ok((
                "lean".into(),
                vec![format!("{rev}/linux-x64")],
                "custom".into()
            ))
        );
        for rows in [
            vec![("other", Some(rev))],
            vec![valid, valid],
            vec![("mathlib", None)],
            vec![("mathlib", Some("invalid"))],
        ] {
            assert_eq!(run(rows), Err("invalid resolved mathlib revision"));
        }
    }

    #[test]
    fn environment_rejects_overrides_before_manifest_and_stops_on_standalone_error() {
        let vars = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"];
        for overridden in vars {
            let io = Settings {
                overridden,
                fail: "manifest",
                ..Settings::default()
            };
            assert_eq!(
                read_environment(&io, platform("", "")),
                Err("overridden compiler environment")
            );
            assert_eq!(io.events.into_inner(), vars);
        }
        for fail in ["manifest", "standalone"] {
            let io = Settings {
                fail,
                ..Settings::default()
            };
            assert_eq!(read_environment(&io, platform("", "")), Err(fail));
            let mut expected = vars.to_vec();
            expected.push("lake-manifest.json");
            if fail == "standalone" {
                expected.push("standalone");
            }
            assert_eq!(io.events.into_inner(), expected);
        }
    }

    #[test]
    fn environment_reads_toolchain_before_rejecting_invalid_elan() {
        for (fail, expected) in [("toolchain", "toolchain"), ("", "invalid ELAN_TOOLCHAIN")] {
            let io = Settings {
                fail,
                invalid_elan: true,
                ..Settings::default()
            };
            assert_eq!(
                read_environment(&io, platform("Darwin", "arm64")),
                Err(expected)
            );
            assert_eq!(
                io.events.into_inner(),
                [
                    "LEAN_PATH",
                    "LEAN_SRC_PATH",
                    "LEAN_SYSROOT",
                    "LEAN_OPTS",
                    "lake-manifest.json",
                    "standalone",
                    "ELAN_TOOLCHAIN",
                    "lean-toolchain",
                ]
            );
        }
    }

    struct Script {
        start_error: bool,
        write_error: bool,
        reply: Option<LeafReply>,
        events: Vec<&'static str>,
    }

    impl Script {
        fn with_exit(code: Option<i32>) -> Self {
            Self {
                start_error: false,
                write_error: false,
                reply: Some(LeafReply {
                    code,
                    success: code == Some(0),
                    stdout: br#"{"source":"src/A.lean","compiler_input":"key"}"#.to_vec(),
                    stderr: b"  input rejected \xff\n".to_vec(),
                }),
                events: Vec::new(),
            }
        }
    }

    impl LeafReader for Script {
        type Child = u8;
        type Pipe = u8;
        type Error = Box<dyn Error>;
        type Value = Input;

        fn start(&mut self, verb: &str) -> std::result::Result<(u8, u8), Self::Error> {
            assert_eq!(verb, "leaf-input");
            self.events.push("start");
            if self.start_error {
                return Err("spawn failed".into());
            }
            Ok((1, 2))
        }

        fn write_close(&mut self, pipe: u8, bytes: &[u8]) -> std::result::Result<(), Self::Error> {
            assert_eq!(pipe, 2);
            assert_eq!(bytes, b"request");
            self.events.push("write and close");
            if self.write_error {
                return Err("write failed".into());
            }
            Ok(())
        }

        fn wait(&mut self, child: u8) -> std::result::Result<LeafReply, Self::Error> {
            assert_eq!(child, 1);
            self.events.push("wait");
            self.reply.take().ok_or_else(|| "wait failed".into())
        }

        fn diagnostic(bytes: &[u8]) -> String {
            Admission::diagnostic(bytes)
        }

        fn error(prefix: &str, bytes: &[u8]) -> Self::Error {
            Admission::error(prefix, bytes)
        }

        fn decode(bytes: &[u8]) -> std::result::Result<Input, Self::Error> {
            Admission::decode(bytes)
        }
    }

    #[test]
    fn leaf_exit_two_only_requests_fallback_on_the_initial_read() {
        for (initial, code, fallback) in [
            (true, Some(2), true),
            (false, Some(2), false),
            (true, Some(1), false),
            (true, None, false),
        ] {
            let mut io = Script::with_exit(code);
            io.write_error = true;
            let result = read_leaf(&mut io, b"request", initial);
            assert_eq!(io.events, ["start", "write and close", "wait"]);
            match result {
                Err(Failure::Unsupported(reason)) if fallback => {
                    assert_eq!(reason, "input rejected \u{fffd}");
                }
                Err(Failure::Refused(error)) if !fallback => {
                    assert_eq!(error.to_string(), "compiler input: input rejected \u{fffd}");
                }
                _ => panic!("incorrect fallback for initial={initial}, code={code:?}"),
            }
        }
    }

    #[test]
    fn leaf_wait_and_status_precede_write_errors_and_decoding() {
        for fault in ["start", "wait", "write", "decode", "ok"] {
            let mut io = Script::with_exit(Some(0));
            io.start_error = fault == "start";
            io.write_error = matches!(fault, "wait" | "write");
            if fault == "wait" {
                io.reply = None;
            } else if fault != "ok" {
                io.reply.as_mut().unwrap().stdout.clear();
            }
            let result = read_leaf(&mut io, b"request", false);
            if fault == "start" {
                assert_eq!(io.events, ["start"]);
            } else {
                assert_eq!(io.events, ["start", "write and close", "wait"]);
            }
            match (fault, result) {
                ("ok", Ok(v)) => assert_eq!(
                    (v.source.as_str(), v.compiler_input.as_str()),
                    ("src/A.lean", "key")
                ),
                ("decode", Err(Failure::Refused(e))) => assert!(e.is::<serde_json::Error>()),
                ("start", Err(Failure::Refused(e))) => assert_eq!(e.to_string(), "spawn failed"),
                ("wait", Err(Failure::Refused(e))) => assert_eq!(e.to_string(), "wait failed"),
                ("write", Err(Failure::Refused(e))) => assert_eq!(e.to_string(), "write failed"),
                _ => panic!("wrong leaf result for {fault}"),
            }
        }
    }

    #[test]
    fn only_an_unsupported_publication_requests_the_rolling_reader() {
        use std::cell::RefCell;
        let text = "same message — 未支持";
        let error = io::Error::new(io::ErrorKind::InvalidData, text);
        for (result, code, stream, expected) in [
            (Ok("result"), 0, "stdout", "result"),
            (unsupported(text), 2, "unsupported", text),
            (Err(Failure::from(error)), 1, "refused", text),
        ] {
            let events = RefCell::new(Vec::new());
            let actual = finish_publication(
                result,
                |value| events.borrow_mut().push(("stdout", value.to_owned())),
                |reason| events.borrow_mut().push(("unsupported", reason)),
                |error| {
                    let source = error.downcast_ref::<io::Error>().unwrap();
                    assert_eq!(source.kind(), io::ErrorKind::InvalidData);
                    events.borrow_mut().push(("refused", source.to_string()));
                },
            );
            assert_eq!(actual, code);
            assert_eq!(events.into_inner(), [(stream, expected.to_owned())]);
        }
    }

    #[test]
    fn git_failure_uses_stderr_before_decoding_stdout() {
        for kind in ["spawn", "status", "utf8", "clean"] {
            let result = git_result(
                &["status", "--porcelain=v1"],
                |program, locks, directory| {
                    assert_eq!(
                        (program, locks, directory),
                        ("git", "--no-optional-locks", "-C")
                    );
                    match kind {
                        "spawn" => Err(io::Error::other("not started").into()),
                        "status" => Ok((false, vec![0xff], b"  failed \xfe\n".to_vec())),
                        "utf8" => Ok((true, vec![0xff], b"ignored".to_vec())),
                        _ => Ok((true, b"  \n".to_vec(), b"ignored".to_vec())),
                    }
                },
            );
            match (kind, result) {
                ("spawn", Err(Failure::Refused(e))) => assert!(e.is::<io::Error>()),
                ("status", Err(Failure::Refused(e))) => {
                    assert_eq!(e.to_string(), "git status: failed \u{fffd}");
                }
                ("utf8", Err(Failure::Refused(e))) => assert!(e.is::<std::string::FromUtf8Error>()),
                ("clean", Ok(status)) => assert!(status.is_empty()),
                _ => panic!("unexpected Git outcome for {kind}"),
            }
        }
    }

    #[test]
    fn checkout_recheck_reads_status_before_refusing_a_changed_head() {
        use std::cell::RefCell;
        for (head_fails, expected) in [(true, "head error"), (false, "status error")] {
            let calls = RefCell::new(Vec::new());
            let result = recheck_checkout(
                Path::new("fixture-checkout"),
                "original",
                |_, cmd, _| match cmd {
                    ["rev-parse", "--verify", "HEAD"] => {
                        calls.borrow_mut().push("head");
                        if head_fails {
                            Err("head error".into())
                        } else {
                            Ok("changed".to_owned())
                        }
                    }
                    ["status", "--porcelain=v1", "--untracked-files=all", "--"] => {
                        calls.borrow_mut().push("status");
                        Err("status error".into())
                    }
                    _ => panic!("unexpected command"),
                },
            );
            let Err(Failure::Refused(error)) = result else {
                panic!("expected the first Git error");
            };
            assert_eq!(error.to_string(), expected);
            let events = if head_fails {
                vec!["head"]
            } else {
                vec!["head", "status"]
            };
            assert_eq!(calls.into_inner(), events);
        }
    }

    #[test]
    fn final_checkout_check_refuses_changed_report_selection() {
        let root = Path::new("fixture-checkout");
        let original = "0123456789abcdef0123456789abcdef01234567";
        for (head, status, clean) in [
            (original, "", true),
            (original, " M lean-report-inputs.json", false),
            (original, "?? lean-report-inputs.json", false),
            ("abcdef0123456789abcdef0123456789abcdef01", "", false),
        ] {
            let result = recheck_checkout(root, original, |directory, command, paths| {
                assert_eq!(directory, root);
                match command {
                    ["rev-parse", "--verify", "HEAD"] => {
                        assert!(paths.is_empty());
                        Ok(head.to_owned())
                    }
                    ["status", "--porcelain=v1", "--untracked-files=all", "--"] => {
                        assert_eq!(paths, INPUT_PATHS);
                        assert!(paths.contains(&"lean-report-inputs.json"));
                        Ok(status.to_owned())
                    }
                    _ => panic!("unexpected Git command: {command:?}"),
                }
            });
            if clean {
                assert!(result.is_ok());
            } else {
                match result {
                    Err(Failure::Refused(error)) => {
                        assert_eq!(
                            error.to_string(),
                            "checkout changed during compiler restore"
                        );
                    }
                    _ => panic!("a changed checkout must fail without compatibility fallback"),
                }
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod generated_product_tests {
    use super::*;

    #[test]
    fn generated_product_publisher_stages_two_declared_files() {
        let fixture = std::env::temp_dir().join(format!("generated-products-{}", uuid::Uuid::new_v4()));
        let product = fixture.join("product");
        let output = fixture.join("stage");
        let request = fixture.join("request.json");
        fs::create_dir_all(product.join("lib")).unwrap();
        fs::create_dir(product.join("native")).unwrap();
        fs::write(product.join("lib/interface.bin"), b"translated declaration").unwrap();
        fs::write(product.join("native/module.o"), b"generated object").unwrap();
        fs::write(&request, br#"{
            "source":"0123456789abcdef0123456789abcdef01234567",
            "input_sha256":"4141414141414141414141414141414141414141414141414141414141414141",
            "files":["lib/interface.bin","native/module.o"]
        }"#).unwrap();
        let args = [
            OsString::from("stage-generated-product"),
            request.into_os_string(),
            product.into_os_string(),
            output.clone().into_os_string(),
        ];
        let status = invoke(invocation::<Value, PublicationFiles>(&args));
        let receipt = fs::read(output.join("receipt.json"));
        let payload = output.join("payload.tar.gz").is_file();
        fs::remove_dir_all(fixture).unwrap();

        assert_eq!(status, ExitCode::SUCCESS);
        assert!(payload);
        let receipt: Value = serde_json::from_slice(&receipt.unwrap()).unwrap();
        assert_eq!(receipt["files"][0]["path"], "lib/interface.bin");
        assert_eq!(receipt["files"][0]["bytes"], 22);
        assert_eq!(receipt["files"][1]["path"], "native/module.o");
        assert_eq!(receipt["files"][1]["bytes"], 16);
    }
}
