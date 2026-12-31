//! Local producer and exact reader of Lake's artifact mappings.
use std::collections::HashMap;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{multiset::Multiset, std_specs::hash::hash_map_inv};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    Build,
    CheckStage,
    Stage,
    WriteReceipt,
    CheckTargets,
    Unstage,
    Replay,
    Compare,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    Stage,
    Restore,
}

// Both tables are decoded from ordered maps, with one entry per path.
type DigestTable = Vec<(String, String)>;

struct Mapping {
    head: Option<String>,
    rows: Vec<String>,
}

enum Observation {
    Command(Option<i32>),
    StageRows(Mapping),
    Written,
    Receipt {
        requested: Vec<String>,
        recorded: Vec<String>,
        expected: DigestTable,
        observed: DigestTable,
        staged: Mapping,
    },
    Replay {
        expected: Mapping,
        observed: Mapping,
    },
    Error(String),
}

#[cfg(verus_keep_ghost)]
verus! {

broadcast use {
    vstd::laws_eq::group_laws_eq,
    vstd::map::group_map_lemmas,
    vstd::multiset::group_multiset_axioms,
    vstd::seq_lib::group_to_multiset_ensures,
    vstd::std_specs::hash::group_hash_axioms,
};

spec fn name_byte(c: u8) -> bool {
    65 <= c <= 90 || 97 <= c <= 122 || 48 <= c <= 57 ||
        c == 95 || c == 45 || c == 39 || c == 46
}

spec fn ready(mapping: &Mapping) -> bool {
    mapping.head is Some && mapping.rows@.len() > 0
}

spec fn outputs_match(expected: &Mapping, observed: &Mapping) -> bool {
    ready(expected) && ready(observed)
        && expected.head.deep_view() == observed.head.deep_view()
        && expected.rows.deep_view().to_multiset() == observed.rows.deep_view().to_multiset()
}

spec fn incremented_rows(map: Map<Seq<char>, usize>, input: Seq<Seq<char>>) -> bool {
    forall|row: Seq<char>| tally(map, row) == #[trigger] input.to_multiset().count(row)
}

spec fn tally(map: Map<Seq<char>, usize>, row: Seq<char>) -> nat {
    if map.contains_key(row) { map[row] as nat } else { 0 }
}

spec fn command_exit(step: Step, raw: Option<i32>) -> u8 {
    if raw == Some(0i32) { 0 } else if step is Replay && raw == Some(3i32) { 3 } else { 1 }
}

spec fn observation_exit(step: Step, observed: &Observation) -> u8 {
    match (step, observed) {
        (Step::Build | Step::Stage | Step::Unstage | Step::Replay, Observation::Command(raw))
            => command_exit(step, *raw),
        (Step::CheckStage, Observation::StageRows(mapping)) => if ready(mapping) { 0 } else { 1 },
        (Step::WriteReceipt, Observation::Written) => 0,
        (Step::CheckTargets, Observation::Receipt { requested, recorded, expected, observed, staged })
            => if requested.deep_view() == recorded.deep_view()
                && expected.deep_view() == observed.deep_view() && ready(staged) { 0 } else { 1 },
        (Step::Compare, Observation::Replay { expected, observed })
            => if outputs_match(expected, observed) { 0 } else { 3 },
        _ => 1,
    }
}

trait Process {
    spec fn readings(&self) -> Seq<(Step, Observation)>;

    fn observe(&mut self, step: Step) -> (observed: Observation)
        ensures final(self).readings() == old(self).readings().push((step, observed));

    fn report(&mut self, message: &str)
        ensures final(self).readings() == old(self).readings();
}

spec fn history<P: Process>(p: &P) -> Seq<(Step, u8)> {
    p.readings().map_values(|item: (Step, Observation)| (item.0, observation_exit(item.0, &item.1)))
}

spec fn continue_with(history: Seq<(Step, u8)>, code: u8, step: Step, out: u8)
    -> Seq<(Step, u8)>
{
    if code == 0 { history.push((step, out)) } else { history }
}

spec fn staged_steps(history: Seq<(Step, u8)>, build: u8, checked: u8, staged: u8, code: u8)
    -> Seq<(Step, u8)>
{
    let history = history.push((Step::Build, build));
    if build != 0 { history } else {
        let history = history.push((Step::CheckStage, checked));
        if checked != 0 { history } else {
            continue_with(history.push((Step::Stage, staged)), staged, Step::WriteReceipt, code)
        }
    }
}

spec fn restored_steps(history: Seq<(Step, u8)>, checked: u8, imported: u8, replay: u8, code: u8)
    -> Seq<(Step, u8)>
{
    let history = history.push((Step::CheckTargets, checked));
    if checked != 0 { history } else {
        let history = history.push((Step::Unstage, imported));
        if imported != 0 { history } else {
            continue_with(history.push((Step::Replay, replay)), replay, Step::Compare, code)
        }
    }
}

spec fn stage_result(prior: Seq<(Step, u8)>, next: Seq<(Step, u8)>, code: u8) -> bool {
    exists |build: u8, checked: u8, staged: u8|
        next == #[trigger] staged_steps(prior, build, checked, staged, code) &&
        (build != 0 ==> code == build) &&
        (build == 0 && checked != 0 ==> code == checked) &&
        (build == 0 && checked == 0 && staged != 0 ==> code == staged)
}

spec fn restore_result(prior: Seq<(Step, u8)>, next: Seq<(Step, u8)>, code: u8) -> bool {
    exists |checked: u8, imported: u8, replay: u8|
        next == #[trigger] restored_steps(prior, checked, imported, replay, code) &&
        (checked != 0 ==> code == checked) &&
        (checked == 0 && imported != 0 ==> code == imported) &&
        (checked == 0 && imported == 0 && replay != 0 ==> code == replay)
}

}

#[cfg(not(verus_keep_ghost))]
trait Process {
    fn observe(&mut self, step: Step) -> Observation;
    fn report(&mut self, message: &str);
}

/// Names are interpreted by Lake as package, target, or module names.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (name@.len() > 0 && name@[0] != 45 &&
    forall|i: int| 0 <= i < name@.len() ==> name_byte(#[trigger] name@[i]))))]
fn plain_name(name: &[u8]) -> bool {
    if name.is_empty() || name[0] == b'-' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= name.len(),
            forall|j: int| 0 <= j < i ==> name_byte(#[trigger] name@[j]),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let c = name[i];
        if !(b'A' <= c && c <= b'Z'
            || b'a' <= c && c <= b'z'
            || b'0' <= c && c <= b'9'
            || c == b'_'
            || c == b'-'
            || c == b'\''
            || c == b'.')
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == if module {
    facet@ == "olean"@ || facet@ == "o"@ || facet@ == "c.o"@ || facet@ == "bc.o"@
        || facet@ == "dynlib"@
} else {
    facet@ == "static"@ || facet@ == "shared"@ || facet@ == "exe"@
}))]
fn supported_facet(module: bool, facet: &str) -> bool {
    if module {
        facet == "olean" || facet == "o" || facet == "c.o" || facet == "bc.o"
            || facet == "dynlib"
    } else {
        facet == "static" || facet == "shared" || facet == "exe"
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == ready(mapping)))]
fn has_mappings(mapping: &Mapping) -> bool {
    mapping.head.is_some() && !mapping.rows.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash_map_inv(map),
    ensures out as nat == tally(map.deep_view(), row@),
))]
fn row_count(map: &HashMap<String, usize>, row: &String) -> usize {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(vstd::laws_eq::obeys_deep_eq);
        assert(vstd::laws_eq::obeys_deep_eq::<String>());
    }
    match map.get(row) {
        Some(count) => *count,
        None => 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(map => ensures
    hash_map_inv(&map), incremented_rows(map.deep_view(), rows.deep_view()),
))]
fn count_rows(rows: &[String]) -> HashMap<String, usize> {
    let mut map = HashMap::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(vstd::std_specs::hash::hash_map_deep_view_impl);
        assert(map.deep_view() == Map::<Seq<char>, usize>::empty());
        let prefix = rows.deep_view().take(0);
        assert(prefix == Seq::<Seq<char>>::empty());
        assert(prefix.to_multiset() == Multiset::empty());
        assert(incremented_rows(map.deep_view(), prefix));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(), hash_map_inv(&map),
            incremented_rows(map.deep_view(), rows.deep_view().take(i as int)),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let row = &rows[i];
        let count = row_count(&map, row);
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal(vstd::laws_eq::obeys_deep_eq);
            assert(vstd::laws_eq::obeys_deep_eq::<String>());
            assert(rows.deep_view().take(i as int).to_multiset().len() == i);
            assert(count as nat == rows.deep_view().take(i as int).to_multiset().count(row@));
            vstd::multiset::axiom_count_le_len(rows.deep_view().take(i as int).to_multiset(), row@);
            assert(count <= i);
            assert(rows.deep_view().take(i as int).push(row@) == rows.deep_view().take(i + 1));
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = map.deep_view(); }
        map.insert(row.clone(), count + 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix = rows.deep_view().take(i as int);
            let next = rows.deep_view().take(i + 1);
            assert(map.deep_view() == before.insert(row@, (count + 1) as usize));
            assert(next.to_multiset() == prefix.to_multiset().insert(row@));
            assert forall|value: Seq<char>| tally(map.deep_view(), value)
                == #[trigger] next.to_multiset().count(value) by {
                    if value == row@ {
                        assert(tally(before, value) == count);
                    } else {
                        assert(tally(map.deep_view(), value) == tally(before, value));
                    }
                };
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows.deep_view().take(i as int) == rows.deep_view());
    }
    map
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires hash_map_inv(expected), hash_map_inv(observed),
    ensures ok == (forall|i:int| 0 <= i < rows.len() ==>
        tally(expected.deep_view(), (#[trigger] rows@[i])@) == tally(observed.deep_view(), rows@[i]@)),
))]
fn counts_match_for(
    rows: &[String],
    expected: &HashMap<String, usize>,
    observed: &HashMap<String, usize>,
) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(), hash_map_inv(expected), hash_map_inv(observed),
            forall|j:int| 0 <= j < i ==>
                tally(expected.deep_view(), (#[trigger] rows@[j])@) == tally(observed.deep_view(), rows@[j]@),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        if row_count(expected, &rows[i]) != row_count(observed, &rows[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected.deep_view().to_multiset() == observed.deep_view().to_multiset()),
))]
fn same_rows(expected: &[String], observed: &[String]) -> bool {
    let expected_counts = count_rows(expected);
    let observed_counts = count_rows(observed);
    let ok = counts_match_for(expected, &expected_counts, &observed_counts)
        && counts_match_for(observed, &expected_counts, &observed_counts);
    #[cfg(verus_keep_ghost)]
    proof! {
        let left = expected.deep_view();
        let right = observed.deep_view();
        if ok {
            vstd::assert_multisets_equal!(left.to_multiset(), right.to_multiset(), row => {
                if left.contains(row) {
                    let i = choose |i: int| 0 <= i < left.len() && left[i] == row;
                    assert(expected@[i]@ == row);
                } else if right.contains(row) {
                    let i = choose |i: int| 0 <= i < right.len() && right[i] == row;
                    assert(observed@[i]@ == row);
                }
            });
            assert(left.to_multiset() == right.to_multiset());
        } else if left.to_multiset() == right.to_multiset() {
            assert forall|row: Seq<char>| tally(expected_counts.deep_view(), row)
                == #[trigger] tally(observed_counts.deep_view(), row) by {
                    assert(left.to_multiset().count(row) == right.to_multiset().count(row));
                };
            assert(ok);
        }
    }
    ok
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == outputs_match(expected, observed)))]
fn same_outputs(expected: &Mapping, observed: &Mapping) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal(vstd::laws_eq::obeys_deep_eq);
    }
    has_mappings(expected)
        && has_mappings(observed)
        && expected.head == observed.head
        && same_rows(&expected.rows, &observed.rows)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==
    (requested.deep_view() == recorded.deep_view() && expected.deep_view() == observed.deep_view()),
))]
fn check_receipt(
    requested: &Vec<String>,
    recorded: &Vec<String>,
    expected: &DigestTable,
    observed: &DigestTable,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::std_specs::vec::lemma_vec_obeys_deep_eq;
        assert(vstd::laws_eq::obeys_deep_eq::<String>()) by {
            reveal(vstd::laws_eq::obeys_deep_eq);
        }
        assert(vstd::laws_eq::obeys_deep_eq::<(String, String)>());
        assert(vstd::laws_eq::obeys_deep_eq::<Vec<String>>());
        assert(vstd::laws_eq::obeys_deep_eq::<DigestTable>());
        reveal(vstd::laws_eq::obeys_deep_eq);
    }
    requested == recorded && expected == observed
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures code == observation_exit(step, observed)))]
fn decide(step: Step, observed: &Observation) -> u8 {
    match (step, observed) {
        (Step::Build | Step::Stage | Step::Unstage | Step::Replay, Observation::Command(raw)) => {
            exit_code(step, *raw)
        }
        (Step::CheckStage, Observation::StageRows(mapping)) if has_mappings(mapping) => 0,
        (Step::WriteReceipt, Observation::Written) => 0,
        (
            Step::CheckTargets,
            Observation::Receipt {
                requested,
                recorded,
                expected,
                observed,
                staged,
            },
        ) => {
            if check_receipt(requested, recorded, expected, observed) && has_mappings(staged) {
                0
            } else {
                1
            }
        }
        (Step::Compare, Observation::Replay { expected, observed }) => {
            if same_outputs(expected, observed) {
                0
            } else {
                3
            }
        }
        _ => 1,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    history(final(p)) == history(old(p)).push((step, code)),
    final(p).readings().len() == old(p).readings().len() + 1,
    final(p).readings().last().0 == step,
    code == observation_exit(step, &final(p).readings().last().1),
))]
fn execute_step<P: Process>(p: &mut P, step: Step) -> u8 {
    let observed = p.observe(step);
    let code = decide(step, &observed);
    if code != 0 {
        match &observed {
            Observation::Error(error) => p.report(error),
            Observation::StageRows(_) => p.report("Lake emitted no artifact mappings"),
            Observation::Receipt { .. } => {
                p.report("staging mappings, targets or payload differ from the receipt")
            }
            Observation::Replay { .. } => {
                p.report("replay outputs differ from the staged mappings")
            }
            Observation::Command(_) | Observation::Written => (),
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(history(p), history(old(p)).push((step, code)));
    }
    code
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures history(final(p)) == continue_with(history(old(p)), code, next, out),
        code != 0 ==> out == code,
))]
fn after<P: Process>(p: &mut P, code: u8, next: Step) -> u8 {
    if code == 0 {
        execute_step(p, next)
    } else {
        code
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    stage_result(history(old(p)), history(final(p)), code),
))]
fn stage<P: Process>(p: &mut P) -> u8 {
    let build = execute_step(p, Step::Build);
    let checked = after(p, build, Step::CheckStage);
    let staged = after(p, checked, Step::Stage);
    let code = after(p, staged, Step::WriteReceipt);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(history(p) == staged_steps(history(old(p)), build, checked, staged, code));
    }
    code
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    restore_result(history(old(p)), history(final(p)), code),
))]
fn restore<P: Process>(p: &mut P) -> u8 {
    let checked = execute_step(p, Step::CheckTargets);
    let imported = after(p, checked, Step::Unstage);
    let replay = after(p, imported, Step::Replay);
    let code = after(p, replay, Step::Compare);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(history(p) == restored_steps(history(old(p)), checked, imported, replay, code));
    }
    code
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (if target_count == 0 {
        Err(2u8)
    } else {
        match verb {
            Some(name) if name@ == "stage"@ => Ok(Mode::Stage),
            Some(name) if name@ == "restore"@ => Ok(Mode::Restore),
            _ => Err(2u8),
        }
    }),
))]
fn request_mode(verb: Option<&str>, target_count: usize) -> Result<Mode, u8> {
    if target_count == 0 {
        return Err(2);
    }
    match verb {
        Some(name) if name == "stage" => Ok(Mode::Stage),
        Some(name) if name == "restore" => Ok(Mode::Restore),
        _ => Err(2),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == (match first {
        Some(name) if name@ == "--file"@ =>
            if has_path { Ok(true) } else { Err(2u8) },
        _ => Ok(false),
    }),
))]
fn config_prefix(first: Option<&str>, has_path: bool) -> Result<bool, u8> {
    match first {
        Some(name) if name == "--file" => {
            if has_path { Ok(true) } else { Err(2) }
        }
        _ => Ok(false),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures match mode {
    Mode::Stage => stage_result(history(old(p)), history(final(p)), code),
    Mode::Restore => restore_result(history(old(p)), history(final(p)), code),
}))]
fn run_mode<P: Process>(mode: Mode, p: &mut P) -> u8 {
    match mode {
        Mode::Stage => stage(p),
        Mode::Restore => restore(p),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(flags => ensures
    if step is Replay {
        flags@.len() == 1 && flags@[0]@ == "--no-build"@
    } else {
        flags@.len() == 0
    },
))]
fn build_flags(step: Step) -> &'static [&'static str] {
    match step {
        Step::Replay => &["--no-build"],
        _ => &[],
    }
}

// Only the replay is eligible for Lake's missing or stale exit.
#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    code == command_exit(step, raw),
))]
fn exit_code(step: Step, raw: Option<i32>) -> u8 {
    match raw {
        Some(0) => 0,
        Some(3) if matches!(step, Step::Replay) => 3,
        _ => 1,
    }
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use serde::{Deserialize, Serialize};
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        ffi::OsString,
        fs, io,
        path::{Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    const MAPPING: &str = "outputs.jsonl";
    const RECEIPT: &str = "artifact-facets.json";
    const USAGE: &str =
        "compiler-artifact-facets [--file CONFIG] stage|restore PACKAGE SCRATCH STAGED TARGET:FACET...";

    #[derive(Serialize, Deserialize)]
    struct Receipt {
        targets: Vec<String>,
        sha256: BTreeMap<String, String>,
    }

    struct Workspace<'a> {
        package: &'a str,
        config: Option<PathBuf>,
        scratch: PathBuf,
        staged: PathBuf,
        targets: Vec<String>,
    }

    impl Process for Workspace<'_> {
        // verus-boundary 17506a7a907f35befb06717e790c2e1e4d80d5154113ac0b290002e63b9b148e Read raw files or run one external Lake command and return its observation.
        fn observe(&mut self, step: Step) -> Observation {
            read_step(self, step, |mut command| Ok(command.status()?.code()))
                .unwrap_or_else(|error| Observation::Error(error.to_string()))
        }

        // verus-boundary c18aaacd0300353f9d6f98a5d5d6276c89e534b1c857c8987b0c9447748755d9 Forward a diagnostic to standard error.
        fn report(&mut self, message: &str) {
            eprintln!("artifact facets: {message}");
        }
    }

    // verus-boundary fddd1d54a166a2aff54d4345a540a26da1c855ef58bbd9751534366e39b95b5e Select the external file or process operation and transcribe its result without accepting or rejecting the facet.
    fn read_step(
        workspace: &Workspace<'_>,
        step: Step,
        run_build: impl FnOnce(Command) -> io::Result<Option<i32>>,
    ) -> io::Result<Observation> {
        Ok(match step {
            Step::Build | Step::Replay => {
                Observation::Command(run_build(lake_build(workspace, step))?)
            }
            Step::CheckStage => {
                Observation::StageRows(read_mapping(&workspace.scratch.join(MAPPING))?)
            }
            Step::Stage => Observation::Command(stage_outputs(workspace)?.code()),
            Step::WriteReceipt => {
                write_receipt(workspace)?;
                Observation::Written
            }
            Step::CheckTargets => read_receipt(workspace)?,
            Step::Unstage => Observation::Command(
                lake(workspace)
                    .args(["cache", "unstage", "--wfail"])
                    .arg(&workspace.staged)
                    .arg(workspace.package)
                    .status()?
                    .code(),
            ),
            Step::Compare => Observation::Replay {
                expected: read_mapping(&workspace.staged.join(MAPPING))?,
                observed: read_mapping(&workspace.scratch.join(MAPPING))?,
            },
        })
    }

    // verus-boundary e14e99ff7486bfeb01fec99e0482b80b2d4bc9c651037bfb41098843b6f1b137 Configure the real Lake child with the selected descriptor, caller's private cache and closed stdin.
    fn lake(workspace: &Workspace<'_>) -> Command {
        let mut command = Command::new("lake");
        command.arg("--no-cache");
        if let Some(config) = &workspace.config {
            command.arg("--file").arg(config);
        }
        command
            .env("LAKE_CACHE_DIR", &workspace.scratch)
            .env("LAKE_ARTIFACT_CACHE", "true")
            .env("LAKE_RESTORE_ARTIFACTS", "true")
            .stdin(Stdio::null());
        command
    }

    // verus-boundary bbee10884f1eee84bfd83e611e97cd2e8ff2e2cc2e26c175235d989987fb1f9e Pass the verified step flags, package, mapping path and ordered targets to the Lake command.
    fn lake_build(workspace: &Workspace<'_>, step: Step) -> Command {
        let mut command = lake(workspace);
        command
            .args(build_flags(step))
            .args(["build", "--package", workspace.package, "-o"])
            .arg(workspace.scratch.join(MAPPING))
            .args(&workspace.targets);
        command
    }

    // verus-boundary 0f950644e3ba0bae0bd8be2ac897bde7aad0d41520e8a9ced704c94e0a6fab25 Reserve a staging directory and delegate copying the named native outputs to Lake.
    fn stage_outputs(workspace: &Workspace<'_>) -> io::Result<std::process::ExitStatus> {
        let mapping = workspace.scratch.join(MAPPING);
        fs::create_dir(&workspace.staged)?;
        lake(workspace)
            .args(["cache", "stage", "--wfail"])
            .arg(mapping)
            .arg(&workspace.staged)
            .status()
    }

    // verus-boundary 2298566ac596a760952467592de1acdb517042c85b094af8a67ad252696b1b85 Hash staged files and encode the receipt at the caller's fresh staging path.
    fn write_receipt(workspace: &Workspace<'_>) -> io::Result<()> {
        let receipt = Receipt {
            targets: workspace.targets.clone(),
            sha256: digests(&workspace.staged)?,
        };
        serde_json::to_writer(
            fs::File::create_new(workspace.staged.join(RECEIPT))?,
            &receipt,
        )?;
        Ok(())
    }

    // verus-boundary 337052d5bd126c3674bd420c35233da015ef8042d4c3252339cf34d9d915e8d4 Read the isolated Lake staging directory and hash the exact bytes of each regular staged file.
    fn digests(staged: &Path) -> io::Result<BTreeMap<String, String>> {
        let mut digests = BTreeMap::new();
        for entry in fs::read_dir(staged)? {
            let entry = entry?;
            if !entry.file_type()?.is_file() {
                return Err(io::Error::other("Lake staging contains a non-regular file"));
            }
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| io::Error::other("invalid Lake staging file name"))?;
            if name == RECEIPT {
                continue;
            }
            let mut hash = Sha256::new();
            io::copy(&mut fs::File::open(entry.path())?, &mut hash)?;
            digests.insert(name, format!("{:x}", hash.finalize()));
        }
        Ok(digests)
    }

    // verus-boundary f65c78315b0ccef0d18d95659d2b47d4e12122955a9356b520c92fd378134a0e Decode and enumerate both file digest tables in path order, and read the staged mapping lines.
    fn read_receipt(workspace: &Workspace<'_>) -> io::Result<Observation> {
        let observed = digests(&workspace.staged)?;
        let file = fs::File::open(workspace.staged.join(RECEIPT))?;
        let receipt: Receipt = serde_json::from_reader(file)?;
        Ok(Observation::Receipt {
            requested: workspace.targets.clone(),
            recorded: receipt.targets,
            expected: receipt.sha256.into_iter().collect(),
            observed: observed.into_iter().collect(),
            staged: read_mapping(&workspace.staged.join(MAPPING))?,
        })
    }

    // verus-boundary 6f7d04fd34ef775bd28f8c131724023327d254c90b5a9b85452251bd9eb4e706 Read the trusted Lake JSONL as UTF-8 lines. Preserve blank lines and duplicates. Lake supplies format validation.
    fn read_mapping(path: &Path) -> io::Result<Mapping> {
        let text = fs::read_to_string(path)?;
        let mut lines = text.lines();
        Ok(Mapping {
            head: lines.next().map(str::to_owned),
            rows: lines.map(str::to_owned).collect(),
        })
    }

    // verus-boundary 9dd32fed8561cdff5456bb299bbe4afb7e32b6083e07ee2c1c02e320e3f97fab Decode a UTF-8 Lake target into the module marker, name and explicit facet. Apply the verified allowlist and render Lake's package-qualified syntax.
    fn qualify(package: &str, selector: &OsString) -> Option<String> {
        let (target, facet) = selector.to_str()?.split_once(':')?;
        let module = target.starts_with('+');
        let name = target.strip_prefix('+').unwrap_or(target);
        if plain_name(name.as_bytes()) && supported_facet(module, facet) {
            Some(format!("@{package}/{target}:{facet}"))
        } else {
            None
        }
    }

    // verus-boundary 3e863a5c542b0a5c04354b1a5b62d4fb647dbfa24b98e56eec11c9602f3235e1 Decode OS arguments, reserve the caller's scratch directory and forward the verified request options and mode results.
    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let file = config_prefix(
            args.first().and_then(|arg| arg.to_str()),
            args.get(1).is_some_and(|path| !path.is_empty()),
        );
        let (config, args) = match file {
            Ok(true) => (Some(PathBuf::from(&args[1])), &args[2..]),
            Ok(false) => (None, args),
            Err(code) => {
                eprintln!("{USAGE}");
                return ExitCode::from(code);
            }
        };
        let [verb, package, scratch, staged, targets @ ..] = args else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        let Some(package) = package.to_str().filter(|p| plain_name(p.as_bytes())) else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        let Some(targets) = targets
            .iter()
            .map(|item| qualify(package, item))
            .collect::<Option<Vec<_>>>()
        else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        let mode = match request_mode(verb.to_str(), targets.len()) {
            Ok(mode) => mode,
            Err(code) => {
                eprintln!("{USAGE}");
                return ExitCode::from(code);
            }
        };
        let paths = std::path::absolute(scratch).and_then(|cache| {
            let stage = std::path::absolute(staged)?;
            fs::create_dir(&cache)?;
            Ok((cache, stage))
        });
        let (scratch, staged) = match paths {
            Ok(paths) => paths,
            Err(error) => {
                eprintln!("artifact facets: {error}");
                return ExitCode::from(1);
            }
        };
        let mut workspace = Workspace {
            package,
            config,
            scratch,
            staged,
            targets,
        };
        ExitCode::from(run_mode(mode, &mut workspace))
    }

    #[cfg(test)]
    mod artifact_facet_tests {
        use super::*;
        use std::collections::VecDeque;

        struct Fake(VecDeque<(Step, Observation)>);

        impl Process for Fake {
            fn observe(&mut self, actual: Step) -> Observation {
                let (expected, observed) = self.0.pop_front().expect("extra step");
                assert_eq!(actual, expected);
                observed
            }

            fn report(&mut self, _message: &str) {}
        }

        fn mapping(head: &str, rows: &[&str]) -> Mapping {
            Mapping {
                head: Some(head.into()),
                rows: rows.iter().map(|row| (*row).into()).collect(),
            }
        }

        fn receipt(recorded: &[&str], observed_hash: &str, rows: &[&str]) -> Observation {
            Observation::Receipt {
                requested: vec!["@pkg/Lib:shared".into(), "@pkg/exe:exe".into()],
                recorded: recorded.iter().map(|target| (*target).into()).collect(),
                expected: vec![
                    ("lib.so".into(), "first".into()),
                    ("outputs.jsonl".into(), "digest".into()),
                ],
                observed: vec![
                    ("lib.so".into(), observed_hash.into()),
                    ("outputs.jsonl".into(), "digest".into()),
                ],
                staged: mapping("schema", rows),
            }
        }

        #[test]
        fn facet_targets_and_restore_arguments() {
            for (verb, count, expected) in [
                (Some("stage"), 1, Ok(Mode::Stage)),
                (Some("restore"), 1, Ok(Mode::Restore)),
                (Some("stage"), 0, Err(2)),
                (Some("restore"), 0, Err(2)),
                (Some(""), 1, Err(2)),
                (Some("RESTORE"), 1, Err(2)),
                (Some("unknown"), 1, Err(2)),
                (None, 1, Err(2)),
            ] {
                assert_eq!(request_mode(verb, count), expected, "{verb:?}, {count}");
            }
            let package = "facet_fixture";
            let targets = [
                ("+Facet:olean", "@facet_fixture/+Facet:olean"),
                ("+Facet:o", "@facet_fixture/+Facet:o"),
                ("Facet:static", "@facet_fixture/Facet:static"),
                ("Facet:shared", "@facet_fixture/Facet:shared"),
                ("probe:exe", "@facet_fixture/probe:exe"),
            ];
            let mut qualified = Vec::new();
            for (selector, expected) in targets {
                let actual = qualify(package, &selector.into()).unwrap();
                assert_eq!(actual, expected);
                qualified.push(actual);
            }
            for selector in [
                "probe",
                "probe:olean",
                "--update:exe",
                "@other/probe:exe",
                "Facet/Other:o",
                "+Facet:shared",
                "Facet:shared:exe",
            ] {
                assert!(qualify(package, &selector.into()).is_none(), "{selector}");
            }
            let workspace = Workspace {
                package,
                config: None,
                scratch: "/private/test cache".into(),
                staged: "/private/test stage".into(),
                targets: qualified,
            };
            for (step, flag) in [(Step::Build, None), (Step::Replay, Some("--no-build"))] {
                let observation = read_step(&workspace, step, |command| {
                    assert_eq!(command.get_program(), "lake");
                    let observed: Vec<_> = command.get_args().collect();
                    let mut expected = vec!["--no-cache"];
                    expected.extend(flag);
                    expected.extend([
                        "build",
                        "--package",
                        package,
                        "-o",
                        "/private/test cache/outputs.jsonl",
                        "@facet_fixture/+Facet:olean",
                        "@facet_fixture/+Facet:o",
                        "@facet_fixture/Facet:static",
                        "@facet_fixture/Facet:shared",
                        "@facet_fixture/probe:exe",
                    ]);
                    assert_eq!(observed, expected, "{step:?}");
                    assert_eq!(
                        command.get_envs().collect::<Vec<_>>(),
                        [
                            ("LAKE_ARTIFACT_CACHE".as_ref(), Some("true".as_ref())),
                            (
                                "LAKE_CACHE_DIR".as_ref(),
                                Some("/private/test cache".as_ref())
                            ),
                            ("LAKE_RESTORE_ARTIFACTS".as_ref(), Some("true".as_ref())),
                        ]
                    );
                    Ok(Some(0))
                })
                .unwrap();
                assert!(matches!(observation, Observation::Command(Some(0))));
            }
        }

        #[test]
        fn explicit_configuration_is_passed_to_every_lake_invocation() {
            assert_eq!(config_prefix(None, false), Ok(false));
            assert_eq!(config_prefix(Some("stage"), true), Ok(false));
            assert_eq!(config_prefix(Some("--file"), false), Err(2));
            assert_eq!(config_prefix(Some("--file"), true), Ok(true));
            assert_eq!(run(&["--file".into()]), ExitCode::from(2));
            assert_eq!(run(&["--file".into(), "".into()]), ExitCode::from(2));
            let workspace = Workspace {
                package: "facet_fixture",
                config: Some("/private/alternate package.toml".into()),
                scratch: "/private/cache".into(),
                staged: "/private/stage".into(),
                targets: vec!["@facet_fixture/probe:exe".into()],
            };
            let configuration = ["--no-cache", "--file", "/private/alternate package.toml"];
            for command in [
                lake(&workspace),
                lake_build(&workspace, Step::Build),
                lake_build(&workspace, Step::Replay),
            ] {
                assert_eq!(command.get_program(), "lake");
                assert_eq!(
                    command.get_args().take(3).collect::<Vec<_>>(),
                    configuration
                );
            }
        }

        #[test]
        fn facet_steps_stop_at_first_failure() {
            let writer = request_mode(Some("stage"), 1).unwrap();
            let reader = request_mode(Some("restore"), 1).unwrap();
            let matching = || receipt(&["@pkg/Lib:shared", "@pkg/exe:exe"], "first", &["row"]);
            let cases = [
                (
                    vec![(Step::CheckTargets, Observation::Error("unreadable".into()))],
                    1,
                ),
                (
                    vec![
                        (Step::CheckTargets, matching()),
                        (Step::Unstage, Observation::Command(Some(3))),
                    ],
                    1,
                ),
                (
                    vec![
                        (Step::CheckTargets, matching()),
                        (Step::Unstage, Observation::Command(Some(0))),
                        (Step::Replay, Observation::Command(Some(3))),
                    ],
                    3,
                ),
            ];
            for (sequence, expected) in cases {
                let mut fake = Fake(sequence.into());
                assert_eq!(run_mode(reader, &mut fake), expected);
                assert!(fake.0.is_empty());
            }
            let mut fake = Fake([(Step::Build, Observation::Command(Some(1)))].into());
            assert_eq!(run_mode(writer, &mut fake), 1);
            assert!(fake.0.is_empty());
            let mut fake = Fake(
                [
                    (Step::Build, Observation::Command(Some(0))),
                    (
                        Step::CheckStage,
                        Observation::StageRows(mapping("schema", &[])),
                    ),
                ]
                .into(),
            );
            assert_eq!(run_mode(writer, &mut fake), 1);
            assert!(fake.0.is_empty());
            let mut fake = Fake(
                [
                    (Step::Build, Observation::Command(Some(0))),
                    (
                        Step::CheckStage,
                        Observation::StageRows(mapping("schema", &["row"])),
                    ),
                    (Step::Stage, Observation::Command(Some(0))),
                    (Step::WriteReceipt, Observation::Written),
                ]
                .into(),
            );
            assert_eq!(run_mode(writer, &mut fake), 0);
            assert!(fake.0.is_empty());
            assert_eq!(exit_code(Step::Replay, None), 1);
        }

        #[test]
        fn receipt_mismatches_stop_before_unstage() {
            let targets = ["@pkg/Lib:shared", "@pkg/exe:exe"];
            for invalid in [
                receipt(&[targets[1], targets[0]], "first", &["row"]),
                receipt(&targets, "changed", &["row"]),
                receipt(&targets, "first", &[]),
            ] {
                let mut fake = Fake([(Step::CheckTargets, invalid)].into());
                assert_eq!(restore(&mut fake), 1);
                assert!(fake.0.is_empty());
            }
        }

        #[test]
        fn replay_compares_headers_and_row_multiplicities() {
            for (expected, observed, code) in [
                (
                    mapping("schema", &["a", "a", "b"]),
                    mapping("schema", &["b", "a", "a"]),
                    0,
                ),
                (
                    mapping("schema", &["a", "a", "b"]),
                    mapping("schema", &["b", "a", "b"]),
                    3,
                ),
                (mapping("schema", &["a"]), mapping("other", &["a"]), 3),
                (mapping("schema", &[]), mapping("schema", &[]), 3),
                (mapping("schema", &["a"]), mapping("schema", &[]), 3),
            ] {
                let mut fake = Fake(
                    [
                        (
                            Step::CheckTargets,
                            receipt(&["@pkg/Lib:shared", "@pkg/exe:exe"], "first", &["row"]),
                        ),
                        (Step::Unstage, Observation::Command(Some(0))),
                        (Step::Replay, Observation::Command(Some(0))),
                        (Step::Compare, Observation::Replay { expected, observed }),
                    ]
                    .into(),
                );
                assert_eq!(restore(&mut fake), code);
                assert!(fake.0.is_empty());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::run;
