//! Match compiler dispatches and resolve outcomes for one outstanding run.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workflow && title && bot && dispatched && dev && repository && head)
))]
fn matches_run(
    workflow: bool,
    title: bool,
    bot: bool,
    dispatched: bool,
    dev: bool,
    repository: bool,
    head: bool,
) -> bool {
    workflow && title && bot && dispatched && dev && repository && head
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    (delay > 0) == (matches == 0 && observed < 5),
    delay <= 40,
    matches == 0 && observed == 0 ==> delay == 1,
    matches == 0 && observed == 1 ==> delay == 4,
    matches == 0 && observed == 2 ==> delay == 10,
    matches == 0 && observed == 3 ==> delay == 20,
    matches == 0 && observed == 4 ==> delay == 40
))]
fn lookup_delay(observed: u64, matches: usize) -> u64 {
    if matches != 0 || observed >= 5 {
        0
    } else if observed == 0 {
        1
    } else if observed == 1 {
        4
    } else if observed == 2 {
        10
    } else if observed == 3 {
        20
    } else {
        40
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (1 <= observed && observed <= 5 && matches == 1 && identifier > 0)
))]
fn confirmed_child(observed: u64, matches: usize, identifier: u64) -> bool {
    observed > 0 && observed <= 5 && matches == 1 && identifier > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == actual && first && unique)
))]
fn belongs(expected: u64, actual: u64, first: bool, unique: bool) -> bool {
    expected == actual && first && unique
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (finished || terminal)
))]
fn resolved(finished: bool, terminal: bool) -> bool {
    finished || terminal
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && live && artifact > 0 && expected > 0 && owner == expected)
))]
fn result_artifact(unique: bool, live: bool, artifact: u64, expected: u64, owner: u64) -> bool {
    unique && live && artifact > 0 && expected > 0 && owner == expected
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && !encrypted && consistent && central@ == name@ && local@ == name@)
))]
fn result_member(
    central: &[u8],
    local: &[u8],
    name: &[u8],
    unique: bool,
    encrypted: bool,
    consistent: bool,
) -> bool {
    unique
        && !encrypted
        && consistent
        && crate::publication_policy::equal_bytes(central, name)
        && crate::publication_policy::equal_bytes(local, name)
}

// A name can be temporarily absent from a listing. Once a ZIP has
// been supplied, exactly one live artifact must authorize reading it.
#[derive(Debug, PartialEq, Eq)]
enum Ticket {
    Absent,
    Missing,
    Invalid,
    Id(u64),
    Download(usize),
}

struct Metadata {
    id: u64,
    live: bool,
    owner: Option<u64>,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Artifact {
    spec fn named(&self,name:Seq<char>)->bool;
    spec fn fields(&self)->Metadata;
    fn matches_name(&self,name:&str)->(ok:bool)
        ensures ok==self.named(name@);
    fn metadata(&self)->(m:Metadata)
        ensures m==self.fields();
}

spec fn unique<T:Artifact>(rows:Seq<T>,name:Seq<char>,i:int)->bool {
    0<=i<rows.len() && rows[i].named(name) &&
        forall |j:int| 0<=j<rows.len() && #[trigger] rows[j].named(name) ==> j==i
}

spec fn eligible<T:Artifact>(rows:Seq<T>,name:Seq<char>,expected:u64,i:int)->bool {
    unique(rows,name,i) && expected>0 && rows[i].fields().id>0 &&
        rows[i].fields().live && (rows[i].fields().owner.is_none() || rows[i].fields().owner==Some(expected))
}
}

#[cfg(not(verus_keep_ghost))]
trait Artifact {
    fn matches_name(&self, name: &str) -> bool;
    fn metadata(&self) -> Metadata;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ticket::Absent=>!archive && forall|i:int| 0<=i<rows.len() ==> !(#[trigger] rows@[i].named(name@)),
        Ticket::Missing=>archive && forall|i:int| 0<=i<rows.len() ==> !(#[trigger] rows@[i].named(name@)),
        Ticket::Invalid=>(exists|i:int|0<=i<rows.len() && #[trigger] rows@[i].named(name@)) &&
            (forall |i:int| 0<=i<rows.len() ==> !(#[trigger] eligible(rows@,name@,expected,i))),
        Ticket::Id(id)=> !archive && id>0 && exists |i:int| 0<=i<rows.len() &&
            #[trigger] eligible(rows@,name@,expected,i) && rows@[i].fields().id==id,
        Ticket::Download(i)=> archive && i<rows.len() && eligible(rows@,name@,expected,i as int),
    },
))]
fn ticket<T: Artifact>(rows: &[T], name: &str, expected: u64, archive: bool) -> Ticket {
    let mut selected: Option<usize> = None;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),
            match selected {
                None=>forall|j:int|0<=j<i ==> !(#[trigger] rows@[j].named(name@)),
                Some(k)=> k<i && rows@[k as int].named(name@) &&
                    forall|j:int|0<=j<i && #[trigger] rows@[j].named(name@) ==> j==k,
            },
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        if rows[i].matches_name(name) {
            if let Some(first) = selected {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(rows@[first as int].named(name@));
                    assert forall|k:int| 0<=k<rows.len() implies !eligible(rows@,name@,expected,k) by {
                        if unique(rows@,name@,k) {
                            assert(k==first);assert(k==i);
                        }
                    }
                }
                return Ticket::Invalid;
            }
            selected = Some(i);
        }
        i += 1;
    }
    let Some(index) = selected else {
        return if archive {
            Ticket::Missing
        } else {
            Ticket::Absent
        };
    };
    let m = rows[index].metadata();
    let owner = match m.owner {
        Some(n) => n,
        None => expected,
    };
    if !result_artifact(true, m.live, m.id, expected, owner) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k:int| 0<=k<rows.len() implies !eligible(rows@,name@,expected,k) by {
                if unique(rows@,name@,k) {assert(k==index);}
            }
        }
        return Ticket::Invalid;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(eligible(rows@,name@,expected,index as int));}
    if archive {
        Ticket::Download(index)
    } else {
        Ticket::Id(m.id)
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Container {
    Stored,
    Deflated,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ok(container)=>unique && !encrypted && !local_encrypted && consistent &&
            central@==b"result.json"@ && local@==b"result.json"@ &&
            (container==Container::Stored)==stored && (container==Container::Deflated)==(!stored && deflated),
        Err(msg)=> if !unique || encrypted || local_encrypted || !consistent ||
                central@!=b"result.json"@ || local@!=b"result.json"@ {
                msg@=="unexpected child result archive contents"@
            } else { !stored && !deflated && msg@=="unsupported child result compression"@ },
    },
))]
fn container(
    central: &[u8],
    local: &[u8],
    unique: bool,
    encrypted: bool,
    local_encrypted: bool,
    consistent: bool,
    stored: bool,
    deflated: bool,
) -> Result<Container, &'static str> {
    if !result_member(
        central,
        local,
        b"result.json",
        unique,
        encrypted || local_encrypted,
        consistent,
    ) {
        return Err("unexpected child result archive contents");
    }
    if stored {
        Ok(Container::Stored)
    } else if deflated {
        Ok(Container::Deflated)
    } else {
        Err("unsupported child result compression")
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires read.requires(()),
    ensures match out {
        None=>observed@ != digest@,
        Some(result)=>observed@==digest@ && read.ensures((),result),
    },
))]
fn checked_archive<T, F: FnOnce() -> T>(observed: &[u8], digest: &[u8], read: F) -> Option<T> {
    if crate::publication_policy::equal_bytes(observed, digest) {
        Some(read())
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    struct Dispatch {
        workflow_id: u64,
        repo: String,
        title: String,
    }

    impl Dispatch {
        fn matches(&self, row: &Value) -> bool {
            matches_run(
                row["workflow_id"] == self.workflow_id,
                row["display_title"] == self.title,
                row["actor"]["login"] == "github-actions[bot]",
                row["event"] == "workflow_dispatch",
                row["head_branch"] == crate::publication_policy::BRANCH,
                row["repository"]["full_name"] == self.repo,
                row["head_repository"]["full_name"] == self.repo,
            )
        }
    }

    fn first(row: &Value) -> bool {
        row.get("run_attempt").is_none_or(|attempt| attempt == 1)
    }

    fn conclusion(row: &Value) -> Result<&str> {
        row["conclusion"]
            .as_str()
            .ok_or_else(|| "missing compiler conclusion".into())
    }

    #[derive(Deserialize)]
    struct Poll {
        identifier: u64,
        matrix: bool,
        batches: Vec<u64>,
        row: Value,
        #[serde(default)]
        exact: bool,
        jobs: Option<Vec<Value>>,
    }

    fn results(dispatch: &Dispatch, poll: Poll) -> Result<Value> {
        let Poll {
            identifier,
            matrix,
            batches,
            row,
            exact,
            jobs,
        } = poll;
        let distinct = batches.iter().collect::<BTreeSet<_>>();
        if identifier == 0
            || batches.is_empty()
            || batches.len() > 256
            || (!matrix && batches.len() != 1)
            || batches.len() != distinct.len()
            || batches.contains(&0)
        {
            return Err("invalid compiler poll".into());
        }
        let terminal = row["status"] == "completed";
        if !matrix && !terminal && !row.is_null() {
            return Ok(json!({"results":[]}));
        }
        let matched = dispatch.matches(&row);
        if !matched && !exact {
            return Ok(json!({"fetch":"run"}));
        }
        if !belongs(
            identifier,
            row["id"].as_u64().unwrap_or(0),
            !matrix || first(&row),
            true,
        ) || (!matched && terminal)
        {
            return Err(format!("untrusted compiler workflow run {identifier}").into());
        }
        if !matched || (!terminal && row["status"] != "in_progress") {
            return Ok(json!({"results":[]}));
        }
        if !matrix {
            return Ok(json!({"results":[[batches[0],conclusion(&row)?]]}));
        }
        let Some(jobs) = jobs else {
            return Ok(json!({"fetch":"jobs"}));
        };
        let mut indexed = BTreeMap::new();
        for job in &jobs {
            let name = job["name"].as_str().ok_or("missing job name")?;
            if !name.starts_with("compiler batch ") {
                continue;
            }
            if !belongs(
                identifier,
                job["run_id"].as_u64().unwrap_or(0),
                first(job),
                indexed.insert(name, job).is_none(),
            ) {
                return Err(format!(
                    "ambiguous or untrusted job {name} in compiler run {identifier}"
                )
                .into());
            }
        }
        let mut outcomes = Vec::new();
        for batch in batches {
            let name = format!("compiler batch {batch}");
            let completed = indexed
                .get(name.as_str())
                .filter(|job| job["status"] == "completed");
            if resolved(completed.is_some(), terminal) {
                let status = match completed {
                    Some(job) => conclusion(job)?.to_owned(),
                    None => format!("missing completed job in {} matrix", conclusion(&row)?),
                };
                outcomes.push((batch, status));
            }
        }
        Ok(json!({"results":outcomes}))
    }

    fn resolve(dispatch: &Dispatch, observed: u64, ids: &[u64]) -> Result<Value> {
        if observed > 5 || (observed == 0 && !ids.is_empty()) {
            return Err("invalid compiler run observation".into());
        }
        // An uncertain POST can only be followed by reads. Never choose the first
        // of several matching rows, even if two pages report the same identifier.
        let delay = lookup_delay(observed, ids.len());
        if delay != 0 {
            return Ok(json!({"delay":delay, "poll":observed+1}));
        }
        let id = ids.first().copied().unwrap_or(0);
        if confirmed_child(observed, ids.len(), id) {
            return Ok(json!({"identifier":id}));
        }
        if !ids.is_empty() {
            return Err(format!("multiple workflow runs match dispatch {}", dispatch.title).into());
        }
        Ok(json!({"error":format!("cannot identify the child run for {}",dispatch.title)}))
    }

    fn execute(path: &OsStr, command: &OsStr) -> Result<Value> {
        let mut request: Value = serde_json::from_slice(&fs::read(path)?)?;
        let dispatch: Dispatch = serde_json::from_value(request["dispatch"].take())?;
        if dispatch.workflow_id == 0 || dispatch.repo.is_empty() || dispatch.title.is_empty() {
            return Err("invalid compiler dispatch".into());
        }
        if command == "select-compiler-runs" || command == "resolve-compiler-dispatch" {
            let rows = request["rows"].as_array().ok_or("missing compiler runs")?;
            let ids: Vec<_> = rows
                .iter()
                .filter(|row| dispatch.matches(row))
                .map(|row| {
                    row["id"]
                        .as_u64()
                        .filter(|&id| id > 0)
                        .ok_or("missing compiler run id")
                })
                .collect::<std::result::Result<_, _>>()?;
            if command == "select-compiler-runs" {
                return Ok(json!(ids));
            }
            let observed = request["poll"]
                .as_u64()
                .ok_or("missing compiler poll number")?;
            if observed == 0 && !rows.is_empty() {
                return Err("unexpected initial compiler listing".into());
            }
            resolve(&dispatch, observed, &ids)
        } else {
            results(&dispatch, serde_json::from_value(request)?)
        }
    }

    #[derive(Deserialize)]
    struct ArtifactRequest {
        identifier: u64,
        attempt: u64,
        batch: u64,
        artifacts: Vec<Value>,
    }

    // verus-boundary 63a1e8ae51faa3697fbbe21accdd0abfd957be123fec2ddf5d10d71b65a42f55 Supply the SHA-256 bytes and rawzip headers to checked_archive and container. Stream the selected mode through rawzip size and CRC checks and deserialize the result.
    fn read_archive(raw: &[u8], digest: &str) -> Result<Value> {
        use rawzip::{CompressionMethod, ZipArchive};
        use sha2::{Digest, Sha256};
        use std::io::Read;

        let observed = format!("sha256:{:x}", Sha256::digest(raw));
        checked_archive(
            observed.as_bytes(),
            digest.as_bytes(),
            || -> Result<Value> {
                let archive = ZipArchive::from_slice(raw)?;
                let mut entries = archive.entries();
                let entry = entries.next_entry()?.ok_or("empty child result archive")?;
                let member = archive.get_entry(entry.wayfinder())?;
                let local = member.local_header();
                let method = entry.compression_method();
                let format = container(
                    entry.file_path().as_bytes(),
                    local.file_path().as_bytes(),
                    entries.next_entry()?.is_none(),
                    entry.flags().is_encrypted(),
                    local.flags().is_encrypted(),
                    method == local.compression_method(),
                    method == CompressionMethod::STORE,
                    method == CompressionMethod::DEFLATE,
                )?;
                let reader: Box<dyn Read + '_> = match format {
                    Container::Stored => Box::new(member.data()),
                    Container::Deflated => {
                        Box::new(flate2::bufread::DeflateDecoder::new(member.data()))
                    }
                };
                // Parse to EOF so the reader checks both size and CRC before returning any JSON.
                Ok(serde_json::from_reader(member.verifying_reader(reader))?)
            },
        )
        .ok_or("child result archive digest differs")?
    }

    impl Artifact for Value {
        // verus-boundary 1d4bf9e5043b8bced625e469fe3c74a52917f8a817c7f605f69210c2055be491 Read the exact serde name of a listed artifact without coercion.
        fn matches_name(&self, name: &str) -> bool {
            self["name"] == name
        }
        // verus-boundary d5b249186655968d6c27d8c73569adee8348e52b2b5c51fc6990e81dd6608215 Extract an unsigned ID, exact JSON false for expiry and the optional run object. Malformed present IDs are represented by zero.
        fn metadata(&self) -> Metadata {
            Metadata {
                id: self["id"].as_u64().unwrap_or(0),
                live: self["expired"] == false,
                owner: self
                    .get("workflow_run")
                    .map(|run| run["id"].as_u64().unwrap_or(0)),
            }
        }
    }

    // verus-boundary 709f19c10e09dba8dc1cba718fb223c3593d57ba214b17fd8a65c933019f4c2e Decode the request, format the exact attempt and batch name and route the verified ticket to the original JSON response, file read or diagnostic.
    fn artifact(path: &OsStr, archive: Option<&OsStr>) -> Result<Value> {
        let request: ArtifactRequest = serde_json::from_slice(&fs::read(path)?)?;
        let name = format!("compiler-result-{}-{}", request.attempt, request.batch);
        match ticket(
            &request.artifacts,
            &name,
            request.identifier,
            archive.is_some(),
        ) {
            Ticket::Absent => Ok(Value::Null),
            Ticket::Missing => Err("missing child result artifact".into()),
            Ticket::Invalid => Err(format!(
                "child {} has no unique live result artifact",
                request.identifier
            )
            .into()),
            Ticket::Id(id) => Ok(json!(id)),
            Ticket::Download(i) => read_archive(
                &fs::read(archive.ok_or("missing child result artifact")?)?,
                request.artifacts[i]["digest"]
                    .as_str()
                    .ok_or("missing child result digest")?,
            ),
        }
    }

    pub fn artifact_command(path: &OsStr, archive: Option<&OsStr>) -> ExitCode {
        write_result(artifact(path, archive))
    }

    pub fn run(path: &OsStr, command: &OsStr) -> ExitCode {
        write_result(execute(path, command))
    }

    fn write_result(result: Result<Value>) -> ExitCode {
        match result {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn archive_rejects_a_wrong_digest_before_decoding_and_checks_both_headers() {
            let skipped = checked_archive(b"different", b"digest", || -> u64 {
                panic!("decoded untrusted bytes")
            });
            assert_eq!(skipped, None);
            assert_eq!(
                checked_archive(b"equal", b"equal", || Err::<(), _>("crc")),
                Some(Err("crc"))
            );
            for (stored, deflated, expected) in [
                (true, false, Ok(Container::Stored)),
                (false, true, Ok(Container::Deflated)),
                (false, false, Err("unsupported child result compression")),
            ] {
                let name = b"result.json";
                assert_eq!(
                    container(name, name, true, false, false, true, stored, deflated),
                    expected
                );
                for flag in 0..6 {
                    let bad = b"other.json".as_slice();
                    assert_eq!(
                        container(
                            if flag == 4 { bad } else { name },
                            if flag == 5 { bad } else { name },
                            flag != 0,
                            flag == 1,
                            flag == 2,
                            flag != 3,
                            stored,
                            deflated
                        ),
                        Err("unexpected child result archive contents")
                    );
                }
            }
        }

        #[test]
        fn artifact_owner_fallback_requires_actual_absence_and_unique_metadata() {
            let dir = std::env::temp_dir().join(format!("job-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir).unwrap();
            let path = dir.join("request");
            let missing = dir.join("missing.zip");
            let check = |rows: Value, archive: bool| {
                fs::write(
                    &path,
                    serde_json::to_vec(
                        &json!({"attempt":2,"batch":22,"identifier":31,"artifacts":rows}),
                    )
                    .unwrap(),
                )
                .unwrap();
                artifact(path.as_os_str(), archive.then_some(missing.as_os_str()))
            };
            let row = json!({"id":43,"name":"compiler-result-2-22","expired":false});
            let other = json!({"name":"compiler-result-1-22","expired":false});
            let invalid = "child 31 has no unique live result artifact";
            assert_eq!(check(json!([other]), false).unwrap(), Value::Null);
            assert_eq!(
                check(json!([other]), true).unwrap_err().to_string(),
                "missing child result artifact"
            );
            assert_eq!(check(json!([other, row, other]), false).unwrap(), json!(43));
            assert_eq!(
                check(json!([row, other, row]), false)
                    .unwrap_err()
                    .to_string(),
                invalid
            );
            for (k, v) in [
                ("workflow_run", Value::Null),
                ("workflow_run", json!({})),
                ("workflow_run", json!({"id":"31"})),
                ("workflow_run", json!({"id":30})),
                ("id", json!(false)),
                ("expired", Value::Null),
                ("expired", json!(0)),
            ] {
                let mut wrong = row.clone();
                wrong[k] = v;
                assert_eq!(
                    check(json!([wrong]), false).unwrap_err().to_string(),
                    invalid
                );
                assert_eq!(
                    check(json!([wrong, row]), true).unwrap_err().to_string(),
                    invalid
                );
            }
            let e = check(json!([row]), true).unwrap_err();
            assert_eq!(
                e.downcast_ref::<std::io::Error>().unwrap().kind(),
                std::io::ErrorKind::NotFound
            );
            fs::write(&missing, b"broken").unwrap();
            assert_eq!(
                check(json!([row]), true).unwrap_err().to_string(),
                "missing child result digest"
            );
            let mut wrong = row.clone();
            wrong["digest"] = json!("wrong");
            assert_eq!(
                check(json!([wrong]), true).unwrap_err().to_string(),
                "child result archive digest differs"
            );
            fs::remove_dir_all(dir).unwrap();
        }
    }
}
