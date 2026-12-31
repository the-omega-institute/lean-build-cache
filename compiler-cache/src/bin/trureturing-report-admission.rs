#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../report_policy.rs"]
mod report_policy;

#[path = "../report_glob.rs"]
mod report_glob;

use report_policy::bind_archive_members;
use report_policy::{bind_archive, bind_fields, missing_report_release, selected};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fmt;
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, BufRead, BufReader, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::{Component, Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use std::process::ExitCode;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;
const FORMAT: &str = "stratalint-raw-lean-report-v4";
const SCHEMA: &str = "lean-module-shards-v1";
const MANIFEST: &str = "shard-members.json";
const MAX_METADATA: u64 = 128 * 1024 * 1024;

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
struct Unsupported(&'static str);

#[cfg(not(verus_keep_ghost))]
impl fmt::Display for Unsupported {
    // verus-boundary 8da7526c83d446feb94cc38ce521e2a08e0c6d78092ea3acafa33dc19ef2c2b8 Forward the existing Unsupported text unchanged to the Rust formatter.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Error for Unsupported {}

#[cfg(all(test, not(verus_keep_ghost)))]
type JsonIndex = Index<BTreeMap<String, Target<JsonFields>>, JsonFields>;

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Index<T, S> {
    schema: String,
    kind: String,
    version: String,
    source: String,
    mathlib: String,
    compiler_version: Option<String>,
    targets: T,
    // A different shard can have a separate owner and need a different reader.
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    shards: S,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Target<F> {
    shard: String,
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    fields: F,
}

#[cfg(verus_keep_ghost)]
verus! {
trait TargetFields: Sized {
    type Value;
    type Error;
    spec fn lookup(&self, name: Seq<char>) -> Option<&Self::Value>;
    spec fn string(value: &Self::Value) -> Option<&str>;
    spec fn strings(value: &Self::Value) -> Result<Vec<String>, Self::Error>;
    spec fn message(reason: Seq<char>) -> Self::Error;
    fn get(&self, name: &str) -> (r: Option<&Self::Value>)
        ensures r == self.lookup(name@);
    fn as_str(value:&Self::Value) -> (r:Option<&str>)
        ensures r == Self::string(value);
    fn decode(value:&Self::Value) -> (r:Result<Vec<String>, Self::Error>)
        ensures r == Self::strings(value);
    fn error(reason: &'static str) -> (r:Self::Error)
        ensures r == Self::message(reason@);
}
spec fn required_text<F: TargetFields>(fields:&F,name:Seq<char>) -> Result<&str,&'static str> {
    match fields.lookup(name) {
        Some(value) if F::string(value).is_some() => Ok(F::string(value).unwrap()),
        _ => Err("missing or invalid report target field"),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait TargetFields {
    type Value;
    type Error;
    fn get(&self, name: &str) -> Option<&Self::Value>;
    fn as_str(value: &Self::Value) -> Option<&str>;
    fn decode(value: &Self::Value) -> std::result::Result<Vec<String>, Self::Error>;
    fn error(reason: &'static str) -> Self::Error;
}

#[cfg(not(verus_keep_ghost))]
type JsonFields = BTreeMap<String, Value>;

#[cfg(not(verus_keep_ghost))]
impl TargetFields for JsonFields {
    type Value = Value;
    type Error = Box<dyn Error>;
    // verus-boundary 41899a12cd6190a910d013e26def627ce525af6adf49f28a2ef6544b30f80865 Borrow a JSON value from the flattened serde field map by its exact key.
    fn get(&self, name: &str) -> Option<&Value> {
        BTreeMap::get(self, name)
    }
    // verus-boundary 3c9ac5d1d32fd7fb4fae7d97d577a4163537e972d065d4af55647fc312b8da28 Use serde_json to project only a JSON string as borrowed text.
    fn as_str(value: &Value) -> Option<&str> {
        value.as_str()
    }
    // verus-boundary e8bfe5ed3de7950e7435eaf76ad2dcb74f09ebb9b99f62f5261107d5b788ef87 Deserialize the selected JSON value as the original vector of strings and box the serde error.
    fn decode(value: &Value) -> Result<Vec<String>> {
        Ok(Vec::<String>::deserialize(value)?)
    }
    // verus-boundary 70ecc6cd933c079d9d57aff5d2af2174cb5e00a9b481b1c7c8712315381627a2 Box the supplied static diagnostic without rewriting its text.
    fn error(reason: &'static str) -> Self::Error {
        reason.into()
    }
}

impl<F: TargetFields> Target<F> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r == match self.fields.lookup("compiler_input"@) {
            None => required_text(&self.fields, "key"@),
            Some(value) => match F::string(value) {
                Some(input) => Ok(input),
                None => Err("invalid compiler input"),
            },
        },
    ))]
    fn compiler_input(&self) -> std::result::Result<&str, &'static str> {
        match self.fields.get("compiler_input") {
            Some(value) => match F::as_str(value) {
                Some(input) => Ok(input),
                None => Err("invalid compiler input"),
            },
            None => self.text("key"),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r == required_text(&self.fields, name@),
    ))]
    fn text(&self, name: &str) -> std::result::Result<&str, &'static str> {
        if let Some(value) = self.fields.get(name) {
            if let Some(text) = F::as_str(value) {
                return Ok(text);
            }
        }
        Err("missing or invalid report target field")
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r == match self.fields.lookup("report_inputs"@) {
            Some(value) => F::strings(value),
            None => Err(F::message("missing report target field"@)),
        },
    ))]
    fn report_inputs(&self) -> std::result::Result<Vec<String>, F::Error> {
        match self.fields.get("report_inputs") {
            Some(value) => F::decode(value),
            None => Err(F::error("missing report target field")),
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Shard<S> {
    artifact_kind: String,
    key: String,
    asset: String,
    version: String,
    members: Vec<String>,
    fingerprint: String,
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    archive: S,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct CompilerShard {
    key: String,
    members: Vec<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Release<U> {
    tag_name: String,
    draft: bool,
    prerelease: bool,
    assets: Vec<Asset<U>>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ReleaseLookup {
    exit_code: i32,
    http_status: Option<u16>,
    body: Option<String>,
    diagnostic: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct GitHubError<V> {
    message: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    status: V,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct TagReference {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "ref"))]
    name: String,
    object: TagObject,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct TagObject {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "type"))]
    kind: String,
    sha: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Asset<U> {
    name: String,
    label: Option<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    upload: U,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Upload<D> {
    id: u64,
    state: String,
    size: u64,
    digest: D,
}

#[cfg(verus_keep_ghost)]
verus! {
trait DigestText: Sized {
    spec fn bytes(&self) -> Seq<u8>;
    fn strip<'a>(&'a self, prefix:&str) -> (rest: Option<&'a str>)
        ensures
            rest.is_some() == (self.bytes().len() >= prefix.spec_bytes().len()
                && self.bytes().take(prefix.spec_bytes().len() as int) == prefix.spec_bytes()),
            rest.is_some() ==> rest.unwrap().spec_bytes() == self.bytes().skip(prefix.spec_bytes().len() as int);
}
spec fn upload_valid<D: DigestText>(u: Upload<D>, max_size: u64) -> bool {
    let b = u.digest.bytes();
    let p = "sha256:".spec_bytes();
    0 < u.id && u.state@ == "uploaded"@ && 0 < u.size <= max_size
    && b.len() == p.len() + 64 && b.take(p.len() as int) == p
    && forall|j: int| 0 <= j < 64 ==> lower_hex(#[trigger] b.skip(p.len() as int)[j])
}
}
#[cfg(not(verus_keep_ghost))]
trait DigestText {
    fn strip<'a>(&'a self, prefix: &str) -> Option<&'a str>;
}

#[cfg(not(verus_keep_ghost))]
impl DigestText for String {
    // verus-boundary 61dd5acd249d63ffa6051c364687f0344bfbdc95961ba3507ac8985bb049630e Borrow the suffix produced by Rust str::strip_prefix for the supplied literal.
    fn strip<'a>(&'a self, prefix: &str) -> Option<&'a str> {
        self.strip_prefix(prefix)
    }
}

impl<D: DigestText> Upload<D> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        out.is_ok() == upload_valid(*self, max_size),
        out.is_ok() ==> out.unwrap().spec_bytes() ==
            self.digest.bytes().skip("sha256:".spec_bytes().len() as int),
        out.is_err() ==> out.unwrap_err()@ == "invalid report release asset metadata"@,
    ))]
    fn sha256(&self, max_size: u64) -> std::result::Result<&str, &'static str> {
        let sha = self.digest.strip("sha256:");
        match sha {
            Some(sha)
                if self.id > 0
                    && self.state.as_str() == "uploaded"
                    && self.size > 0
                    && self.size <= max_size
                    && hex(sha, 64) =>
            {
                Ok(sha)
            }
            _ => Err("invalid report release asset metadata"),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
type JsonRequest =
    Request<PathBuf, BTreeMap<String, Target<JsonFields>>, JsonFields, ReleaseLookup>;

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Request<P, T, S, L> {
    root: P,
    work: P,
    module: String,
    source: String,
    current: String,
    #[cfg_attr(
        not(verus_keep_ghost),
        serde(bound(deserialize = "Index<T, S>: Deserialize<'de>"))
    )]
    compiler: Index<T, S>,
    release_lookup: L,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ManifestRow {
    report: bool,
    paths: [String; 3],
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Unpacked {
    members: u64,
    inspector_available: bool,
}

#[cfg_attr(
    not(verus_keep_ghost),
    derive(Deserialize),
    serde(rename_all = "snake_case", tag = "inspector")
)]
enum Observations {
    Valid {
        document_sha256: String,
        lake_hashes: [String; 1],
    },
    Invalid {
        error: String,
    },
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ReportDocument {
    schema: String,
    modules: [ReportRow; 1],
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ReportRow {
    module: String,
    source_path: String,
    source_sha256: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct ReportSelection {
    report_modules: PathSet,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize), serde(deny_unknown_fields))]
struct PathSet {
    include: Vec<Include>,
    exclude: Vec<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize), serde(deny_unknown_fields))]
struct Include {
    pattern: String,
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "optional"))]
    _optional: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.len() == fields.len(),
    forall|j: int| 0 <= j < fields.len() ==>
        (#[trigger] out@[j])@ == fields@[j].spec_bytes(),
))]
fn field_bytes<'a>(fields: &[&'a str]) -> Vec<&'a [u8]> {
    let mut out = Vec::with_capacity(fields.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant out.len() <= fields.len(),
            forall|j: int| 0 <= j < out.len() ==>
                (#[trigger] out@[j])@ == fields@[j].spec_bytes(),
        decreases fields.len() - out.len(),
    ))]
    while out.len() < fields.len() {
        let bytes = fields[out.len()].as_bytes();
        out.push(bytes);
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    expected.len() == actual.len() &&
    (forall|i: int| 0 <= i < expected.len() ==>
        (#[trigger] expected@[i]).spec_bytes() == actual@[i].spec_bytes())
)))]
fn bound(expected: &[&str], actual: &[&str]) -> bool {
    let left = field_bytes(expected);
    let right = field_bytes(actual);
    let same = bind_fields(&left, &right);
    #[cfg(verus_keep_ghost)]
    proof! {
        if left.len() == right.len() {
            if same {
                assert forall|i: int| 0 <= i < expected.len() implies
                    (#[trigger] expected@[i]).spec_bytes() == actual@[i].spec_bytes() by {
                    assert(left@[i]@ == right@[i]@);
                }
            } else if forall|i: int| 0 <= i < expected.len() ==>
                (#[trigger] expected@[i]).spec_bytes() == actual@[i].spec_bytes() {
                assert forall|i: int| 0 <= i < left.len() implies
                    (#[trigger] left@[i])@ == right@[i]@ by {
                    assert(expected@[i].spec_bytes() == actual@[i].spec_bytes());
                }
            }
        }
    }
    same
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn lower_hex(b: u8) -> bool {
    b'0' <= b <= b'9' || b'a' <= b <= b'f'
}

spec fn module_byte(bytes: Seq<u8>, i: int) -> bool {
    let b = bytes[i];
    b'0' <= b <= b'9' || b'a' <= b <= b'z' || b'A' <= b <= b'Z' || b == b'_'
    || (b == b'.' && 0 < i && bytes[i-1] != b'.' && i+1 < bytes.len())
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    value.spec_bytes().len() == digits &&
    (forall|i: int| 0 <= i < digits ==> lower_hex(#[trigger] value.spec_bytes()[i]))
)))]
fn hex(value: &str, digits: usize) -> bool {
    let bytes = value.as_bytes();
    if bytes.len() != digits {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), bytes@ == value.spec_bytes(), bytes.len() == digits,
            forall|j: int| 0 <= j < i ==> lower_hex(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if !(b'0' <= b && b <= b'9' || b'a' <= b && b <= b'f') {
            return false;
        }
        i += 1;
    }
    true
}

// The compiler request separately forbids initial digits. Paired members do not.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    value.spec_bytes().len() > 0 &&
    (forall|i: int| 0 <= i < value.spec_bytes().len() ==> #[trigger] module_byte(value.spec_bytes(), i))
)))]
fn module_name(value: &str) -> bool {
    let bytes = value.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), bytes@ == value.spec_bytes(),
            forall|j: int| 0 <= j < i ==> #[trigger] module_byte(bytes@, j),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if !(b'0' <= b && b <= b'9'
            || b'a' <= b && b <= b'z'
            || b'A' <= b && b <= b'Z'
            || b == b'_'
            || b == b'.' && i > 0 && bytes[i - 1] != b'.' && i + 1 < bytes.len())
        {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!module_byte(bytes@, i as int)); }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(module_byte(bytes@, i as int)); }
        i += 1;
    }
    bytes.len() > 0
}

enum PathStep<P> {
    Normal(P),
    Parent,
    Current,
    Root,
    Prefix,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Walk: Sized {
    type Part;
    type File;
    type Error;
    spec fn remaining(self) -> nat;
    spec fn advanced(self) -> (Self,Option<PathStep<Self::Part>>);
    spec fn inspected(self, part:Self::Part) -> (Self,Result<(bool,bool),Self::Error>);
    spec fn peeked(self) -> (Self,bool);
    spec fn opened(self) -> Result<Self::File,Self::Error>;
    spec fn error(reason:Seq<char>) -> Self::Error;
    fn next(&mut self) -> (p:Option<PathStep<Self::Part>>)
        ensures (*final(self),p) == old(self).advanced(),
                p.is_some() ==> final(self).remaining() < old(self).remaining();
    fn inspect(&mut self, part:Self::Part) -> (r:Result<(bool,bool),Self::Error>)
        ensures (*final(self),r) == old(self).inspected(part),
            final(self).remaining() == old(self).remaining();
    fn peek(&mut self) -> (more:bool)
        ensures (*final(self),more) == old(self).peeked(), final(self).remaining() == old(self).remaining();
    fn open(self) -> (r:Result<Self::File,Self::Error>) ensures r == self.opened();
    fn invalid(reason:&'static str) -> (e:Self::Error) ensures e == Self::error(reason@);
}

trait Document<F,E>: Sized {
    spec fn decoded(file:F) -> Result<Self,E>;
    fn from_file(file:F) -> (r:Result<Self,E>) ensures r == Self::decoded(file);
}

spec fn checked_path<W:Walk>(w:W) -> Result<W::File,W::Error>
    decreases w.remaining(),
{
    let bad = Err(W::error("report path does not identify a regular file"@));
    let (next,step) = w.advanced();
    match step {
        Some(PathStep::Normal(part)) => {
            let (path,kind) = next.inspected(part);
            match kind {
                Err(e) => Err(e),
                Ok((dir,file)) => {
                    let (path, more) = path.peeked();
                    if !more {
                        if file { path.opened() } else { bad }
                    } else if !dir {
                        Err(W::error("report path traverses a non-directory or link"@))
                    } else if path.remaining() < w.remaining() { checked_path(path) }
                    else { bad }
                }
            }
        }
        _ => bad,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Walk: Sized {
    type Part;
    type File;
    type Error;
    fn next(&mut self) -> Option<PathStep<Self::Part>>;
    fn inspect(&mut self, part: Self::Part) -> std::result::Result<(bool, bool), Self::Error>;
    fn peek(&mut self) -> bool;
    fn open(self) -> std::result::Result<Self::File, Self::Error>;
    fn invalid(reason: &'static str) -> Self::Error;
}

#[cfg(not(verus_keep_ghost))]
trait Document<F, E>: Sized {
    fn from_file(file: F) -> std::result::Result<Self, E>;
}

#[cfg(not(verus_keep_ghost))]
struct Relative<'a> {
    path: PathBuf,
    parts: std::iter::Peekable<std::path::Components<'a>>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 49cede57f5ef4cb46242d4d63c411e6abd58c718c11f1127916682d4ab25d4bc Start a native path buffer at the supplied root with a finite peekable std component iterator.
fn location<'a>(root: &Path, relative: &'a Path) -> Relative<'a> {
    Relative {
        path: root.to_path_buf(),
        parts: relative.components().peekable(),
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Walk for Relative<'a> {
    type Part = &'a std::ffi::OsStr;
    type File = File;
    type Error = Box<dyn Error>;
    // verus-boundary e7c7a34258c0fb01ce504bbf0b62abe879ae52f00ccbfdea8b4d578a4cee66aa Project one native std component preserving all five variants and the borrowed normal name.
    fn next(&mut self) -> Option<PathStep<Self::Part>> {
        self.parts.next().map(|part| match part {
            Component::Normal(p) => PathStep::Normal(p),
            Component::CurDir => PathStep::Current,
            Component::ParentDir => PathStep::Parent,
            Component::RootDir => PathStep::Root,
            Component::Prefix(_) => PathStep::Prefix,
        })
    }
    // verus-boundary 778468b8a6d2f60bb36cb54e5414264cf7c98e11e9f56a89beb604dbbb0f985f Append the supplied component and return symlink_metadata directory and regular-file flags or the original I/O error.
    fn inspect(&mut self, part: Self::Part) -> Result<(bool, bool)> {
        self.path.push(part);
        let kind = fs::symlink_metadata(&self.path)?.file_type();
        Ok((kind.is_dir(), kind.is_file()))
    }
    // verus-boundary 5d654800474082d636dabff794f8c7ec30c9eba57c8e7cb60db2e4e489504044 Observe the next std component without removing it from the logical remainder.
    fn peek(&mut self) -> bool {
        self.parts.peek().is_some()
    }
    // verus-boundary 7f411bad648682a5b31d250e49da31c95d455f7d35eb249cef499b91173ece61 Open the accumulated path with File::open and retain any I/O error.
    fn open(self) -> Result<File> {
        Ok(File::open(self.path)?)
    }
    // verus-boundary a9ea721287cd664cfee68ba884f9ceb6740230e9a31c7c6b0947dd230a29e3e4 Box the supplied static path diagnostic unchanged.
    fn invalid(reason: &'static str) -> Self::Error {
        reason.into()
    }
}

#[cfg(not(verus_keep_ghost))]
impl<T: DeserializeOwned> Document<File, Box<dyn Error>> for T {
    // verus-boundary a86ee29254a41385d2068f9605568f17b99cce5659c9e32be86a142afca2f149 Decode the selected file with the existing buffered serde_json reader.
    fn from_file(file: File) -> Result<Self> {
        Ok(serde_json::from_reader(BufReader::new(file))?)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r => ensures r == checked_path(start)))]
fn regular<W: Walk>(start: W) -> std::result::Result<W::File, W::Error> {
    let invalid = "report path does not identify a regular file";
    let mut path = start;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant checked_path(path) == checked_path(start), invalid@ == "report path does not identify a regular file"@,
        decreases path.remaining(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(checked_path,2); }
        let Some(PathStep::Normal(part)) = path.next() else {
            return Err(W::invalid(invalid));
        };
        let (dir, file) = path.inspect(part)?;
        if path.peek() {
            if !dir {
                return Err(W::invalid("report path traverses a non-directory or link"));
            }
        } else if file {
            return path.open();
        } else {
            return Err(W::invalid(invalid));
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r => ensures
    r == match checked_path(path) {
        Err(e) => Err(e),
        Ok(file) => T::decoded(file),
    },
))]
fn read<W: Walk, T: Document<W::File, W::Error>>(path: W) -> std::result::Result<T, W::Error> {
    T::from_file(regular(path)?)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Record: Sized {
    type Error;
    spec fn encoded(self) -> Result<Seq<u8>, Self::Error>;
    spec fn digest(data:Seq<u8>) -> String;

    fn encode(&self) -> (r:Result<Vec<u8>,Self::Error>)
        ensures (match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }) == self.encoded();
    fn hash(data:&[u8]) -> (out:String) ensures out == Self::digest(data@);
}

trait Payload: Sized {
    type Error;
    type Hash;
    spec fn metadata(self) -> (Self,Result<u64,Self::Error>);
    spec fn copied(self) -> (Self,Result<(u64,Self::Hash),Self::Error>);
    spec fn finalized(state:Self::Hash) -> String;
    spec fn rejection(reason:Seq<char>) -> Self::Error;

    fn length(&mut self) -> (r:Result<u64,Self::Error>)
        ensures (*final(self),r) == old(self).metadata();
    fn copy_hash(&mut self) -> (r:Result<(u64,Self::Hash),Self::Error>)
        ensures (*final(self),r) == old(self).copied();
    fn finish(state:Self::Hash) -> (r:String) ensures r == Self::finalized(state);
    fn reject(reason:&'static str) -> (r:Self::Error) ensures r == Self::rejection(reason@);
}

spec fn measured<F:Payload>(file:F) -> (F,Result<(u64,String),F::Error>) {
    let (after,raw) = file.copied();
    (after, match raw {
        Err(e) => Err(e),
        Ok((n,state)) => Ok((n,F::finalized(state))),
    })
}

spec fn authenticated<F:Payload>(file:F, expected:u64, sha:Seq<u8>) -> (F,Result<(),F::Error>) {
    let (next,metadata) = file.metadata();
    match metadata {
        Err(e) => (next,Err(e)),
        Ok(size) if size != expected =>
            (next,Err(F::rejection("report asset length differs from the publication"@))),
        Ok(_) => {
            let (last,bytes) = measured(next);
            (last,match bytes {
                Err(e) => Err(e),
                Ok((n,digest)) =>
                    if expected > 0 && n == expected && sha.len() == 64 && sha == vstd::utf8::encode_utf8(digest@) {
                        Ok(())
                    } else { Err(F::rejection("report asset length or digest differs from the publication"@)) },
            })
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Record {
    type Error;
    fn encode(&self) -> std::result::Result<Vec<u8>, Self::Error>;
    fn hash(data: &[u8]) -> String;
}
#[cfg(not(verus_keep_ghost))]
impl Record for Value {
    type Error = Box<dyn Error>;
    // verus-boundary 8fbcbacbee89177db3e86b694de695332eb7f04d028ff098e3ce726fae354ae1 Serialize the supplied JSON value to compact bytes, preserving the original serde error.
    fn encode(&self) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(self)?)
    }
    // verus-boundary 46d53f6d982813959efa9f1eae748194dbd595d9959dcff9656b5ee7c9af2915 Use sha2 and lower-hex formatting on the exact serialized bytes.
    fn hash(data: &[u8]) -> String {
        format!("{:x}", Sha256::digest(data))
    }
}

#[cfg(not(verus_keep_ghost))]
trait Payload {
    type Error;
    type Hash;
    fn length(&mut self) -> std::result::Result<u64, Self::Error>;
    fn copy_hash(&mut self) -> std::result::Result<(u64, Self::Hash), Self::Error>;
    fn finish(state: Self::Hash) -> String;
    fn reject(reason: &'static str) -> Self::Error;
}
#[cfg(not(verus_keep_ghost))]
impl Payload for File {
    type Error = Box<dyn Error>;
    type Hash = Sha256;
    // verus-boundary a13b46e7667eb209e373403d0e4a815b37bc48ec34325e99d55d9db9a5e99356 Read file metadata length without changing the cursor and propagate the operating system error.
    fn length(&mut self) -> Result<u64> {
        Ok(self.metadata()?.len())
    }
    // verus-boundary 658ff3c012fa20f5bbb824a8f59002325837bf56ab274fef9bff9513dfc34126 Use std io::copy from the current file position into sha2, preserving length, state and errors.
    fn copy_hash(&mut self) -> Result<(u64, Sha256)> {
        let mut sha = Sha256::new();
        let length = io::copy(self, &mut sha)?;
        Ok((length, sha))
    }
    // verus-boundary 18c1a82b3a7b34db46b11d2951107f9458ce19698bc7b29616017c4b9169d575 Finalize the sha2 state and render its lowercase hexadecimal digest.
    fn finish(state: Sha256) -> String {
        format!("{:x}", state.finalize())
    }
    // verus-boundary c0652af4da7e3804bf4c05d2cfc2141494f7872b6695ea597f8d00c6931f8558 Box the supplied publication error without altering it.
    fn reject(reason: &'static str) -> Self::Error {
        reason.into()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (*final(file),r) == measured(*old(file)),
))]
fn sha256<F: Payload>(file: &mut F) -> std::result::Result<(u64, String), F::Error> {
    let (length, state) = file.copy_hash()?;
    Ok((length, F::finish(state)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == match value.encoded() { Ok(data) => Ok(V::digest(data)), Err(e) => Err(e) },
))]
fn key<V: Record>(value: V) -> std::result::Result<String, V::Error> {
    let bytes = value.encode()?;
    Ok(V::hash(&bytes))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (*final(file),r) == authenticated(*old(file),bytes,sha.spec_bytes()),
))]
fn authenticate<F: Payload>(
    file: &mut F,
    bytes: u64,
    sha: &str,
) -> std::result::Result<(), F::Error> {
    if file.length()? != bytes {
        return Err(F::reject(
            "report asset length differs from the publication",
        ));
    }
    let (length, digest) = sha256(file)?;
    if !bind_archive(bytes, sha.as_bytes(), length, digest.as_str().as_bytes()) {
        return Err(F::reject(
            "report asset length or digest differs from the publication",
        ));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn identifier(bytes: Seq<u8>) -> bool {
    bytes.len() > 0 &&
    (forall|i: int| 0 <= i < bytes.len() ==> #[trigger] module_byte(bytes, i)) &&
    (forall|i: int| 0 <= i < bytes.len() && (i == 0 || bytes[i-1] == b'.') ==>
        !(b'0' <= #[trigger] bytes[i] <= b'9'))
}

spec fn matches_source(name: Seq<u8>, path: Seq<u8>) -> bool {
    path.len() == name.len() + ".lean".spec_bytes().len() && path.skip(name.len() as int) == ".lean".spec_bytes()
    && (forall |j:int| 0 <= j < name.len() ==> #[trigger] path[j] ==
        (if name[j] == b'.' { b'/' } else { name[j] }))
}

spec fn lowercase(s:Seq<u8>, n:int)->bool {
    s.len() == n && (forall|j:int| 0 <= j < n ==> lower_hex(#[trigger] s[j]))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == identifier(name.spec_bytes())))]
fn compiler_name(name: &str) -> bool {
    if !module_name(name) {
        return false;
    }
    let bytes = name.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), bytes@ == name.spec_bytes(),
            forall|j: int| 0 <= j < i && (j == 0 || bytes@[j-1] == b'.') ==>
                !(b'0' <= #[trigger] bytes@[j] <= b'9'),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if (i == 0 || bytes[i - 1] == b'.') && b'0' <= bytes[i] && bytes[i] <= b'9' {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == matches_source(module.spec_bytes(), path.spec_bytes())
))]
fn compiler_path(module: &str, path: &str) -> bool {
    let name = module.as_bytes();
    let source = path.as_bytes();
    let suffix = ".lean".as_bytes();
    if source.len() < name.len() || source.len() - name.len() != suffix.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= name.len(), name@ == module.spec_bytes(), source@ == path.spec_bytes(),
            source.len() == name.len() + suffix.len(), suffix@ == ".lean".spec_bytes(),
            forall|j:int| 0 <= j < i ==> #[trigger] source@[j] ==
                (if name@[j] == b'.' { b'/' } else { name@[j] }),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let expected = if name[i] == b'.' { b'/' } else { name[i] };
        if source[i] != expected {
            return false;
        }
        i += 1;
    }
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= suffix.len(), name@ == module.spec_bytes(), source@ == path.spec_bytes(),
            source.len() == name.len() + suffix.len(), suffix@ == ".lean".spec_bytes(),
            forall|j:int| 0 <= j < name.len() ==> #[trigger] source@[j] ==
                (if name@[j] == b'.' { b'/' } else { name@[j] }),
            forall|j:int| 0 <= j < k ==> (#[trigger] suffix@[j]) == source@[name.len() + j],
        decreases suffix.len() - k,
    ))]
    while k < suffix.len() {
        if source[name.len() + k] != suffix[k] {
            #[cfg(verus_keep_ghost)]
            proof! { assert(source@.skip(name.len() as int)[k as int] != suffix@[k as int]); }
            return false;
        }
        k += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(source@.skip(name.len() as int), suffix@); }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prerequisite<P,T,S,L>(r: Request<P,T,S,L>) -> bool {
    let c = r.compiler;
    let module = vstd::utf8::encode_utf8(r.module@);
    identifier(module) && lowercase(vstd::utf8::encode_utf8(c.source@),40)
    && lowercase(vstd::utf8::encode_utf8(c.mathlib@),40)
    && lowercase(vstd::utf8::encode_utf8(r.current@),64)
    && c.schema@ == SCHEMA@ && c.kind@ == "compiler"@
    && c.version@ == "lean-modules-"@ + c.source@
    && matches_source(module, vstd::utf8::encode_utf8(r.source@))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.is_ok() == prerequisite(*request),
    r.is_err() ==> r.unwrap_err()@ == "invalid prerequisite compiler identity or source path"@,
))]
fn validate_compiler<P, T, S, L>(
    request: &Request<P, T, S, L>,
) -> std::result::Result<(), &'static str> {
    let compiler = &request.compiler;
    let invalid = "invalid prerequisite compiler identity or source path";
    if !compiler_name(request.module.as_str())
        || !hex(compiler.source.as_str(), 40)
        || !hex(compiler.mathlib.as_str(), 40)
        || !hex(request.current.as_str(), 64)
    {
        return Err(invalid);
    }
    let mut version = String::new();
    version.push_str("lean-modules-");
    version.push_str(compiler.source.as_str());
    if compiler.schema.as_str() != SCHEMA
        || compiler.kind.as_str() != "compiler"
        || compiler.version.as_str() != version.as_str()
        || !compiler_path(request.module.as_str(), request.source.as_str())
    {
        return Err(invalid);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait LookupCodec: Sized {
    type Release;
    type Value;
    type Error;
    spec fn release(body:Seq<char>) -> Result<Self::Release, Self::Error>;
    spec fn github(body:Seq<char>) -> Option<GitHubError<Self::Value>>;
    spec fn raw(value:Self::Value) -> (Option<u64>,Option<Seq<char>>);
    spec fn parsed(text:Seq<char>) -> Option<u16>;
    spec fn decimal(status:u16) -> Seq<char>;
    spec fn absent(reason:Seq<char>) -> Self::Error;
    spec fn failure(exit:i32, status:Seq<char>, diagnostic:Seq<char>) -> Self::Error;

    fn read_release(body:&str) -> (out:Result<Self::Release, Self::Error>)
        ensures out == Self::release(body@);
    fn read_error(body:&str) -> (out:Option<GitHubError<Self::Value>>)
        ensures out == Self::github(body@);
    fn status(value:&Self::Value) -> (out:(Option<u64>,Option<&str>))
        ensures (out.0, match out.1 { Some(t) => Some(t@), None => None }) == Self::raw(*value);
    fn parse(text:&str) -> (out:Option<u16>) ensures out == Self::parsed(text@);
    fn display(status:u16) -> (out:String) ensures out@ == Self::decimal(status);
    fn unsupported(reason:&'static str) -> (out:Self::Error)
        ensures out == Self::absent(reason@);
    fn failed(exit:i32, status:&str, diagnostic:&str) -> (out:Self::Error)
        ensures out == Self::failure(exit, status@, diagnostic@);
}

spec fn response_code<C: LookupCodec>(value:C::Value) -> Option<u16> {
    let (number,text) = C::raw(value);
    if number.is_some() && number.unwrap() <= u16::MAX {
        Some(number.unwrap() as u16)
    } else if text.is_some() {
        let parsed = C::parsed(text.unwrap());
        if parsed.is_some() && C::decimal(parsed.unwrap()) == text.unwrap() { parsed } else { None }
    } else { None }
}

spec fn companion<C: LookupCodec>(q:ReleaseLookup) -> Result<C::Release, C::Error> {
    let body = match q.body { Some(b) => b@, None => ""@ };
    if q.exit_code == 0 && q.http_status == Some(200u16) {
        C::release(body)
    } else {
        let error = C::github(body);
        if q.exit_code == 1 && q.http_status == Some(404u16) && error.is_some()
            && response_code::<C>(error.unwrap().status) == Some(404u16)
            && vstd::utf8::encode_utf8(error.unwrap().message@) == "Not Found".spec_bytes()
        {
            Err(C::absent("companion report release is missing"@))
        } else {
            let reason = if q.diagnostic@ != ""@ { q.diagnostic@ }
                else if error.is_some() { error.unwrap().message@ }
                else { "missing or invalid GitHub response"@ };
            let status = match q.http_status { Some(n) => C::decimal(n), None => "unavailable"@ };
            Err(C::failure(q.exit_code,status,reason))
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait LookupCodec {
    type Release;
    type Value;
    type Error;
    fn read_release(body: &str) -> std::result::Result<Self::Release, Self::Error>;
    fn read_error(body: &str) -> Option<GitHubError<Self::Value>>;
    fn status(value: &Self::Value) -> (Option<u64>, Option<&str>);
    fn parse(text: &str) -> Option<u16>;
    fn display(status: u16) -> String;
    fn unsupported(reason: &'static str) -> Self::Error;
    fn failed(exit: i32, status: &str, diagnostic: &str) -> Self::Error;
}

#[cfg(not(verus_keep_ghost))]
struct Native;
#[cfg(not(verus_keep_ghost))]
type UploadMap = serde_json::Map<String, Value>;

#[cfg(not(verus_keep_ghost))]
impl LookupCodec for Native {
    type Release = Release<UploadMap>;
    type Value = Value;
    type Error = Box<dyn Error>;
    // verus-boundary 4f64b272f75b4617d4064178f0ec84fb928bc2a68df543e3b3976c7c2c970de8 Decode a Release with serde_json and box its exact JSON error.
    fn read_release(body: &str) -> Result<Release<UploadMap>> {
        Ok(serde_json::from_str(body)?)
    }
    // verus-boundary 0ed970deb6bf554675619a3af310770b6a5ee4d5d614016c3e43b11462a604f1 Decode the original GitHub error with serde_json, preserving its optional status field.
    fn read_error(body: &str) -> Option<GitHubError<Value>> {
        serde_json::from_str(body).ok()
    }
    // verus-boundary 739ed6a1123a19539dc120bb14d646b582c776118b0e3ffb8a023d8c0bec1b32 Project the optional JSON unsigned integer and borrowed string views without coercion.
    fn status(value: &Value) -> (Option<u64>, Option<&str>) {
        (value.as_u64(), value.as_str())
    }
    // verus-boundary a42cd264200357c5f3ccf7736db49d02ce71ff65a019558072d04c78bde4d70a Expose the standard u16 decimal parser result as an option.
    fn parse(text: &str) -> Option<u16> {
        text.parse().ok()
    }
    // verus-boundary eee9d9b3df08245efae73d1dd6538e18ffb9b3e8ce547b0fbea0e3dda7d05849 Render the supplied u16 with the standard decimal formatter.
    fn display(status: u16) -> String {
        status.to_string()
    }
    // verus-boundary 475c11db9c9695a263c1e7989daaa397cc09cd5b05c4d2e0d311e51c911b483c Convert the given static reason to the existing boxed Unsupported type.
    fn unsupported(reason: &'static str) -> Self::Error {
        Unsupported(reason).into()
    }
    // verus-boundary 75dd516e43d26e5f4468c722af57cc44e7d1b0eb2f55995b8fa2a2e5a903595d Format the exact native command status and diagnostic as the original lookup error.
    fn failed(exit: i32, status: &str, diagnostic: &str) -> Self::Error {
        format!(
            "companion report release lookup failed (gh exit {exit}, HTTP {status}): {diagnostic}"
        )
        .into()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures code == response_code::<C>(*value)))]
fn github_status<C: LookupCodec>(value: &C::Value) -> Option<u16> {
    let (number, text) = C::status(value);
    if let Some(n) = number {
        if n <= u16::MAX as u64 {
            return Some(n as u16);
        }
    }
    if let Some(text) = text {
        if let Some(n) = C::parse(text) {
            if text == C::display(n).as_str() {
                return Some(n);
            }
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == companion::<C>(*lookup)))]
fn companion_release<C: LookupCodec>(
    lookup: &ReleaseLookup,
) -> std::result::Result<C::Release, C::Error> {
    let body = match &lookup.body {
        Some(value) => value.as_str(),
        None => "",
    };
    if lookup.exit_code == 0 && matches!(lookup.http_status, Some(200)) {
        return C::read_release(body);
    }
    let error = C::read_error(body);
    if let Some(error) = &error {
        if missing_report_release(
            lookup.exit_code,
            lookup.http_status,
            github_status::<C>(&error.status),
            error.message.as_str().as_bytes(),
        ) {
            return Err(C::unsupported("companion report release is missing"));
        }
    }
    let diagnostic = if lookup.diagnostic.as_str() == "" {
        match &error {
            Some(error) => error.message.as_str(),
            None => "missing or invalid GitHub response",
        }
    } else {
        lookup.diagnostic.as_str()
    };
    let status = match lookup.http_status {
        Some(status) => C::display(status),
        None => "unavailable".to_string(),
    };
    Err(C::failed(lookup.exit_code, status.as_str(), diagnostic))
}

#[cfg(verus_keep_ghost)]
verus! {
trait AssetTable<'a, U:'a>: Sized {
    spec fn entries(self) -> Map<Seq<char>, Asset<U>>;
    fn find_asset(&self,name:&str)->(row:Option<&'a Asset<U>>)
        ensures row.is_some()==self.entries().contains_key(name@),
            row.is_some() ==> *row.unwrap()==self.entries()[name@];
    fn empty() -> (out:Self) ensures out.entries() == Map::empty();
    fn put(&mut self, name:&'a str, asset:&'a Asset<U>) -> (prior:Option<&'a Asset<U>>)
        ensures prior.is_some() == old(self).entries().contains_key(name@),
            final(self).entries() == old(self).entries().insert(name@,*asset);
}

spec fn release_identified<U>(r:Release<U>, tag:TagReference, version:Seq<char>, source:Seq<char>) -> bool {
    !r.draft && !r.prerelease && r.tag_name@ == version && tag.name@ == "refs/tags/"@ + version
        && tag.object.kind@ == "commit"@ && tag.object.sha@ == source
}

spec fn distinct_names<U>(rows:Seq<Asset<U>>, count:int) -> bool {
    forall |i:int, j:int| 0 <= i < j < count ==>
        (#[trigger] rows[i]).name@ != (#[trigger] rows[j]).name@
}

spec fn indexed_assets<U>(rows:Seq<Asset<U>>, count:int, table:Map<Seq<char>,Asset<U>>) -> bool {
    &&& forall|i:int| 0 <= i < count ==> table.contains_key((#[trigger] rows[i]).name@)
            && table[rows[i].name@] == rows[i]
    &&& forall|k:Seq<char>| #[trigger] table.contains_key(k) ==>
            (exists|j:int| 0 <= j < count && (#[trigger] rows[j]).name@ == k)
}
}

#[cfg(not(verus_keep_ghost))]
trait AssetTable<'a, U: 'a>: Sized {
    fn find_asset(&self, name: &str) -> Option<&'a Asset<U>>;
    fn empty() -> Self;
    fn put(&mut self, name: &'a str, asset: &'a Asset<U>) -> Option<&'a Asset<U>>;
}

#[cfg(not(verus_keep_ghost))]
type Assets<'a> = BTreeMap<&'a str, &'a Asset<UploadMap>>;

#[cfg(not(verus_keep_ghost))]
impl<'a> AssetTable<'a, UploadMap> for Assets<'a> {
    // verus-boundary 3c1e779c5fbf37854ed1f50c5ffecd6589fb1126679d1b77b7923b7d11455e13 Borrow the native map value at the supplied asset name without changing its lifetime.
    fn find_asset(&self, name: &str) -> Option<&'a Asset<UploadMap>> {
        self.get(name).copied()
    }
    // verus-boundary 66da03fb23a1fa10c96130d480c5ffcb0eb7a0526d85872cf722696dd6bcb529 Create an empty native BTreeMap for the release asset references.
    fn empty() -> Self {
        BTreeMap::new()
    }
    // verus-boundary 45d30b241809e2620966e193acc7463b4f374c4a594bd6ef8f73acb790558f70 Insert the supplied borrowed name and asset, returning the prior native BTreeMap value.
    fn put(&mut self, name: &'a str, asset: &'a Asset<UploadMap>) -> Option<&'a Asset<UploadMap>> {
        self.insert(name, asset)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    if !release_identified(*release,*reference,version@,source@) {
        r == Err("release does not identify the published source")
    } else if !distinct_names(release.assets@,release.assets.len() as int) {
        r == Err("duplicate release asset")
    } else {
        r.is_ok() && indexed_assets(release.assets@,release.assets.len() as int,r.unwrap().entries())
    }
))]
fn release_assets<'a, U: 'a, M: AssetTable<'a, U>>(
    release: &'a Release<U>,
    reference: &TagReference,
    version: &str,
    source: &str,
) -> std::result::Result<M, &'static str> {
    let invalid = "release does not identify the published source";
    if release.draft || release.prerelease {
        return Err(invalid);
    }
    let mut tag = String::new();
    tag.push_str("refs/tags/");
    tag.push_str(version);
    if release.tag_name.as_str() != version
        || reference.name.as_str() != tag.as_str()
        || reference.object.kind.as_str() != "commit"
        || reference.object.sha.as_str() != source
    {
        return Err(invalid);
    }
    let rows = &release.assets;
    let mut assets = M::empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(), rows@ == release.assets@,
            release_identified(*release,*reference,version@,source@),
            distinct_names(rows@, i as int), indexed_assets(rows@,i as int,assets.entries()),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        let asset = &rows[i];
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Map<Seq<char>, Asset<U>>> = verus_exec_expr!(Ghost(assets.entries()));
        if assets.put(asset.name.as_str(), asset).is_some() {
            #[cfg(verus_keep_ghost)]
            proof! {
                let j=choose|j:int| 0 <= j < i && (#[trigger] rows@[j]).name@ == asset.name@;
                assert(rows@[j].name@ == rows@[i as int].name@);
                assert(!distinct_names(rows@,rows.len() as int));
            }
            return Err("duplicate release asset");
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 0 <= j < i implies (#[trigger] rows@[j]).name@ != asset.name@ by {
                assert(before@.contains_key(rows@[j].name@));
            }
            assert forall|k:Seq<char>| #[trigger] assets.entries().contains_key(k) implies
                (exists|j:int| 0 <= j <= i && (#[trigger] rows@[j]).name@ == k) by {
                if k == asset.name@ { assert(rows@[i as int].name@ == k); }
                else { assert(before@.contains_key(k)); }
            }
        }
        i += 1;
    }
    Ok(assets)
}

#[cfg(verus_keep_ghost)]
verus! {
trait ReportKeys:TargetFields {
    type Data: Record<Error=Self::Error>;
    spec fn local_record(domain:Seq<char>, module:Seq<char>, format:Seq<char>, current:Seq<char>) -> Self::Data;
    fn local(domain:&str, module:&str, format:&str, current:&str) -> (r:Self::Data)
        ensures r == Self::local_record(domain@,module@,format@,current@);
}

spec fn paired<T,S>(c:Index<T,S>,r:Index<T,S>,version:Seq<char>) -> bool {
    r.schema@==c.schema@ && r.kind@=="report"@ && r.version@==version
        && (match r.compiler_version { Some(v) => v@, None => ""@ }) == c.version@
        && r.source@==c.source@ && r.mathlib@==c.mathlib@
}

spec fn encoded_key<V:Record>(value:V) -> Result<String,V::Error> {
    match value.encoded() { Ok(data) => Ok(V::digest(data)), Err(e) => Err(e) }
}

spec fn local_inputs<F: ReportKeys>(fields:F,module:Seq<char>,current:Seq<char>) -> Result<bool,F::Error> {
    let inputs = match fields.lookup("report_inputs"@) {
        Some(value) => F::strings(value),
        None => Err(F::message("missing report target field"@)),
    };
    match inputs {
        Err(e) => Err(e),
        Ok(rows) => {
            let input = F::local_record("report-v1"@,module,FORMAT@,current);
            match encoded_key(input) {
                Err(e) => Err(e),
                Ok(expected) => {
                    if rows.len() != 1 || rows[0]@ != module { Ok(false) }
                    else { match required_text(&fields,"key"@) {
                        Err(e) => Err(F::message(e@)),
                        Ok(k) => Ok(expected@ == k@),
                    }}
                }
            }
        }
    }
}

spec fn compiler_id<F:TargetFields>(t:&Target<F>) -> Result<&str,&'static str> {
    match t.fields.lookup("compiler_input"@) {
        None => required_text(&t.fields, "key"@),
        Some(value) => match F::string(value) {
            Some(input) => Ok(input),
            None => Err("invalid compiler input"),
        },
    }
}

spec fn exact_target<F:TargetFields>(c:Target<F>,r:Target<F>,current:Seq<char>)->Result<(),&'static str>{
    match required_text(&r.fields,"compiler_input"@) {
        Err(e)=>Err(e),
        Ok(input)=>match compiler_id(&c) {
            Err(e)=>Err(e),
            Ok(actual)=>if c.shard@==r.shard@ && current==input@ && current==actual@ {
                Ok(())
            } else { Err("report differs from the admitted compiler target") },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ReportKeys: TargetFields {
    type Data: Record<Error = Self::Error>;
    fn local(domain: &str, module: &str, format: &str, current: &str) -> Self::Data;
}

#[cfg(not(verus_keep_ghost))]
impl ReportKeys for JsonFields {
    type Data = Value;
    // verus-boundary 2f33f5309fa461c4accd4e0a901a16b3e80424b5d48bfa1ba18e041324511af3 Construct the fixed report JSON tuple, preserving null, nesting and the two module occurrences.
    fn local(domain: &str, module: &str, format: &str, current: &str) -> Value {
        json!([domain, module, format, null, [[module, current]]])
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok == paired(*compiler,*report,version@)))]
fn paired_publication<T, S>(compiler: &Index<T, S>, report: &Index<T, S>, version: &str) -> bool {
    let parent = match &report.compiler_version {
        Some(v) => v.as_str(),
        None => "",
    };
    report.schema.as_str() == compiler.schema.as_str()
        && report.kind.as_str() == "report"
        && report.version.as_str() == version
        && parent == compiler.version.as_str()
        && report.source.as_str() == compiler.source.as_str()
        && report.mathlib.as_str() == compiler.mathlib.as_str()
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r == local_inputs(target.fields,module@,current@)))]
fn local_report<F: ReportKeys>(
    target: &Target<F>,
    module: &str,
    current: &str,
) -> std::result::Result<bool, F::Error> {
    let inputs = target.report_inputs()?;
    let expected_key = key(F::local("report-v1", module, FORMAT, current))?;
    if inputs.len() != 1 || inputs[0].as_str() != module {
        return Ok(false);
    }
    match target.text("key") {
        Err(e) => Err(F::error(e)),
        Ok(k) => Ok(expected_key.as_str() == k),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r == exact_target(*compiler,*report,current@)))]
fn paired_target<F: TargetFields>(
    compiler: &Target<F>,
    report: &Target<F>,
    current: &str,
) -> std::result::Result<(), &'static str> {
    let input = report.text("compiler_input")?;
    let expected = compiler.compiler_input()?;
    if compiler.shard.as_str() != report.shard.as_str() || input != current || expected != current {
        return Err("report differs from the admitted compiler target");
    }
    Ok(())
}

type Row<'a, F> = (&'a str, &'a Target<F>);
type Pair<'a> = [&'a str; 2];

#[cfg(verus_keep_ghost)]
verus! {
type KeyPairs = Seq<(Seq<char>,Seq<char>)>;
spec fn pairs_view(rows:Seq<Pair>) -> KeyPairs {
    rows.map(|i:int, row:Pair| (row@[0]@,row@[1]@))
}
spec fn keys_for<F:TargetFields>(members:Seq<Row<F>>,out:KeyPairs) -> Result<KeyPairs,&'static str>
    decreases members.len(),
{
    if members.len()==0 { Ok(out) }
    else {
        let (name, target) = members[0];
        match required_text(&target.fields,"key"@) {
            Err(e) => Err(e),
            Ok(k) => keys_for(members.drop_first(),out.push((name@,k@))),
        }
    }
}
spec fn listed<F>(rows:Seq<Row<F>>, names:Seq<String>) -> bool {
    rows.len() == names.len() && forall|i:int| 0 <= i < rows.len() ==>
        (#[trigger] rows[i]).0@ == names[i]@
}
spec fn same_shard<F,S>(rows:Seq<Row<F>>,shard:Shard<S>,fp:Seq<char>,key:Seq<char>) -> bool {
    listed(rows,shard.members@) && shard.fingerprint@ == fp && shard.artifact_kind@ == "report"@
        && shard.key@ == key + "-report"@ && shard.asset@ == key + "-report"@
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (match r { Ok(v)=>Ok(pairs_view(v@)), Err(e)=>Err(e) }) == keys_for(members@,Seq::empty()),
))]
fn member_keys<'a, F: TargetFields>(
    members: &[Row<'a, F>],
) -> std::result::Result<Vec<Pair<'a>>, &'static str> {
    let mut out = Vec::with_capacity(members.len());
    #[cfg(verus_keep_ghost)]
    proof! { assert(members@.skip(0) == members@); vstd::assert_seqs_equal!(pairs_view(out@), Seq::empty()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant out.len() <= members.len(), keys_for(members@,Seq::empty()) ==
            keys_for(members@.skip(out.len() as int),pairs_view(out@)),
        decreases members.len() - out.len(),
    ))]
    while out.len() < members.len() {
        let i = out.len();
        #[cfg(verus_keep_ghost)]
        proof! { assert(members@.skip(i as int).drop_first()==members@.skip(i+1)); }
        let (name, target) = members[i];
        let k = target.text("key")?;
        #[cfg(verus_keep_ghost)]
        let prefix: Ghost<KeyPairs> = verus_exec_expr!(Ghost(pairs_view(out@)));
        out.push([name, k]);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(pairs_view(out@),prefix@.push((name@,k@)));}
    }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok == listed(rows@,names@)))]
fn ordered_names<F>(rows: &[Row<F>], names: &[String]) -> bool {
    if rows.len() != names.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i <= rows.len(), rows.len()==names.len(),
            forall|j:int|0<=j<i ==> (#[trigger] rows@[j]).0@ == names@[j]@,
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        if rows[i].0 != names[i].as_str() {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == same_shard(rows@,*shard,fp@,key@)
))]
fn report_shard<F, S>(rows: &[Row<F>], shard: &Shard<S>, fp: &str, key: &str) -> bool {
    let mut expected = String::new();
    expected.push_str(key);
    expected.push_str("-report");
    ordered_names(rows, &shard.members)
        && shard.fingerprint.as_str() == fp
        && shard.artifact_kind.as_str() == "report"
        && shard.key.as_str() == expected.as_str()
        && shard.asset.as_str() == expected.as_str()
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn member_present(names:Seq<String>,name:Seq<char>) -> bool {
    exists|i:int| 0 <= i < names.len() && (#[trigger] names[i])@ == name
}

spec fn member_pair<F:TargetFields>(name:&str,r:Target<F>,c:Option<&Target<F>>,shard:CompilerShard,physical:Seq<char>)
    -> Result<(),&'static str>
{
    let fail=Err("report shard member differs from the paired compiler");
    let bytes=name.spec_bytes();
    match c {
        None => Err("missing paired compiler member"),
        Some(row) => if bytes.len()==0 || !(forall|i:int| 0<=i<bytes.len() ==> #[trigger] module_byte(bytes,i)) {
            fail
        } else {
            match required_text(&r.fields,"key"@) {
                Err(e)=>Err(e),
                Ok(k)=> if !lowercase(k.spec_bytes(),64) || !member_present(shard.members@,name@) {fail}
                        else {match compiler_id(row) {
                            Err(e)=>Err(e),
                            Ok(input)=>match required_text(&r.fields,"compiler_input"@) {
                                Err(e)=>Err(e),
                                Ok(other)=>if physical==row.shard@ && input@==other@ { Ok(()) } else { fail },
                            },
                        }},
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==member_present(names@,name@)))]
fn includes_member(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(), forall|j:int|0<=j<i ==> (#[trigger] names@[j])@!=name@,
        decreases names.len()-i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==member_pair(name,*target,compiler_target,*compiler_shard,physical@)))]
fn paired_member<F: TargetFields>(
    name: &str,
    target: &Target<F>,
    compiler_target: Option<&Target<F>>,
    compiler_shard: &CompilerShard,
    physical: &str,
) -> std::result::Result<(), &'static str> {
    let Some(row) = compiler_target else {
        return Err("missing paired compiler member");
    };
    let invalid = "report shard member differs from the paired compiler";
    if !module_name(name)
        || !hex(target.text("key")?, 64)
        || !includes_member(&compiler_shard.members, name)
    {
        return Err(invalid);
    }
    let expected = row.compiler_input()?;
    let observed = target.text("compiler_input")?;
    if physical != row.shard.as_str() || expected != observed {
        return Err(invalid);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait Targets<'a, F:'a>:Sized {
    type Iter;
    spec fn at(&'a self,name:Seq<char>) -> Option<&'a Target<F>>;
    spec fn rows(&'a self) -> Seq<Row<'a,F>>;
    spec fn remaining(iter:Self::Iter) -> Seq<Row<'a,F>>;
    fn target(&'a self,name:&str) -> (t:Option<&'a Target<F>>)
        ensures t == self.at(name@);
    fn iter_rows(&'a self) -> (iter:Self::Iter)
        ensures Self::remaining(iter) == self.rows();
    fn next_row(iter:&mut Self::Iter) -> (r:Option<Row<'a,F>>)
        ensures ({
            let all = Self::remaining(*old(iter));
            if all.len()==0 {r.is_none() && Self::remaining(*final(iter)).len()==0}
            else { r==Some(all[0]) && Self::remaining(*final(iter))==all.drop_first() }
        });
}
spec fn in_shard<'a,F>(rows:Seq<Row<'a,F>>,key:Seq<char>,out:Seq<Row<'a,F>>) -> Seq<Row<'a,F>>
    decreases rows.len(),
{
    if rows.len()==0 { out }
    else {
        let row=rows[0];
        in_shard(rows.drop_first(),key,if row.1.shard@==key {out.push(row)} else {out})
    }
}

spec fn validated_members<'a,F:TargetFields+'a,T:Targets<'a,F>>(rows:Seq<Row<'a,F>>,compiler:&'a T,shard:CompilerShard,physical:Seq<char>) -> Result<(),&'static str>
    decreases rows.len(),
{
    if rows.len()==0 {Ok(())}
    else {
        let (name,target)=rows[0];
        match member_pair(name,*target,compiler.at(name@),shard,physical) {
            Err(e)=>Err(e),
            Ok(())=>validated_members(rows.drop_first(),compiler,shard,physical),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Targets<'a, F: 'a> {
    type Iter;
    fn target(&'a self, name: &str) -> Option<&'a Target<F>>;
    fn iter_rows(&'a self) -> Self::Iter;
    fn next_row(iter: &mut Self::Iter) -> Option<Row<'a, F>>;
}

#[cfg(not(verus_keep_ghost))]
impl<'a, F: 'a> Targets<'a, F> for BTreeMap<String, Target<F>> {
    type Iter = std::collections::btree_map::Iter<'a, String, Target<F>>;
    // verus-boundary ebe8d47163987c743f2111c9158683c58e71cc5043b60e68d5503fce1c659736 Borrow the target for the supplied exact name from the native BTreeMap.
    fn target(&'a self, name: &str) -> Option<&'a Target<F>> {
        self.get(name)
    }
    // verus-boundary d05a44d3eac70bcf6ffd8d1375d0ee6a86e06d16daba2e17f2ffc8dd3966d05d Start the native map iterator in ascending key order without materializing a second table.
    fn iter_rows(&'a self) -> Self::Iter {
        self.iter()
    }
    // verus-boundary 745e5f5bf5de067ba58a62aed175fa672f2f3961c041e71b5b4ade09424eb1c8 Advance the native iterator once and borrow the original name as str and its target.
    fn next_row(iter: &mut Self::Iter) -> Option<Row<'a, F>> {
        iter.next().map(|(name, target)| (name.as_str(), target))
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==in_shard(targets.rows(),physical@,Seq::empty())))]
fn shard_members<'a, F: 'a, T: Targets<'a, F>>(targets: &'a T, physical: &str) -> Vec<Row<'a, F>> {
    let mut iter = targets.iter_rows();
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant in_shard(T::remaining(iter),physical@,out@)==in_shard(targets.rows(),physical@,Seq::empty()),
        decreases T::remaining(iter).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<Row<'a, F>>> = verus_exec_expr!(Ghost(T::remaining(iter)));
        let Some(row) = T::next_row(&mut iter) else {
            return out;
        };
        #[cfg(verus_keep_ghost)]
        proof! {assert(before@[0]==row);}
        if row.1.shard.as_str() == physical {
            out.push(row);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==validated_members(members@,compiler,*shard,physical@)))]
fn validate_members<'a, F: TargetFields + 'a, T: Targets<'a, F>>(
    members: &[Row<'a, F>],
    compiler: &'a T,
    shard: &CompilerShard,
    physical: &str,
) -> std::result::Result<(), &'static str> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(members@.skip(0)==members@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),validated_members(members@,compiler,*shard,physical@)==
            validated_members(members@.skip(i as int),compiler,*shard,physical@),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! { assert(members@.skip(i as int).drop_first()==members@.skip(i+1)); }
        let (name, target) = members[i];
        paired_member(name, target, compiler.target(name), shard, physical)?;
        i += 1;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait Catalog: ReportKeys + Sized {
    spec fn fallback(reason:Seq<char>)->Self::Error;
    spec fn compiler_row(v:&Self::Value)->Result<CompilerShard,Self::Error>;
    spec fn report_row(v:&Self::Value)->Result<Shard<Self>,Self::Error>;
    spec fn record_for(schema:Seq<char>,kind:Seq<char>,mathlib:Seq<char>,pairs:KeyPairs)->Self::Data;
    fn unsupported(reason:&'static str)->(e:Self::Error) ensures e==Self::fallback(reason@);
    fn compiler(v:&Self::Value)->(r:Result<CompilerShard,Self::Error>) ensures r==Self::compiler_row(v);
    fn report(v:&Self::Value)->(r:Result<Shard<Self>,Self::Error>) ensures r==Self::report_row(v);
    fn record(schema:&str,kind:&str,mathlib:&str,pairs:&[Pair])->(r:Self::Data)
        ensures r==Self::record_for(schema@,kind@,mathlib@,pairs_view(pairs@));
}

spec fn fingerprint_check<'a,F:Catalog+'a,T:Targets<'a,F>>(compiler:&'a Index<T,F>,report:&'a Index<T,F>,
    physical:Seq<char>,tool:CompilerShard,shard:Shard<F>) -> Result<Shard<F>,F::Error> {
    let rows = in_shard(report.targets.rows(),physical,Seq::empty());
    match keys_for(rows,Seq::empty()) {
        Err(e)=>Err(F::message(e@)),
        Ok(pairs)=>match encoded_key(F::record_for(compiler.schema@,"report"@,compiler.mathlib@,pairs)) {
            Err(e)=>Err(e),
            Ok(fp)=> if !same_shard(rows,shard,fp@,tool.key@) {
                Err(F::message("report shard differs from compiler membership or fingerprint"@))
            } else {
                match validated_members(rows,&compiler.targets,tool,physical) {
                    Err(e)=>Err(F::message(e@)),
                    Ok(())=>Ok(shard),
                }
            },
        },
    }
}

spec fn read_rows<'a,F:Catalog+'a,T:Targets<'a,F>>(compiler:&'a Index<T,F>,report:&'a Index<T,F>,physical:Seq<char>) -> Result<Shard<F>,F::Error> {
    match compiler.shards.lookup(physical) {
        None=>Err(F::message("missing paired compiler shard"@)),
        Some(c)=>match F::compiler_row(c){
            Err(e)=>Err(e),
            Ok(tool)=>match report.shards.lookup(physical){
                None=>Err(F::message("missing report shard"@)),
                Some(r)=>match F::report_row(r) {
                    Err(e)=>Err(e),
                    Ok(shard)=>fingerprint_check(compiler,report,physical,tool,shard),
                },
            },
        },
    }
}

spec fn paired_result<'a,P,F:Catalog+'a,T:Targets<'a,F>,L>(req:&'a Request<P,T,F,L>,report:&'a Index<T,F>,version:Seq<char>) -> Result<Shard<F>,F::Error> {
    let compiler=&req.compiler;
    if !paired(*compiler,*report,version) {Err(F::message("unpaired report publication"@))}
    else {
        match report.targets.at(req.module@) {
            None=>Err(F::fallback("module needs the report selection reader"@)),
            Some(target)=>match local_inputs(target.fields,req.module@,req.current@) {
                Err(e)=>Err(e),
                Ok(false)=>Err(F::fallback("module has additional report inputs"@)),
                Ok(true)=>match compiler.targets.at(req.module@){
                    None=>Err(F::message("missing compiler target"@)),
                    Some(row)=>match exact_target(*row,*target,req.current@) {
                        Err(e)=>Err(F::message(e@)),
                        Ok(())=>read_rows(compiler,report,row.shard@),
                    },
                },
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Catalog: ReportKeys + Sized {
    fn unsupported(reason: &'static str) -> Self::Error;
    fn compiler(v: &Self::Value) -> std::result::Result<CompilerShard, Self::Error>;
    fn report(v: &Self::Value) -> std::result::Result<Shard<Self>, Self::Error>;
    fn record(schema: &str, kind: &str, mathlib: &str, pairs: &[Pair]) -> Self::Data;
}

#[cfg(not(verus_keep_ghost))]
impl Catalog for JsonFields {
    // verus-boundary 1230a0e649e0037ec066476eca95f5cf990682c70fe08424bf35dfe9323b349f Box the supplied fallback message in the original Unsupported error type.
    fn unsupported(reason: &'static str) -> Box<dyn Error> {
        Unsupported(reason).into()
    }
    // verus-boundary 81e29f2fe1272af147b0fd2996923bbf382b4603a52cebd04f4b77b016fd3aa1 Deserialize the selected JSON row using the original compiler shard schema and serde diagnostics.
    fn compiler(v: &Value) -> Result<CompilerShard> {
        Ok(CompilerShard::deserialize(v)?)
    }
    // verus-boundary dc6e05123797bf1ae82a16995be82a607974d37dd74524664cfafed53b8abcd0 Deserialize the selected JSON row as a report shard including flattened archive fields.
    fn report(v: &Value) -> Result<Shard<Self>> {
        Ok(Shard::deserialize(v)?)
    }
    // verus-boundary ed1b2d7c06868b85a08acc0f454e75b7d0aa8b77b2b54758c7f41538e00c6d85 Encode the fixed nested fingerprint tuple as JSON with the supplied schema, kind, mathlib and ordered pairs.
    fn record(schema: &str, kind: &str, mathlib: &str, pairs: &[Pair]) -> Value {
        json!([[schema, kind], mathlib, pairs])
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==fingerprint_check(compiler,report,physical@,*tool,shard)))]
fn match_shard<'a, F: Catalog + 'a, T: Targets<'a, F>>(
    compiler: &'a Index<T, F>,
    report: &'a Index<T, F>,
    physical: &str,
    tool: &CompilerShard,
    shard: Shard<F>,
) -> std::result::Result<Shard<F>, F::Error> {
    let members = shard_members(&report.targets, physical);
    let pairs = match member_keys(&members) {
        Err(e) => return Err(F::error(e)),
        Ok(keys) => keys,
    };
    let fingerprint = key(F::record(
        compiler.schema.as_str(),
        "report",
        compiler.mathlib.as_str(),
        &pairs,
    ))?;
    if !report_shard(&members, &shard, fingerprint.as_str(), tool.key.as_str()) {
        return Err(F::error(
            "report shard differs from compiler membership or fingerprint",
        ));
    }
    if let Err(e) = validate_members(&members, &compiler.targets, tool, physical) {
        return Err(F::error(e));
    }
    Ok(shard)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==read_rows(compiler,report,physical@)))]
fn catalog_shard<'a, F: Catalog + 'a, T: Targets<'a, F>>(
    compiler: &'a Index<T, F>,
    report: &'a Index<T, F>,
    physical: &str,
) -> std::result::Result<Shard<F>, F::Error> {
    let Some(raw) = compiler.shards.get(physical) else {
        return Err(F::error("missing paired compiler shard"));
    };
    let tool = F::compiler(raw)?;
    let Some(raw) = report.shards.get(physical) else {
        return Err(F::error("missing report shard"));
    };
    let shard = F::report(raw)?;
    match_shard(compiler, report, physical, &tool, shard)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==paired_result(request,report,version@)))]
fn paired_shard<'a, P, F: Catalog + 'a, T: Targets<'a, F>, L>(
    request: &'a Request<P, T, F, L>,
    report: &'a Index<T, F>,
    version: &str,
) -> std::result::Result<Shard<F>, F::Error> {
    let compiler = &request.compiler;
    let module = request.module.as_str();
    if !paired_publication(compiler, report, version) {
        return Err(F::error("unpaired report publication"));
    }
    let Some(target) = report.targets.target(module) else {
        return Err(F::unsupported("module needs the report selection reader"));
    };
    if !local_report(target, module, request.current.as_str())? {
        return Err(F::unsupported("module has additional report inputs"));
    }
    let Some(row) = compiler.targets.target(module) else {
        return Err(F::error("missing compiler target"));
    };
    if let Err(e) = paired_target(row, target, request.current.as_str()) {
        return Err(F::error(e));
    }
    catalog_shard(compiler, report, row.shard.as_str())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out@[0]@ == "lean-inspector/modules/"@ + module@ + ".zip"@,
    out@[1]@ == out@[0]@ + ".hash"@,
    out@[2]@ == out@[0]@ + ".trace"@,
))]
fn paths(module: &str) -> [String; 3] {
    let mut zip = String::new();
    zip.push_str("lean-inspector/modules/");
    zip.push_str(module);
    zip.push_str(".zip");
    let mut hash = zip.clone();
    hash.push_str(".hash");
    let mut trace = zip.clone();
    trace.push_str(".trace");
    [zip, hash, trace]
}

#[cfg(verus_keep_ghost)]
verus! {
trait Archive: Sized {
    type Manifest;
    type Error;
    spec fn loaded(self, path:Seq<char>) -> (Self,Result<Self::Manifest,Self::Error>);
    spec fn size(rows:Self::Manifest) -> nat;
    spec fn member(rows:Self::Manifest, name:Seq<char>) -> Option<ManifestRow>;
    spec fn ordered(row:ManifestRow) -> Seq<Seq<char>>;
    spec fn visited(self, root:Seq<char>, file:Seq<char>) -> (Self,Result<(),Self::Error>);
    spec fn rejected(reason:Seq<char>) -> Self::Error;

    fn load(&mut self, path:&str)->(r:Result<Self::Manifest,Self::Error>)
        ensures (*final(self),r) == old(self).loaded(path@);
    fn count(rows:&Self::Manifest)->(n:usize) ensures n == Self::size(*rows);
    fn get<'a>(rows:&'a Self::Manifest, name:&str)->(r:Option<&'a ManifestRow>)
        ensures (match r { Some(row) => Some(*row), None => None }) == Self::member(*rows,name@);
    fn sorted(row:&ManifestRow)->(r:[&str;3])
        ensures seq![r@[0]@,r@[1]@,r@[2]@] == Self::ordered(*row);
    fn visit(&mut self,root:&str,path:&str)->(r:Result<(),Self::Error>)
        ensures (*final(self),r) == old(self).visited(root@,path@);
    fn reject(reason:&'static str)->(r:Self::Error)
        ensures r == Self::rejected(reason@);
}

spec fn owner_files(module:Seq<char>) -> Seq<Seq<char>> {
    let zip="lean-inspector/modules/"@ + module + ".zip"@;
    seq![zip,zip+".hash"@,zip+".trace"@]
}
spec fn checked_files<A:Archive>(io:A, name:Seq<char>, row:Option<ManifestRow>) -> (A,Result<(),A::Error>) {
    let files = owner_files(name);
    match row {
        None => (io,Err(A::rejected("report archive members differ from the index"@))),
        Some(r) if !r.report || A::ordered(r) != files =>
            (io,Err(A::rejected("report archive paths differ from module ownership"@))),
        Some(_) => match io.visited("report"@,files[0]) {
            (a,Err(e)) => (a,Err(e)),
            (a,Ok(())) => match a.visited("report"@,files[1]) {
                (b,Err(e)) => (b,Err(e)),
                (b,Ok(())) => b.visited("report"@,files[2]),
            },
        }
    }
}

spec fn checked_members<A:Archive>(io:A,rows:A::Manifest,names:Seq<String>,target:Seq<char>)
    -> (A,Result<Seq<Seq<char>>,A::Error>)
    decreases names.len(),
{
    if names.len() == 0 {
        (io, match A::member(rows,target) {
            None => Err(A::rejected("requested module absent from report archive"@)),
            Some(row) => Ok(seq![row.paths@[0]@,row.paths@[1]@,row.paths@[2]@]),
        })
    } else {
        match checked_files(io,names[0]@,A::member(rows,names[0]@)) {
            (next,Err(e)) => (next,Err(e)),
            (next,Ok(())) => checked_members(next,rows,names.drop_first(),target),
        }
    }
}

spec fn checked_archive<A:Archive>(io:A,names:Seq<String>,target:Seq<char>,count:u64)
    -> (A,Result<Seq<Seq<char>>,A::Error>) {
    match io.loaded("report/shard-members.json"@) {
        (next, Err(e)) => (next,Err(e)),
        (next, Ok(rows)) if A::size(rows) != names.len() || count != 1+3*names.len() =>
            (next,Err(A::rejected("report archive members differ from the index"@))),
        (next, Ok(rows)) => checked_members(next,rows,names,target),
    }
}

spec fn returned_files<E>(r:Result<[String;3],E>) -> Result<Seq<Seq<char>>,E> {
    match r { Err(e) => Err(e), Ok(p) => Ok(seq![p@[0]@,p@[1]@,p@[2]@]) }
}
}

#[cfg(not(verus_keep_ghost))]
trait Archive {
    type Manifest;
    type Error;
    fn load(&mut self, path: &str) -> std::result::Result<Self::Manifest, Self::Error>;
    fn count(rows: &Self::Manifest) -> usize;
    fn get<'a>(rows: &'a Self::Manifest, name: &str) -> Option<&'a ManifestRow>;
    fn sorted(row: &ManifestRow) -> [&str; 3];
    fn visit(&mut self, root: &str, path: &str) -> std::result::Result<(), Self::Error>;
    fn reject(reason: &'static str) -> Self::Error;
}

#[cfg(not(verus_keep_ghost))]
struct Staged<'a>(&'a Path);

#[cfg(not(verus_keep_ghost))]
impl Archive for Staged<'_> {
    type Manifest = BTreeMap<String, ManifestRow>;
    type Error = Box<dyn Error>;
    // verus-boundary 1e0bce1fc76b1d5fdc85da4cabee52f117acc94bac7699884616df1001fcf142 Pass the original manifest location to the verified regular file JSON reader.
    fn load(&mut self, path: &str) -> Result<Self::Manifest> {
        read(location(self.0, Path::new(path)))
    }
    // verus-boundary 913bf794d6a564e11e4825085bc43b9ba6f2744020aa22118debffd406e5edaf Return the exact native BTreeMap entry count.
    fn count(rows: &Self::Manifest) -> usize {
        rows.len()
    }
    // verus-boundary d78a649ae6f07f4046a032349358474c3dac6e76c4418bbdb68c5379d1db9dea Borrow the original manifest row by its exact module name.
    fn get<'a>(rows: &'a Self::Manifest, name: &str) -> Option<&'a ManifestRow> {
        rows.get(name)
    }
    // verus-boundary 5ab252a8656d9ad5e7f6b79e9ec2d9e5cde2b3883f6ff2c17bfbe9d9c2eb25bd Project the three borrowed manifest strings in the original Rust str sort order.
    fn sorted(row: &ManifestRow) -> [&str; 3] {
        let mut actual = row.paths.each_ref().map(String::as_str);
        actual.sort_unstable();
        actual
    }
    // verus-boundary 79b530fd0280472321fbbb1b392003a3c4e375535bcde5c99df72e41f6da75bf Forward the joined report path to regular and discard the opened handle on success.
    fn visit(&mut self, root: &str, path: &str) -> Result<()> {
        regular(location(self.0, &Path::new(root).join(path)))?;
        Ok(())
    }
    // verus-boundary c0652af4da7e3804bf4c05d2cfc2141494f7872b6695ea597f8d00c6931f8558 Box the original archive diagnostic unchanged.
    fn reject(reason: &'static str) -> Self::Error {
        reason.into()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),r) == checked_files(*old(io),name@,A::member(*rows,name@)),
))]
fn check_files<A: Archive>(
    io: &mut A,
    rows: &A::Manifest,
    name: &str,
) -> std::result::Result<(), A::Error> {
    let Some(row) = A::get(rows, name) else {
        return Err(A::reject("report archive members differ from the index"));
    };
    let expected = paths(name);
    let actual = A::sorted(row);
    #[cfg(verus_keep_ghost)]
    proof! {
        if actual@[0]@ == expected@[0]@ && actual@[1]@ == expected@[1]@ && actual@[2]@ == expected@[2]@ {
            vstd::assert_seqs_equal!(A::ordered(*row),owner_files(name@));
        }
    }
    if !row.report
        || expected[0].as_str() != actual[0]
        || expected[1].as_str() != actual[1]
        || expected[2].as_str() != actual[2]
    {
        return Err(A::reject(
            "report archive paths differ from module ownership",
        ));
    }
    io.visit("report", expected[0].as_str())?;
    io.visit("report", expected[1].as_str())?;
    io.visit("report", expected[2].as_str())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),returned_files(r)) == checked_archive(*old(io),names@,module@,count),
))]
fn archive_paths<A: Archive>(
    io: &mut A,
    module: &str,
    names: &[String],
    count: u64,
) -> std::result::Result<[String; 3], A::Error> {
    let manifest = io.load("report/shard-members.json")?;
    if !bind_archive_members(names.len(), A::count(&manifest), count) {
        return Err(A::reject("report archive members differ from the index"));
    }
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(names@.skip(0) == names@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i <= names.len(),
            checked_archive(*old(io),names@,module@,count) == checked_members(*io,manifest,names@.skip(i as int),module@),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(names@.skip(i as int).drop_first()==names@.skip(i+1));}
        check_files(io, &manifest, names[i].as_str())?;
        i += 1;
    }
    let Some(row) = A::get(&manifest, module) else {
        return Err(A::reject("requested module absent from report archive"));
    };
    Ok([
        row.paths[0].clone(),
        row.paths[1].clone(),
        row.paths[2].clone(),
    ])
}

#[cfg(not(verus_keep_ghost))]
use report_glob::matches_glob;

#[cfg(verus_keep_ghost)]
verus! {
trait Matching: LookupCodec {
    spec fn invalid(pattern: Seq<char>) -> Self::Error;
    fn matches(pattern:&str,source:&str) -> (r:Result<bool,Self::Error>)
        ensures r == match crate::report_glob::recognized(vstd::utf8::encode_utf8(pattern@), vstd::utf8::encode_utf8(source@)) {
            Some(b) => Ok(b), None => Err(Self::invalid(pattern@)),
        };
}

spec fn matched<C:Matching>(p:Seq<char>,source:Seq<char>) -> Result<bool,C::Error> {
    match crate::report_glob::recognized(vstd::utf8::encode_utf8(p), vstd::utf8::encode_utf8(source)) {
        Some(b) => Ok(b),
        None => Err(C::invalid(p)),
    }
}

spec fn evaluated<C:Matching>(inc:Seq<Include>, exc:Seq<String>, source:Seq<char>,
    includes:Seq<bool>, excludes:Seq<bool>) -> Result<(),C::Error>
    decreases inc.len()+exc.len(),
{
    if inc.len() > 0 {
        match matched::<C>(inc[0].pattern@,source) {
            Err(e) => Err(e),
            Ok(b) => evaluated::<C>(inc.drop_first(),exc,source,includes.push(b),excludes),
        }
    } else if exc.len() > 0 {
        match matched::<C>(exc[0]@,source) {
            Err(e) => Err(e),
            Ok(b) => evaluated::<C>(inc,exc.drop_first(),source,includes,excludes.push(b)),
        }
    } else if (exists|i:int| 0 <= i < includes.len() && #[trigger] includes[i])
       && !(exists|j:int| 0 <= j < excludes.len() && #[trigger] excludes[j]) {
        Ok(())
    } else {
        Err(C::absent("module is outside the checkout report selection"@))
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Matching: LookupCodec {
    fn matches(pattern: &str, source: &str) -> std::result::Result<bool, Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
impl Matching for Native {
    // verus-boundary 4a75ac47d6d02f2b6c21f07c3c2a2496692854d09bd2724d938609b7d6d2cf2d Forward both strings unchanged to the existing report_glob reader and preserve its quoted error.
    fn matches(pattern: &str, source: &str) -> Result<bool> {
        matches_glob(pattern, source)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    r == match selection {
        Err(e) => Err(e),
        Ok(s) => evaluated::<C>(s.report_modules.include@,s.report_modules.exclude@,
            source@,Seq::empty(),Seq::empty()),
    },
))]
fn select_module<C: Matching>(
    selection: std::result::Result<ReportSelection, C::Error>,
    source: &str,
) -> std::result::Result<(), C::Error> {
    let patterns = selection?.report_modules;
    let mut includes = Vec::with_capacity(patterns.include.len());
    let mut excludes = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof! { assert(patterns.include@.skip(0) == patterns.include@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant selection == Ok(ReportSelection{report_modules:patterns}),
            includes.len() <= patterns.include.len(), excludes.len()==0,
            evaluated::<C>(patterns.include@,patterns.exclude@,source@,Seq::empty(),Seq::empty()) ==
            evaluated::<C>(patterns.include@.skip(includes.len() as int),patterns.exclude@,source@,includes@,excludes@),
        decreases patterns.include.len()-includes.len(),
    ))]
    while includes.len() < patterns.include.len() {
        let i = includes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(patterns.include@.skip(i as int).drop_first()==patterns.include@.skip(i+1));
        }
        let yes = C::matches(patterns.include[i].pattern.as_str(), source)?;
        includes.push(yes);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(patterns.include@.skip(includes.len() as int)==Seq::<Include>::empty());
        assert(patterns.exclude@.skip(0)==patterns.exclude@);
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant selection == Ok(ReportSelection{report_modules:patterns}),
            excludes.len() <= patterns.exclude.len(),
            evaluated::<C>(patterns.include@,patterns.exclude@,source@,Seq::empty(),Seq::empty()) ==
            evaluated::<C>(Seq::empty(),patterns.exclude@.skip(excludes.len() as int),source@,includes@,excludes@),
        decreases patterns.exclude.len()-excludes.len(),
    ))]
    while excludes.len() < patterns.exclude.len() {
        let j = excludes.len();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(patterns.exclude@.skip(j as int).drop_first()==patterns.exclude@.skip(j+1));
        }
        let yes = C::matches(patterns.exclude[j].as_str(), source)?;
        excludes.push(yes);
    }
    if !selected(&includes, &excludes) {
        return Err(C::unsupported(
            "module is outside the checkout report selection",
        ));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait Input<T>:Sized {
    type Error;
    spec fn line(self) -> (Self,Result<String, Self::Error>);
    spec fn parsed(text:Seq<char>) -> Result<T,Self::Error>;
    fn read_record(&mut self) -> (r:Result<String,Self::Error>)
        ensures (*final(self),r) == old(self).line();
    fn parse_record(text:&str) -> (r:Result<T,Self::Error>)
        ensures r == Self::parsed(text@);
}

trait Output:Sized {
    type Record;
    type Error;
    spec fn written(self, record:Self::Record) -> (Self,Result<(),Self::Error>);
    spec fn flushed(self) -> (Self,Result<(),Self::Error>);
    fn write_record(&mut self, record:Self::Record) -> (r:Result<(),Self::Error>)
        ensures (*final(self),r) == old(self).written(record);
    fn flush_record(&mut self) -> (r:Result<(),Self::Error>)
        ensures (*final(self),r) == old(self).flushed();
}

spec fn received<T,I:Input<T>>(input:I) -> (I,Result<T,I::Error>) {
    let (next,line)=input.line();
    (next,match line {Ok(text) => I::parsed(text@), Err(e) => Err(e)})
}

spec fn sent<O:Output>(output:O,record:O::Record) -> (O,Result<(),O::Error>) {
    let (next,result) = output.written(record);
    match result { Ok(()) => next.flushed(), Err(e) => (next,Err(e)) }
}
}

#[cfg(not(verus_keep_ghost))]
trait Input<T> {
    type Error;
    fn read_record(&mut self) -> std::result::Result<String, Self::Error>;
    fn parse_record(text: &str) -> std::result::Result<T, Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
trait Output {
    type Record;
    type Error;
    fn write_record(&mut self, record: Self::Record) -> std::result::Result<(), Self::Error>;
    fn flush_record(&mut self) -> std::result::Result<(), Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead, T: DeserializeOwned> Input<T> for I {
    type Error = Box<dyn Error>;
    // verus-boundary 298b015594465bd65cf1562af4cdbe9710c196ee23fe15dfe07ed8ab00ad4171 Read a single line with the original BufRead UTF-8 and EOF behavior.
    fn read_record(&mut self) -> Result<String> {
        let mut line = String::new();
        self.read_line(&mut line)?;
        Ok(line)
    }
    // verus-boundary 6f2b55dcf6182d70d6dfa10c0c78c54f8ce93650c7daf55c4d2e7c4ff1974960 Deserialize precisely the supplied line using serde_json.
    fn parse_record(text: &str) -> Result<T> {
        Ok(serde_json::from_str(text)?)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<O: Write> Output for O {
    type Record = Value;
    type Error = Box<dyn Error>;
    // verus-boundary fa58fbfbf6f26731f996fe70bb0c5ce1637dfda97fe21a25e13c4ca0cd52997d Forward one compact JSON value and LF using the native formatted writer.
    fn write_record(&mut self, record: Value) -> Result<()> {
        Ok(writeln!(self, "{record}")?)
    }
    // verus-boundary 44f8a1982dd5b745305b171e0951dbade5718c3b8e2c8ea9728a6b881511323c Forward the native output flush result.
    fn flush_record(&mut self) -> Result<()> {
        Ok(self.flush()?)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(input),r) == received::<T,I>(*old(input)),
))]
fn receive<T, I: Input<T>>(input: &mut I) -> std::result::Result<T, I::Error> {
    let line = input.read_record()?;
    I::parse_record(line.as_str())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(output),r) == sent(*old(output),record),
))]
fn send<O: Output>(output: &mut O, record: O::Record) -> std::result::Result<(), O::Error> {
    output.write_record(record)?;
    output.flush_record()
}

#[cfg_attr(verus_keep_ghost,verus_spec(v=>ensures v@==compiler@+"-report"@))]
fn companion_version(compiler: &str) -> String {
    let mut version = String::new();
    version.push_str(compiler);
    version.push_str("-report");
    version
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn index_candidate<U>(table:Map<Seq<char>,Asset<U>>) -> Result<U,&'static str>{
    let name="index.json"@;
    if table.contains_key(name) && table[name].label.is_some() && table[name].label.unwrap()@=="verified-report-index"@ {
        Ok(table[name].upload)
    } else {
        Err("promotion requires the rolling publication reader")
    }
}

spec fn shard_candidate<U,S>(table:Map<Seq<char>,Asset<U>>,shard:Shard<S>,version:Seq<char>)->Result<U,&'static str>{
    if table.contains_key(shard.asset@) && shard.version@==version {Ok(table[shard.asset@].upload)}
    else {Err("report shard uses a separate publication owner")}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (match r {Ok(u)=>Ok(*u), Err(e)=>Err(e)})==index_candidate(assets.entries())))]
fn index_upload<'a, U: 'a, M: AssetTable<'a, U>>(
    assets: &M,
) -> std::result::Result<&'a U, &'static str> {
    if let Some(asset) = assets.find_asset("index.json") {
        if let Some(label) = &asset.label {
            if label.as_str() == "verified-report-index" {
                return Ok(&asset.upload);
            }
        }
    }
    Err("promotion requires the rolling publication reader")
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (match r {Ok(u)=>Ok(*u), Err(e)=>Err(e)})==shard_candidate(assets.entries(),*shard,version@)))]
fn shard_upload<'a, U: 'a, M: AssetTable<'a, U>, S>(
    assets: &M,
    shard: &Shard<S>,
    version: &str,
) -> std::result::Result<&'a U, &'static str> {
    if let Some(asset) = assets.find_asset(shard.asset.as_str()) {
        if shard.version.as_str() == version {
            return Ok(&asset.upload);
        }
    }
    Err("report shard uses a separate publication owner")
}

#[cfg(verus_keep_ghost)]
verus! {
trait UploadFields:Sized {
    type Error;
    type Digest:DigestText;
    spec fn upload(self)->Result<Upload<Self::Digest>,Self::Error>;
    fn deserialize_upload(&self)->(r:Result<Upload<Self::Digest>,Self::Error>)
        ensures r==self.upload();
}

trait ArchiveFields:Catalog {
    spec fn number(value:&Self::Value)->Option<u64>;
    fn as_u64(value:&Self::Value)->(n:Option<u64>) ensures n==Self::number(value);
}

spec fn archive_length<F:ArchiveFields>(fields:&F) -> Option<u64>{
    match fields.lookup("bytes"@) {None=>None,Some(v)=>F::number(v)}
}

spec fn archive_digest<F:ArchiveFields>(fields:&F) -> Option<&str>{
    match fields.lookup("sha256"@) {None=>None,Some(v)=>F::string(v)}
}

spec fn descriptor<F:ArchiveFields,U:UploadFields<Error=F::Error>>(fields:&F,raw:U)->Result<(u64,u64,&str),F::Error>{
    match archive_length(fields) {
        None=>Err(F::message("invalid report shard length"@)),
        Some(bytes)=>match archive_digest(fields){
            None=>Err(F::message("invalid report shard digest"@)),
            Some(sha)=>match raw.upload() {
                Err(e)=>Err(e),
                Ok(asset)=> if !upload_valid(asset,bytes) {
                    Err(F::message("invalid report release asset metadata"@))
                } else if !lowercase(sha.spec_bytes(),64) || bytes!=asset.size
                    || sha.spec_bytes()!=asset.digest.bytes().skip("sha256:".spec_bytes().len() as int) {
                    Err(F::message("report shard length or digest differs from release asset metadata"@))
                } else { Ok((asset.id,bytes,sha)) }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait UploadFields: Sized {
    type Error;
    type Digest: DigestText;
    fn deserialize_upload(&self) -> std::result::Result<Upload<Self::Digest>, Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
impl UploadFields for UploadMap {
    type Error = Box<dyn Error>;
    type Digest = String;
    // verus-boundary ef53dccf8b779ca5ef3e8a4da57816546f012ce071c989272dfdca085373cf82 Use the original serde upload schema and pass through decoding failures for the supplied object.
    fn deserialize_upload(&self) -> Result<Upload<String>> {
        Ok(Upload::<String>::deserialize(Value::Object(self.clone()))?)
    }
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveFields: Catalog {
    fn as_u64(value: &Self::Value) -> Option<u64>;
}

#[cfg(not(verus_keep_ghost))]
impl ArchiveFields for JsonFields {
    // verus-boundary 28f8360b2dce21a8ad54049c85631c5f6675efe48a3d433294fd3210680f5944 Delegate the numeric JSON projection to Value::as_u64, retaining its exact integer semantics.
    fn as_u64(value: &Value) -> Option<u64> {
        value.as_u64()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==descriptor(fields,*raw)))]
fn archive_descriptor<'a, F: ArchiveFields, U: UploadFields<Error = F::Error>>(
    fields: &'a F,
    raw: &U,
) -> std::result::Result<(u64, u64, &'a str), F::Error> {
    let bytes = match fields.get("bytes") {
        None => None,
        Some(v) => F::as_u64(v),
    };
    let Some(bytes) = bytes else {
        return Err(F::error("invalid report shard length"));
    };
    let sha = match fields.get("sha256") {
        None => None,
        Some(v) => F::as_str(v),
    };
    let Some(sha) = sha else {
        return Err(F::error("invalid report shard digest"));
    };
    let asset = raw.deserialize_upload()?;
    let asset_sha = match asset.sha256(bytes) {
        Ok(s) => s,
        Err(e) => return Err(F::error(e)),
    };
    if !hex(sha, 64) || !bind_archive(bytes, sha.as_bytes(), asset.size, asset_sha.as_bytes()) {
        return Err(F::error(
            "report shard length or digest differs from release asset metadata",
        ));
    }
    Ok((asset.id, bytes, sha))
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r == match observation {
    Observations::Valid {document_sha256, lake_hashes}=>Ok((document_sha256,lake_hashes@[0])),
    Observations::Invalid {error}=>Err(error),
}))]
fn inspection(observation: Observations) -> std::result::Result<(String, String), String> {
    match observation {
        Observations::Valid {
            document_sha256,
            lake_hashes: [lake_hash],
        } => Ok((document_sha256, lake_hash)),
        Observations::Invalid { error } => Err(error),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(
    document.schema@==FORMAT@ && document.modules@[0].module@==module@
    && document.modules@[0].source_path@==source@ && document.modules@[0].source_sha256@=="sha256:"@+source_sha@
    && measured@==inspected@
)))]
fn identifies_document(
    document: &ReportDocument,
    module: &str,
    source: &str,
    source_sha: &str,
    measured: &str,
    inspected: &str,
) -> bool {
    let row = &document.modules[0];
    let mut expected = String::new();
    expected.push_str("sha256:");
    expected.push_str(source_sha);
    document.schema.as_str() == FORMAT
        && row.module.as_str() == module
        && row.source_path.as_str() == source
        && row.source_sha256.as_str() == expected.as_str()
        && measured == inspected
}

#[cfg(verus_keep_ghost)]
verus! {
trait Trace {
    spec fn text(&self, field:Seq<char>)->Option<&str>;
    fn field(&self, field:&str)->(r:Option<&str>) ensures r==self.text(field@);
}

spec fn fresh_digest<W:Walk>(path:W)->Result<String,W::Error> where W::File:Payload<Error=W::Error> {
    match checked_path(path){
        Err(e)=>Err(e),Ok(file)=>match measured(file).1{Err(e)=>Err(e),Ok((_,s))=>Ok(s)},
    }
}

spec fn same_output(hash:Seq<char>,out:Seq<char>,sidecar:Seq<char>,zip:Seq<char>,trace:Seq<char>,actual:Seq<char>,again:Seq<char>)->bool{
    &&& vstd::utf8::encode_utf8(hash+".zip"@)==vstd::utf8::encode_utf8(out)
    &&& vstd::utf8::encode_utf8(hash)==vstd::utf8::encode_utf8(sidecar)
    &&& vstd::utf8::encode_utf8(zip)==vstd::utf8::encode_utf8(actual)
    &&& vstd::utf8::encode_utf8(trace)==vstd::utf8::encode_utf8(again)
}

spec fn lake_result<W:Walk,T:Trace>(zip:W,trace:W,hash:&str,metadata:&T,sidecar:Seq<char>,z:Seq<char>,t:Seq<char>)->Result<(),W::Error>
    where W::File:Payload<Error=W::Error>
{
    let fail=Err(W::error("report differs from its Lake output or sidecar"@));
    if !lowercase(hash.spec_bytes(),16) {fail}
    else {
        match metadata.text("outputs"@) {
            None=>Err(W::error("missing report Lake output"@)),
            Some(out)=>match fresh_digest(zip) {
                Err(e)=>Err(e),
                Ok(artifact)=>match fresh_digest(trace) {
                    Err(e)=>Err(e),
                    Ok(after)=>if same_output(hash@,out@,sidecar,z,t,artifact@,after@){Ok(())}else{fail},
                },
            },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Trace {
    fn field(&self, field: &str) -> Option<&str>;
}

#[cfg(not(verus_keep_ghost))]
impl Trace for Value {
    // verus-boundary 867af27266feda0c179907e0aab619e3d94efc31f7511d36479dfc8ee77e5797 Use serde_json bracket access and project only string values from the supplied trace field.
    fn field(&self, field: &str) -> Option<&str> {
        self[field].as_str()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==fresh_digest(path)))]
fn digest_at<W: Walk>(path: W) -> std::result::Result<String, W::Error>
where
    W::File: Payload<Error = W::Error>,
{
    Ok(sha256(&mut regular(path)?)?.1)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==lake_result(zip,trace,hash,metadata,sidecar@,zip_sha@,trace_sha@)))]
fn recheck_lake<W: Walk, T: Trace>(
    zip: W,
    trace: W,
    hash: &str,
    metadata: &T,
    sidecar: &str,
    zip_sha: &str,
    trace_sha: &str,
) -> std::result::Result<(), W::Error>
where
    W::File: Payload<Error = W::Error>,
{
    let mismatch = "report differs from its Lake output or sidecar";
    if !hex(hash, 16) {
        return Err(W::invalid(mismatch));
    }
    let Some(output) = metadata.field("outputs") else {
        return Err(W::invalid("missing report Lake output"));
    };
    let mut name = String::new();
    name.push_str(hash);
    name.push_str(".zip");
    // Check both fresh digests before deciding any field mismatch.
    let actual = digest_at(zip)?;
    let again = digest_at(trace)?;
    let required = [name.as_str(), hash, zip_sha, trace_sha];
    let observed = [output, sidecar, actual.as_str(), again.as_str()];
    let ok = bound(&required, &observed);
    #[cfg(verus_keep_ghost)]
    proof! {
        if same_output(hash@,output@,sidecar@,zip_sha@,trace_sha@,actual@,again@) {
            assert forall|i:int|0<=i<4 implies (#[trigger] required@[i]).spec_bytes()==observed@[i].spec_bytes() by {
                assert(i==0 || i==1 || i==2 || i==3);
            }
        } else if ok{
            assert(required@[0].spec_bytes()==observed@[0].spec_bytes());
            assert(required@[1].spec_bytes()==observed@[1].spec_bytes());
            assert(required@[2].spec_bytes()==observed@[2].spec_bytes());
            assert(required@[3].spec_bytes()==observed@[3].spec_bytes());
        }
    }
    if !ok {
        return Err(W::invalid(mismatch));
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait Seekable: Payload {
    spec fn rewound(self)->Result<Self,Self::Error>;
    fn rewind(self)->(r:Result<Self,Self::Error>) ensures r==self.rewound();
}

spec fn decoded_start<F:Seekable,D:Document<F,F::Error>>(file:F)->Result<D,F::Error>{
    match file.rewound() {Err(e)=>Err(e),Ok(start)=>D::decoded(start)}
}

spec fn verified_index<F:Seekable,D:Document<F,F::Error>>(file:F,size:u64,sha:Seq<u8>)->Result<D,F::Error>{
    let (after,check)=authenticated(file,size,sha);
    match check{Err(e)=>Err(e),Ok(())=>decoded_start(after)}
}
spec fn measured_document<F:Seekable,D:Document<F,F::Error>>(file:F)->Result<(String,D),F::Error>{
    let (after,check)=measured(file);
    match check{
        Err(e)=>Err(e),
        Ok((_,sha))=>match decoded_start(after){Err(e)=>Err(e),Ok(d)=>Ok((sha,d))},
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Seekable: Payload + Sized {
    fn rewind(self) -> std::result::Result<Self, Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
impl Seekable for File {
    // verus-boundary 71a26d08d60e8bdd6f0fbca28182d85f96732bceed2c39ae21349b3feb75c0f9 Rewind the same native file descriptor and propagate any seek error.
    fn rewind(mut self) -> Result<Self> {
        io::Seek::rewind(&mut self)?;
        Ok(self)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==verified_index(file,size,sha.spec_bytes())))]
fn read_index<F: Seekable, D: Document<F, F::Error>>(
    file: F,
    size: u64,
    sha: &str,
) -> std::result::Result<D, F::Error> {
    let mut index = file;
    authenticate(&mut index, size, sha)?;
    D::from_file(index.rewind()?)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==measured_document(file)))]
fn inspection_document<F: Seekable, D: Document<F, F::Error>>(
    file: F,
) -> std::result::Result<(String, D), F::Error> {
    let mut document = file;
    let digest = sha256(&mut document)?.1;
    Ok((digest, D::from_file(document.rewind()?)?))
}

#[cfg(verus_keep_ghost)]
verus! {
trait AdmissionError:Sized {
    spec fn fallback(message:Seq<char>)->Self;
    fn unavailable(message:&'static str)->(e:Self) ensures e==Self::fallback(message@);
}

spec fn unpacked_paths<F:Payload,A:Archive<Error=F::Error>>(file:F,bytes:u64,sha:Seq<u8>,io:A,module:Seq<char>,members:Seq<String>,unpacked:Unpacked)
    -> (A,Result<Seq<Seq<char>>,F::Error>) where F::Error:AdmissionError
{
    match authenticated(file,bytes,sha).1{
        Err(e)=>(io,Err(e)),
        Ok(())=>match checked_archive(io,members,module,unpacked.members) {
            (after,Ok(paths)) if !unpacked.inspector_available=>
                (after,Err(F::Error::fallback("the independent Inspector is required for paired reports"@))),
            admitted=>admitted,
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait AdmissionError: Sized {
    fn unavailable(message: &'static str) -> Self;
}

#[cfg(not(verus_keep_ghost))]
impl AdmissionError for Box<dyn Error> {
    // verus-boundary dc99d1c5c304fa0f3f27d03026178ef58500eeb7b540462afb0904700a5f99a5 Convert the supplied fallback text to the existing boxed Unsupported type.
    fn unavailable(message: &'static str) -> Self {
        Unsupported(message).into()
    }
}

// Chrono verifies the descriptor during unpacking. Admission also measures the
// staged archive itself before inspecting the manifest or requesting Inspector.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),returned_files(r))==unpacked_paths(file,bytes,sha.spec_bytes(),*old(io),module@,members@,*unpacked),
))]
fn verify_unpack<F: Payload, A: Archive<Error = F::Error>>(
    file: F,
    bytes: u64,
    sha: &str,
    io: &mut A,
    module: &str,
    members: &[String],
    unpacked: &Unpacked,
) -> std::result::Result<[String; 3], F::Error>
where
    F::Error: AdmissionError,
{
    let mut body = file;
    authenticate(&mut body, bytes, sha)?;
    let owned = archive_paths(io, module, members, unpacked.members)?;
    if !unpacked.inspector_available {
        return Err(F::Error::unavailable(
            "the independent Inspector is required for paired reports",
        ));
    }
    Ok(owned)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Sidecar:Payload {
    spec fn contents(self) -> Result<String,Self::Error>;
    fn read_text(self) -> (r:Result<String,Self::Error>) ensures r==self.contents();
}
spec fn inspected_source<W:Walk>(document:W,source:W,module:Seq<char>,path:Seq<char>,inspected:Seq<char>)->Result<(),W::Error>
    where W::File:Seekable<Error=W::Error>, ReportDocument:Document<W::File,W::Error>
{
    match checked_path(document) {
        Err(e)=>Err(e),
        Ok(file)=>match measured_document::<_,ReportDocument>(file){
            Err(e)=>Err(e),
            Ok((digest,doc))=>match fresh_digest(source){
                Err(e)=>Err(e),
                Ok(sha)=>{
                    let row=doc.modules@[0];
                    if doc.schema@==FORMAT@ && row.module@==module && row.source_path@==path &&
                        row.source_sha256@=="sha256:"@+sha@ && digest@==inspected {Ok(())}
                    else {Err(W::error("report does not identify the inspected document, current module and source"@))}
                },
            },
        },
    }
}

spec fn checked_lake<W:Walk,T:Trace+Document<W::File,W::Error>>(metadata:W,hash:W,zip:W,trace:W,lake:&str,z:Seq<char>,t:Seq<char>)->Result<(),W::Error>
    where W::File:Sidecar<Error=W::Error>
{
    match checked_path(metadata){
        Err(e)=>Err(e),Ok(file)=>match T::decoded(file){
            Err(e)=>Err(e),Ok(fields)=>match checked_path(hash){
                Err(e)=>Err(e),Ok(sidecar)=>match sidecar.contents(){
                    Err(e)=>Err(e),Ok(text)=>lake_result(zip,trace,lake,&fields,text@,z,t),
                },
            },
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Sidecar: Payload {
    fn read_text(self) -> std::result::Result<String, Self::Error>;
}

#[cfg(not(verus_keep_ghost))]
impl Sidecar for File {
    // verus-boundary 3ce6456d4adf9b23ae2d192ca0079b36c1f17310a2dddb03cb263de09699a768 Read all UTF-8 text from the supplied descriptor, preserving original bytes and native errors.
    fn read_text(mut self) -> Result<String> {
        let mut text = String::new();
        std::io::Read::read_to_string(&mut self, &mut text)?;
        Ok(text)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==inspected_source(document,source,module@,path@,inspected@)))]
fn check_document<W: Walk>(
    document: W,
    source: W,
    module: &str,
    path: &str,
    inspected: &str,
) -> std::result::Result<(), W::Error>
where
    W::File: Seekable<Error = W::Error>,
    ReportDocument: Document<W::File, W::Error>,
{
    let (digest, doc) = inspection_document(regular(document)?)?;
    let sha = digest_at(source)?;
    if !identifies_document(&doc, module, path, sha.as_str(), digest.as_str(), inspected) {
        return Err(W::invalid(
            "report does not identify the inspected document, current module and source",
        ));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==checked_lake::<W,T>(metadata,hash,zip,trace,lake,z@,t@)))]
fn check_lake<W: Walk, T: Trace + Document<W::File, W::Error>>(
    metadata: W,
    hash: W,
    zip: W,
    trace: W,
    lake: &str,
    z: &str,
    t: &str,
) -> std::result::Result<(), W::Error>
where
    W::File: Sidecar<Error = W::Error>,
{
    let fields: T = read(metadata)?;
    let sidecar = regular(hash)?.read_text()?;
    recheck_lake(zip, trace, lake, &fields, sidecar.as_str(), z, t)
}

type Check<I, R> = std::result::Result<R, <I as Inspector>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Inspector:Sized {
    type Fault;
    type Path;
    type Message;
    spec fn joined(base:Seq<char>,file:Seq<char>)->Self::Path;
    spec fn measurement(self,dir:Self::Path,file:Self::Path)->(Self,Check<Self,String>);
    spec fn inspect_record(zip:Self::Path,trace:Self::Path)->Self::Message;
    spec fn paths_record(files:[String;3])->Self::Message;
    spec fn rejection(reason:Seq<char>)->Self::Fault;
    spec fn document(self,dir:Self::Path,name:Seq<char>,root:Self::Path,module:Seq<char>,source:Seq<char>,sha:Seq<char>)
        ->(Self,Check<Self,()>);
    spec fn lake(self,dir:Self::Path,zip:Self::Path,hash:Self::Path,trace:Self::Path,lake_hash:Seq<char>,z:Seq<char>,t:Seq<char>)
        ->(Self,Check<Self,()>);
    fn join(base:&str,file:&str)->(p:Self::Path)
        ensures p==Self::joined(base@,file@);
    fn digest(&mut self,dir:&Self::Path,file:&Self::Path)->(r:Check<Self,String>)
        ensures (*final(self),r)==old(self).measurement(*dir,*file);
    fn inspect_message(zip:&Self::Path,trace:&Self::Path)->(m:Self::Message)
        ensures m==Self::inspect_record(*zip,*trace);
    fn paths_message(files:[String;3])->(m:Self::Message)
        ensures m==Self::paths_record(files);
    fn rejected(reason:&str)->(e:Self::Fault)
        ensures e==Self::rejection(reason@);
    fn verify_document(&mut self,dir:&Self::Path,name:&str,root:&Self::Path,module:&str,source:&str,sha:&str)->(r:Check<Self,()>)
        ensures (*final(self),r)==old(self).document(*dir,name@,*root,module@,source@,sha@);
    fn verify_lake(&mut self,dir:&Self::Path,zip:&Self::Path,hash:&Self::Path,trace:&Self::Path,lake_hash:&str,z:&str,t:&str)->(r:Check<Self,()>)
        ensures (*final(self),r)==old(self).lake(*dir,*zip,*hash,*trace,lake_hash@,z@,t@);
}

spec fn after_inspection<I:Inspector+Input<Observations,Error=I::Fault>,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,output:O,dir:I::Path,root:I::Path,module:Seq<char>,source:Seq<char>,owned:[String;3],
    zip:I::Path,hash:I::Path,trace:I::Path,z:Seq<char>,t:Seq<char>) -> (I,O,Check<I,()>) {
    match received::<Observations,I>(io){
        (a,Err(e))=>(a,output,Err(e)),
        (a,Ok(Observations::Invalid{error}))=>(a,output,Err(I::rejection("Inspector rejected the report: "@+error@))),
        (a,Ok(Observations::Valid{document_sha256,lake_hashes}))=>
            match a.document(dir,"inspection/raw-lean-report.json"@,root,module,source,document_sha256@) {
                (b,Err(e))=>(b,output,Err(e)),
                (b,Ok(()))=>match b.lake(dir,zip,hash,trace,lake_hashes@[0]@,z,t){
                    (c,Err(e))=>(c,output,Err(e)),
                    (c,Ok(()))=>{let (end,r)=sent(output,I::paths_record(owned));(c,end,r)},
                },
            },
    }
}

spec fn inspecting<I:Inspector+Input<Observations,Error=I::Fault>,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,output:O,dir:I::Path,root:I::Path,module:Seq<char>,source:Seq<char>,owned:[String;3]) -> (I,O,Check<I,()>) {
    let file="lean-inspector/modules/"@+module+".zip"@;
    let zip=I::joined("report"@,file);
    let hash=I::joined("report"@,file+".hash"@);
    let trace=I::joined("report"@,file+".trace"@);
    match io.measurement(dir,zip) {
        (a,Err(e))=>(a,output,Err(e)),
        (a,Ok(z))=>match a.measurement(dir,trace) {
            (b,Err(e))=>(b,output,Err(e)),
            (b,Ok(t))=>match sent(output,I::inspect_record(zip,trace)){
                (end,Err(e))=>(b,end,Err(e)),
                (next,Ok(()))=>after_inspection(b,next,dir,root,module,source,owned,zip,hash,trace,z@,t@),
            },
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Inspector: Sized {
    type Fault;
    type Path;
    type Message;
    fn join(base: &str, file: &str) -> Self::Path;
    fn digest(&mut self, dir: &Self::Path, file: &Self::Path) -> Check<Self, String>;
    fn inspect_message(zip: &Self::Path, trace: &Self::Path) -> Self::Message;
    fn paths_message(files: [String; 3]) -> Self::Message;
    fn rejected(reason: &str) -> Self::Fault;
    fn verify_document(
        &mut self,
        dir: &Self::Path,
        name: &str,
        root: &Self::Path,
        module: &str,
        source: &str,
        sha: &str,
    ) -> Check<Self, ()>;
    fn verify_lake(
        &mut self,
        dir: &Self::Path,
        zip: &Self::Path,
        hash: &Self::Path,
        trace: &Self::Path,
        lake_hash: &str,
        z: &str,
        t: &str,
    ) -> Check<Self, ()>;
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead> Inspector for I {
    type Fault = Box<dyn Error>;
    type Path = PathBuf;
    type Message = Value;
    // verus-boundary 2d771d6ad41736132903027d70e655b45ef73bd0d4cb1dafb611dab9ddfc43a8 Join the supplied relative path with the native path separator.
    fn join(base: &str, file: &str) -> PathBuf {
        Path::new(base).join(file)
    }
    // verus-boundary 10d05639b5959e93434d0f1061b65dbfb2b6dd8030553e88a04992fafdf8b140 Forward the native root and relative path to the verified digest reader.
    fn digest(&mut self, dir: &PathBuf, file: &PathBuf) -> Result<String> {
        digest_at(location(dir, file))
    }
    // verus-boundary 2b88285e101306766d2d9f8c417abb93624422b7eaa09b9826568c02458275a2 Encode the two supplied native paths as the original artifact and trace fields.
    fn inspect_message(zip: &PathBuf, trace: &PathBuf) -> Value {
        json!({"artifact":zip,"trace":trace})
    }
    // verus-boundary 3fe147c52c1f11f908b31775c9309a999f34c53f5ecbf1cd71a94b11581f28d1 Encode the supplied three paths in the original paths record.
    fn paths_message(files: [String; 3]) -> Value {
        json!({"paths":files})
    }
    // verus-boundary b777f26a8832a05c8bdd5416cb6b75f9028e8a2416603b3d26c810f2579a162a Box the complete diagnostic without changing its contents.
    fn rejected(reason: &str) -> Box<dyn Error> {
        reason.into()
    }
    // verus-boundary 917e7aa394afab31caa5e44f7ff0298c01edda447f179882acaf05a488b76aca Bind the native work and checkout paths to the verified document and source reader.
    fn verify_document(
        &mut self,
        dir: &PathBuf,
        name: &str,
        root: &PathBuf,
        module: &str,
        source: &str,
        sha: &str,
    ) -> Result<()> {
        check_document(
            location(dir, Path::new(name)),
            location(root, Path::new(source)),
            module,
            source,
            sha,
        )
    }
    // verus-boundary c5ef870a72ac186cf86b4c4709e448ed74fec71474079bdbcd64ecca6d95c314 Bind the native trace, sidecar, zip and trace reread to the verified Lake reader.
    fn verify_lake(
        &mut self,
        dir: &PathBuf,
        zip: &PathBuf,
        hash: &PathBuf,
        trace: &PathBuf,
        lake_hash: &str,
        z: &str,
        t: &str,
    ) -> Result<()> {
        check_lake::<_, Value>(
            location(dir, trace),
            location(dir, hash),
            location(dir, zip),
            location(dir, trace),
            lake_hash,
            z,
            t,
        )
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),*final(output),r)==after_inspection(*old(io),*old(output),*dir,*root,module@,source@,owned,*zip,*hash,*trace,z@,t@)
))]
fn finish_inspection<
    I: Inspector + Input<Observations, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
>(
    io: &mut I,
    output: &mut O,
    dir: &I::Path,
    root: &I::Path,
    module: &str,
    source: &str,
    owned: [String; 3],
    zip: &I::Path,
    hash: &I::Path,
    trace: &I::Path,
    z: &str,
    t: &str,
) -> Check<I, ()> {
    let (inspected, lake) = match inspection(receive(io)?) {
        Err(e) => {
            let mut message = String::new();
            message.push_str("Inspector rejected the report: ");
            message.push_str(e.as_str());
            return Err(I::rejected(message.as_str()));
        }
        Ok(pair) => pair,
    };
    io.verify_document(
        dir,
        "inspection/raw-lean-report.json",
        root,
        module,
        source,
        inspected.as_str(),
    )?;
    io.verify_lake(dir, zip, hash, trace, lake.as_str(), z, t)?;
    send(output, I::paths_message(owned))
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),*final(output),r)==inspecting(*old(io),*old(output),*dir,*root,module@,source@,owned)
))]
fn inspect<
    I: Inspector + Input<Observations, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
>(
    io: &mut I,
    output: &mut O,
    dir: &I::Path,
    root: &I::Path,
    module: &str,
    source: &str,
    owned: [String; 3],
) -> Check<I, ()> {
    let files = paths(module);
    let zip = I::join("report", files[0].as_str());
    let hash = I::join("report", files[1].as_str());
    let trace = I::join("report", files[2].as_str());
    let z = io.digest(dir, &zip)?;
    let t = io.digest(dir, &trace)?;
    send(output, I::inspect_message(&zip, &trace))?;
    finish_inspection(
        io,
        output,
        dir,
        root,
        module,
        source,
        owned,
        &zip,
        &hash,
        &trace,
        z.as_str(),
        t.as_str(),
    )
}

#[cfg(verus_keep_ghost)]
verus! {
trait Staging:Inspector {
    type Codec:Matching<Error=Self::Fault>;
    type File:Seekable<Error=Self::Fault>;
    spec fn opened(self,dir:Self::Path,name:Seq<char>) -> (Self,Check<Self,Self::File>);
    spec fn verified(self,dir:Self::Path,file:Self::File,bytes:u64,sha:Seq<char>,module:Seq<char>,members:Seq<String>,unpacked:Unpacked)
        -> (Self,Check<Self,[String;3]>);
    spec fn declaration(self,root:Self::Path,name:Seq<char>)->(Self,Check<Self,ReportSelection>);
    fn open_file(&mut self,dir:&Self::Path,name:&str)->(r:Check<Self,Self::File>)
        ensures (*final(self),r)==old(self).opened(*dir,name@);
    fn verify_archive(&mut self,dir:&Self::Path,file:Self::File,bytes:u64,sha:&str,module:&str,members:&[String],unpacked:&Unpacked)->(r:Check<Self,[String;3]>)
        ensures (*final(self),r)==old(self).verified(*dir,file,bytes,sha@,module@,members@,*unpacked);
    fn selection(&mut self,root:&Self::Path,name:&str)->(r:Check<Self,ReportSelection>)
        ensures (*final(self),r)==old(self).declaration(*root,name@);
}
spec fn staging_result<I:Staging+Input<Unpacked,Error=I::Fault>+Input<Observations,Error=I::Fault>,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,output:O,dir:I::Path,root:I::Path,module:Seq<char>,source:Seq<char>,members:Seq<String>,bytes:u64,sha:Seq<char>)->(I,O,Check<I,()>){
    match received::<Unpacked,I>(io){
        (a,Err(e))=>(a,output,Err(e)),
        (a,Ok(info))=>match a.opened(dir,"report.tar.gz"@){
            (b,Err(e))=>(b,output,Err(e)),
            (b,Ok(file))=>match b.verified(dir,file,bytes,sha,module,members,info){
                (c,Err(e))=>(c,output,Err(e)),
                (c,Ok(owned))=>match c.declaration(root,"lean-report-inputs.json"@){
                    (d,Err(e))=>(d,output,Err(e)),
                    (d,Ok(s))=>match evaluated::<I::Codec>(s.report_modules.include@,s.report_modules.exclude@,source,Seq::empty(),Seq::empty()){
                        Err(e)=>(d,output,Err(e)),
                        Ok(())=>inspecting(d,output,dir,root,module,source,owned),
                    },
                }
            },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Staging: Inspector {
    type Codec: Matching<Error = Self::Fault>;
    type File: Seekable<Error = Self::Fault>;
    fn open_file(&mut self, dir: &Self::Path, name: &str) -> Check<Self, Self::File>;
    fn verify_archive(
        &mut self,
        dir: &Self::Path,
        file: Self::File,
        bytes: u64,
        sha: &str,
        module: &str,
        members: &[String],
        unpacked: &Unpacked,
    ) -> Check<Self, [String; 3]>;
    fn selection(&mut self, root: &Self::Path, name: &str) -> Check<Self, ReportSelection>;
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead> Staging for I {
    type Codec = Native;
    type File = File;
    // verus-boundary cb09fad798b6f459c4d59ae1fedbb46ff687e364acb774679ddf35e4f90a231c Forward the supplied directory and relative filename to the verified regular file opener.
    fn open_file(&mut self, dir: &PathBuf, name: &str) -> Result<File> {
        regular(location(dir, Path::new(name)))
    }
    // verus-boundary f019a048d98976f50da98e2919426b7f2de015924b348b5dbed149966e57a992 Bind the native archive directory to the verified unpack checker with the same descriptor and metadata.
    fn verify_archive(
        &mut self,
        dir: &PathBuf,
        file: File,
        bytes: u64,
        sha: &str,
        module: &str,
        members: &[String],
        unpacked: &Unpacked,
    ) -> Result<[String; 3]> {
        verify_unpack(
            file,
            bytes,
            sha,
            &mut Staged(dir),
            module,
            members,
            unpacked,
        )
    }
    // verus-boundary aa9b0e6152afcf4d2dada6266900a7c326f7f2cdb1b615c04d51da9105962c40 Forward the checkout root and supplied relative path to the verified JSON reader.
    fn selection(&mut self, root: &PathBuf, name: &str) -> Result<ReportSelection> {
        read(location(root, Path::new(name)))
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),*final(output),r)==staging_result(*old(io),*old(output),*dir,*root,module@,source@,members@,bytes,sha@)
))]
fn accept_staged<
    I: Staging + Input<Unpacked, Error = I::Fault> + Input<Observations, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
>(
    io: &mut I,
    output: &mut O,
    dir: &I::Path,
    root: &I::Path,
    module: &str,
    source: &str,
    members: &[String],
    bytes: u64,
    sha: &str,
) -> Check<I, ()> {
    let unpacked: Unpacked = receive(io)?;
    let file = io.open_file(dir, "report.tar.gz")?;
    let owned = io.verify_archive(dir, file, bytes, sha, module, members, &unpacked)?;
    let selection = io.selection(root, "lean-report-inputs.json");
    select_module::<I::Codec>(selection, source)?;
    inspect(io, output, dir, root, module, source, owned)
}

type CatalogIndex<I> = Index<<I as Publication>::Table, <I as Publication>::Fields>;
type Query<I> = Request<
    <I as Inspector>::Path,
    <I as Publication>::Table,
    <I as Publication>::Fields,
    ReleaseLookup,
>;

#[cfg(verus_keep_ghost)]
verus! {
trait Publication:Staging{
    type Table:for<'b> Targets<'b,Self::Fields>;
    type Fields:ArchiveFields<Error=Self::Fault>+'static;
    type Raw:UploadFields<Error=Self::Fault>;
    spec fn archive_record(id:u64,bytes:u64,sha:Seq<char>,manifest:Seq<char>,limit:u64)->Self::Message;
    fn archive_message(id:u64,bytes:u64,sha:&str,manifest:&str,limit:u64)->(m:Self::Message)
        ensures m==Self::archive_record(id,bytes,sha@,manifest@,limit);
}

spec fn archive_exchange<I:Publication+Input<Unpacked,Error=I::Fault>+Input<Observations,Error=I::Fault>,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,output:O,req:Query<I>,assets:Map<Seq<char>,Asset<I::Raw>>,version:Seq<char>,report:CatalogIndex<I>)->(I,O,Check<I,()>) {
    match paired_result(&req,&report,version) {
        Err(e)=>(io,output,Err(e)),
        Ok(shard)=>match shard_candidate(assets,shard,version){
            Err(e)=>(io,output,Err(I::Fields::fallback(e@))),
            Ok(asset)=>match descriptor(&shard.archive,asset){
                Err(e)=>(io,output,Err(e)),
                Ok((id,bytes,sha))=>match sent(output,I::archive_record(id,bytes,sha@,"shard-members.json"@,134217728u64)){
                    (out,Err(e))=>(io,out,Err(e)),
                    (out,Ok(()))=>staging_result(io,out,req.work,req.root,req.module@,req.source@,shard.members@,bytes,sha@),
                },
            },
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Publication: Staging {
    type Table: for<'b> Targets<'b, Self::Fields>;
    type Fields: ArchiveFields<Error = Self::Fault> + 'static;
    type Raw: UploadFields<Error = Self::Fault>;
    fn archive_message(id: u64, bytes: u64, sha: &str, manifest: &str, limit: u64)
    -> Self::Message;
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead> Publication for I {
    type Table = BTreeMap<String, Target<JsonFields>>;
    type Fields = JsonFields;
    type Raw = UploadMap;
    // verus-boundary 0a2cab81f18f98ed3205500f65942b0278f34d8c58ee616c69e27be1ef7c2da7 Encode the original archive_asset and nested unpack fields with the supplied id, length, digest, manifest and limit.
    fn archive_message(id: u64, bytes: u64, sha: &str, manifest: &str, limit: u64) -> Value {
        json!({"archive_asset":id,"unpack":{"sha256":sha,"bytes":bytes,"manifest_path":manifest,"manifest_max_bytes":limit}})
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),*final(output),r)==archive_exchange(*old(io),*old(output),*req,assets.entries(),version@,*report)
))]
fn request_archive<
    'a,
    I: Publication + Input<Unpacked, Error = I::Fault> + Input<Observations, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
    M: AssetTable<'a, I::Raw>,
>(
    io: &mut I,
    output: &mut O,
    req: &Query<I>,
    assets: &M,
    version: &str,
    report: &CatalogIndex<I>,
) -> Check<I, ()>
where
    I::Raw: 'a,
{
    let shard = paired_shard(req, report, version)?;
    let asset = match shard_upload(assets, &shard, version) {
        Err(e) => return Err(I::Fields::unsupported(e)),
        Ok(v) => v,
    };
    let (id, bytes, sha) = archive_descriptor(&shard.archive, asset)?;
    send(
        output,
        I::archive_message(id, bytes, sha, MANIFEST, MAX_METADATA),
    )?;
    accept_staged(
        io,
        output,
        &req.work,
        &req.root,
        req.module.as_str(),
        req.source.as_str(),
        &shard.members,
        bytes,
        sha,
    )
}

#[cfg(verus_keep_ghost)]
verus! {
trait Download:Publication+Input<(),Error=Self::Fault>+Input<Unpacked,Error=Self::Fault>+Input<Observations,Error=Self::Fault>{
    spec fn index_record(id:u64)->Self::Message;
    fn index_message(id:u64)->(m:Self::Message) ensures m==Self::index_record(id);
}

spec fn downloaded<I:Download,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,output:O,req:Query<I>,assets:Map<Seq<char>,Asset<I::Raw>>,version:Seq<char>,size:u64,sha:Seq<u8>)->(I,O,Check<I,()>)
    where CatalogIndex<I>:Document<I::File,I::Fault>
{
    match received::<(),I>(io) {
        (a,Err(e))=>(a,output,Err(e)),
        (a,Ok(()))=>match a.opened(req.work,"report-index.json"@){
            (b,Err(e))=>(b,output,Err(e)),
            (b,Ok(file))=>match verified_index::<_,CatalogIndex<I>>(file,size,sha){
                Err(e)=>(b,output,Err(e)),
                Ok(report)=>archive_exchange(b,output,req,assets,version,report),
            },
        },
    }
}
spec fn index_exchange<I:Download,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,output:O,req:Query<I>,assets:Map<Seq<char>,Asset<I::Raw>>,version:Seq<char>)->(I,O,Check<I,()>)
    where CatalogIndex<I>:Document<I::File,I::Fault>
{
    match index_candidate(assets){
        Err(e)=>(io,output,Err(I::Fields::fallback(e@))),
        Ok(raw)=>match raw.upload(){
            Err(e)=>(io,output,Err(e)),
            Ok(index)=>if !upload_valid(index,134217728u64){
                (io,output,Err(I::Fields::message("invalid report release asset metadata"@)))
            } else {
                match sent(output,I::index_record(index.id)){
                    (next,Err(e))=>(io,next,Err(e)),
                    (next,Ok(()))=>downloaded(io,next,req,assets,version,index.size,index.digest.bytes().skip("sha256:".spec_bytes().len() as int)),
                }
            },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Download:
    Publication
    + Input<(), Error = Self::Fault>
    + Input<Unpacked, Error = Self::Fault>
    + Input<Observations, Error = Self::Fault>
{
    fn index_message(id: u64) -> Self::Message;
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead> Download for I {
    // verus-boundary 9cd8da9408e9301b9b4bc96e58935b861338615992896197667994bebebebfde Encode the supplied numeric id under the original index_asset key.
    fn index_message(id: u64) -> Value {
        json!({"index_asset":id})
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),*final(output),r)==index_exchange(*old(io),*old(output),*req,assets.entries(),version@)
))]
fn request_index<
    'a,
    I: Download,
    O: Output<Record = I::Message, Error = I::Fault>,
    M: AssetTable<'a, I::Raw>,
>(
    io: &mut I,
    output: &mut O,
    req: &Query<I>,
    assets: &M,
    version: &str,
) -> Check<I, ()>
where
    I::Raw: 'a,
    CatalogIndex<I>: Document<I::File, I::Fault>,
{
    let raw = match index_upload(assets) {
        Err(e) => return Err(I::Fields::unsupported(e)),
        Ok(v) => v,
    };
    let index = raw.deserialize_upload()?;
    let sha = match index.sha256(MAX_METADATA) {
        Err(e) => return Err(I::Fields::error(e)),
        Ok(digest) => digest,
    };
    send(output, I::index_message(index.id))?;
    // Only open the index after the caller has confirmed the completed download.
    receive::<(), _>(io)?;
    let file = io.open_file(&req.work, "report-index.json")?;
    let report: CatalogIndex<I> = read_index(file, index.size, sha)?;
    request_archive(io, output, req, assets, version, &report)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn queried<I:Download+Input<TagReference,Error=I::Fault>,O:Output<Record=I::Message,Error=I::Fault>>(
    input:I,output:O,req:Query<I>,version:Seq<char>,release:Release<I::Raw>,end:(I,O,Check<I,()>))->bool
    where CatalogIndex<I>:Document<I::File,I::Fault>
{
    match received::<TagReference,I>(input){
        (next,Err(e))=>end==(next,output,Err(e)),
        (next,Ok(reference))=>{
            let rows=release.assets@;
            if !release_identified(release,reference,version,req.compiler.source@){
                end==(next,output,Err(I::Fields::message("release does not identify the published source"@)))
            } else if !distinct_names(rows,rows.len() as int){
                end==(next,output,Err(I::Fields::message("duplicate release asset"@)))
            } else {
                exists|table:Map<Seq<char>,Asset<I::Raw>>| #[trigger] indexed_assets(rows,rows.len() as int,table)
                    && end==index_exchange(next,output,req,table,version)
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    queried(*old(io),*old(output),*req,version@,*release,(*final(io),*final(output),r))
))]
fn follow_reference<
    'a,
    I: Download + Input<TagReference, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
    M: AssetTable<'a, I::Raw>,
>(
    io: &mut I,
    output: &mut O,
    req: &Query<I>,
    version: &str,
    release: &'a Release<I::Raw>,
) -> Check<I, ()>
where
    I::Raw: 'a,
    CatalogIndex<I>: Document<I::File, I::Fault>,
{
    let reference: TagReference = receive(io)?;
    let assets: M = match release_assets(release, &reference, version, req.compiler.source.as_str())
    {
        Err(e) => return Err(I::Fields::error(e)),
        Ok(table) => table,
    };
    let result = request_index(io, output, req, &assets, version);
    #[cfg(verus_keep_ghost)]
    proof! {assert(indexed_assets(release.assets@,release.assets.len() as int,assets.entries()));}
    result
}

#[cfg(verus_keep_ghost)]
verus! {
trait Response<O:Output<Record=Self::Message,Error=Self::Fault>>:Download+Input<TagReference,Error=Self::Fault>
    where CatalogIndex<Self>:Document<Self::File,Self::Fault>
{
    spec fn tag_record(version:Seq<char>)->Self::Message;
    fn tag(version:&str)->(r:Self::Message) ensures r==Self::tag_record(version@);
    fn forward(&mut self,output:&mut O,req:&Query<Self>,version:&str,release:&Release<Self::Raw>)->(r:Check<Self,()>)
        ensures queried(*old(self),*old(output),*req,version@,*release,(*final(self),*final(output),r));
}

spec fn admitted<I:Response<O>+Input<Query<I>,Error=I::Fault>,O:Output<Record=I::Message,Error=I::Fault>>(
    io:I,out:O,end:(I,O,Check<I,()>))->bool
where CatalogIndex<I>:Document<I::File,I::Fault>,I::Codec:LookupCodec<Release=Release<I::Raw>>{
    match received::<Query<I>,I>(io) {
        (next,Err(e))=>end==(next,out,Err(e)),
        (next,Ok(req))=>if !prerequisite(req){
            end==(next,out,Err(I::Fields::message("invalid prerequisite compiler identity or source path"@)))
        }else{
            let version=req.compiler.version@+"-report"@;
            match companion::<I::Codec>(req.release_lookup) {
                Err(e)=>end==(next,out,Err(e)),
                Ok(release)=>match sent(out,I::tag_record(version)){
                    (after,Err(e))=>end==(next,after,Err(e)),
                    (after,Ok(()))=>queried(next,after,req,version,release,end),
                }
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Response<O: Output<Record = Self::Message, Error = Self::Fault>>:
    Download + Input<TagReference, Error = Self::Fault>
where
    CatalogIndex<Self>: Document<Self::File, Self::Fault>,
{
    fn tag(version: &str) -> Self::Message;
    fn forward(
        &mut self,
        output: &mut O,
        req: &Query<Self>,
        version: &str,
        release: &Release<Self::Raw>,
    ) -> Check<Self, ()>;
}

#[cfg(not(verus_keep_ghost))]
impl<I: BufRead, O: Write> Response<O> for I {
    // verus-boundary c21522b8dd07d324b5a5071e830086fc7f6ef5433804f46ae4dc4cf3f1df62f7 Encode the report version supplied by the verified admission protocol as the original tag field.
    fn tag(version: &str) -> Value {
        json!({"tag":version})
    }
    // verus-boundary f6bd0a19aaaa3985f6146ef9394c90546cd388f9efea084a09edeaa1aaa2f841 Instantiate the verified reference and download exchange with the borrowed native asset table, preserving every argument.
    fn forward(
        &mut self,
        output: &mut O,
        req: &JsonRequest,
        version: &str,
        release: &Release<UploadMap>,
    ) -> Result<()> {
        follow_reference::<_, _, Assets<'_>>(self, output, req, version, release)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    admitted(*old(input),*old(output),(*final(input),*final(output),r))
))]
fn run<
    I: Response<O> + Input<Query<I>, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
>(
    input: &mut I,
    output: &mut O,
) -> Check<I, ()>
where
    CatalogIndex<I>: Document<I::File, I::Fault>,
    I::Codec: LookupCodec<Release = Release<I::Raw>>,
{
    let request: Query<I> = receive(input)?;
    if let Err(e) = validate_compiler(&request) {
        return Err(I::Fields::error(e));
    }
    let version = companion_version(request.compiler.version.as_str());
    let release = companion_release::<I::Codec>(&request.release_lookup)?;
    send(output, I::tag(version.as_str()))?;
    input.forward(output, &request, version.as_str(), &release)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Diagnostic: Sized {
    type Message;
    spec fn is_fallback(self)->bool;
    spec fn reported(self,unsupported:bool)->Self::Message;
    fn is_unsupported(&self)->(r:bool) ensures r==self.is_fallback();
    fn report(&self,unsupported:bool)->(m:Self::Message) ensures m==self.reported(unsupported);
}

spec fn exit_status<E:Diagnostic,O:Output<Record=E::Message,Error=E>>(output:O,result:Result<(),E>)->(O,u8){
    match result {
        Ok(())=>(output,0u8),
        Err(e)=>{
            let other=e.is_fallback();
            (sent(output,e.reported(other)).0,if other{2u8}else{1u8})
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Diagnostic: Sized {
    type Message;
    fn is_unsupported(&self) -> bool;
    fn report(&self, unsupported: bool) -> Self::Message;
}

#[cfg(not(verus_keep_ghost))]
impl Diagnostic for Box<dyn Error> {
    type Message = Value;
    // verus-boundary edd7d52ee39029835726b7ec082c540fb2a978cbfadc8a97adaa9fdd3bb25467 Query the concrete Rust error type via Error::is without classifying diagnostic text.
    fn is_unsupported(&self) -> bool {
        self.is::<Unsupported>()
    }
    // verus-boundary 424600f437c40932be40ee9b5d846f1bf526b093c13c05e669a17a43ce8d3470 Encode the existing display text and supplied unsupported flag as a serde_json record.
    fn report(&self, unsupported: bool) -> Value {
        json!({"error":self.to_string(),"unsupported":unsupported})
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    (*final(output),code)==exit_status(*old(output),result)
))]
fn finish<E: Diagnostic, O: Output<Record = E::Message, Error = E>>(
    output: &mut O,
    result: std::result::Result<(), E>,
) -> u8 {
    match result {
        Ok(()) => 0,
        Err(e) => {
            let unsupported = e.is_unsupported();
            let _ = send(output, e.report(unsupported));
            if unsupported { 2 } else { 1 }
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    exists|mid:O,result:Result<(),I::Fault>| #[trigger] admitted(*old(input),*old(output),(*final(input),mid,result))
        && (*final(output),code)==exit_status(mid,result)
))]
fn command<
    I: Response<O> + Input<Query<I>, Error = I::Fault>,
    O: Output<Record = I::Message, Error = I::Fault>,
>(
    input: &mut I,
    output: &mut O,
) -> u8
where
    CatalogIndex<I>: Document<I::File, I::Fault>,
    I::Codec: LookupCodec<Release = Release<I::Raw>>,
    I::Fault: Diagnostic<Message = I::Message>,
{
    let result = run(input, output);
    #[cfg(verus_keep_ghost)]
    let before: Ghost<O> = verus_exec_expr!(Ghost(*output));
    let code = finish(output, result);
    #[cfg(verus_keep_ghost)]
    proof! {assert(admitted(*old(input),*old(output),(*input,before@,result)));}
    code
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4f2154f92873dbe9689a108bdb53de5017da2b8f7fab7f31dfa484727147fa59 Lock the standard streams and convert the verified command status directly into the platform ExitCode.
fn main() -> ExitCode {
    let mut output = io::stdout().lock();
    ExitCode::from(command(&mut io::stdin().lock(), &mut output))
}

#[cfg(any(test, verus_keep_ghost))]
#[path = "../../tests/report_admission/mod.rs"]
mod tests;

#[cfg(test)]
mod admission_tests {
    use super::*;

    #[test]
    fn fields_bind_exact_utf8_bytes_in_order_including_empty_fields() {
        assert!(bound(&[], &[]));
        let fields = ["α", "", "report", "α"];
        assert!(bound(&fields, &fields));
        assert!(!bound(&fields, &fields[..3]));
        assert!(!bound(&fields[..3], &fields));
        assert!(!bound(&fields, &["α", "report", "", "α"]));
        assert!(!bound(&["a", "bc"], &["ab", "c"]));
        assert!(!bound(&["é"], &["e\u{301}"]));
    }

    #[test]
    fn hex_requires_exact_byte_width_and_lowercase() {
        assert!(hex("", 0));
        assert!(hex("0123456789abcdef", 16));
        for width in [16, 40, 64] {
            assert!(hex(&"f".repeat(width), width));
            assert!(!hex(&"f".repeat(width - 1), width));
            assert!(!hex(&"f".repeat(width + 1), width));
        }
        for value in ["0F", "A0", "0g", "0/", "0:", "00\n", "é"] {
            assert!(!hex(value, value.len()), "{value:?}");
        }
    }

    #[test]
    fn paired_names_allow_digits_but_no_empty_or_non_ascii_parts() {
        for name in ["A", "_", "0.4x", "A.b2._9", "Z.a.z.9"] {
            assert!(module_name(name), "{name}");
        }
        for name in ["", ".", ".A", "A.", "A..B", "A/B", "a-b", "a B", "α", "A.é"] {
            assert!(!module_name(name), "{name}");
        }
    }

    #[test]
    fn upload_binds_state_id_positive_bounded_size_and_exact_digest() {
        let sha = "fa".repeat(32);
        let mut asset = Upload {
            id: 1,
            state: "uploaded".to_string(),
            size: 5,
            digest: format!("sha256:{sha}"),
        };
        let invalid = Err("invalid report release asset metadata");
        assert_eq!(asset.sha256(5), Ok(sha.as_str()));
        assert_eq!(asset.sha256(4), invalid);
        asset.size = 0;
        assert_eq!(asset.sha256(5), invalid);
        asset.size = u64::MAX;
        assert_eq!(asset.sha256(u64::MAX), Ok(sha.as_str()));
        asset.size = 1;
        asset.id = 0;
        assert_eq!(asset.sha256(1), invalid);
        asset.id = u64::MAX;
        asset.state = "Uploaded".into();
        assert_eq!(asset.sha256(1), invalid);
        asset.state = "uploaded".into();
        for digest in [
            format!("SHA256:{sha}"),
            format!("xsha256:{sha}"),
            sha.clone(),
            format!("sha256:{}", sha.to_uppercase()),
            format!("sha256:{sha}0"),
            "sha256:".into(),
        ] {
            asset.digest = digest;
            assert_eq!(asset.sha256(1), invalid);
        }
    }

    #[test]
    fn compiler_inputs_only_fall_back_to_key_for_an_absent_field() {
        let mut target: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"old"})).unwrap();
        assert_eq!(target.compiler_input(), Ok("old"));
        assert_eq!(
            target.text("compiler_input"),
            Err("missing or invalid report target field")
        );
        for value in [json!(null), json!(false), json!([])] {
            target.fields.insert("compiler_input".into(), value);
            assert_eq!(target.compiler_input(), Err("invalid compiler input"));
        }
        target.fields.insert("compiler_input".into(), json!(""));
        assert_eq!(target.compiler_input(), Ok(""));
        target.fields.clear();
        assert_eq!(
            target.compiler_input(),
            Err("missing or invalid report target field")
        );
    }

    #[test]
    fn report_inputs_keep_decoder_errors_order_and_duplicates() {
        let mut target: Target<JsonFields> = serde_json::from_value(json!({"shard":"s"})).unwrap();
        assert_eq!(
            target.report_inputs().unwrap_err().to_string(),
            "missing report target field"
        );
        for value in [json!(null), json!({"a":1}), json!(["a", null])] {
            let error = Vec::<String>::deserialize(&value).unwrap_err().to_string();
            target.fields.insert("report_inputs".into(), value);
            assert_eq!(target.report_inputs().unwrap_err().to_string(), error);
        }
        target
            .fields
            .insert("report_inputs".into(), json!(["b", "a", "b"]));
        assert_eq!(target.report_inputs().unwrap(), ["b", "a", "b"]);
        target.fields.insert("report_inputs".into(), json!([]));
        assert!(target.report_inputs().unwrap().is_empty());
    }

    #[test]
    fn compiler_names_check_each_initial_and_require_the_exact_source_path() {
        for name in ["", "1", "Root.0X", "A..B", "A.ℤ", "A.a.9z"] {
            assert!(!compiler_name(name), "{name}");
        }
        assert!(compiler_name("_1.A2.Z"));
        assert!(compiler_path("_1.A2.Z", "_1/A2/Z.lean"));
        for path in [
            "_1/A2/Z",
            "_1/A2/Z.Lean",
            "_1/A2/X.lean",
            "_1.A2.Z.lean",
            "_1/A2/Z.lean/",
            "",
        ] {
            assert!(!compiler_path("_1.A2.Z", path), "{path}");
        }
    }

    #[test]
    fn compiler_requires_pinned_version_schema_and_all_three_lowercase_ids() {
        for (error, expected) in [
            (
                serde_json::from_str::<JsonRequest>("null").err().unwrap(),
                "Request",
            ),
            (
                serde_json::from_str::<JsonIndex>("null").err().unwrap(),
                "Index",
            ),
        ] {
            assert_eq!(
                error.to_string(),
                format!("invalid type: null, expected struct {expected} at line 1 column 4")
            );
        }
        let source = "a".repeat(40);
        let case = json!({
            "root":"checkout", "work":"work", "module":"A.B","source":"A/B.lean",
            "current": "b".repeat(64),
            "compiler":{"schema":"lean-module-shards-v1","kind":"compiler",
                        "version":format!("lean-modules-{source}"),"source":source,
                        "mathlib":"c".repeat(40), "targets":{}},
            "release_lookup":{"exit_code":1, "diagnostic":"later"}
        });
        let original: JsonRequest = serde_json::from_value(case.clone()).unwrap();
        assert!(original.compiler.shards.is_empty());
        assert_eq!(validate_compiler(&original), Ok(()));
        for (pointer, value) in [
            ("/compiler/schema", json!("lean-module-shards-v2")),
            ("/compiler/kind", json!("report")),
            (
                "/compiler/version",
                json!(format!("lean-modules-{source}-report")),
            ),
            ("/compiler/source", json!("d".repeat(40))),
            ("/compiler/mathlib", json!("F".repeat(40))),
            ("/current", json!("e".repeat(63))),
            ("/source", json!("A.B.lean")),
            ("/module", json!("A.D")),
        ] {
            let mut bad = case.clone();
            *bad.pointer_mut(pointer).unwrap() = value;
            let request: JsonRequest = serde_json::from_value(bad).unwrap();
            assert_eq!(
                validate_compiler(&request),
                Err("invalid prerequisite compiler identity or source path"),
                "{pointer}"
            );
        }
        for (module, commit) in [
            ("A.1X", source),
            ("A.B", "A".repeat(40)),
            ("A.B", "a".repeat(39)),
        ] {
            let mut bad = case.clone();
            bad["module"] = json!(module);
            bad["source"] = json!(format!("{}.lean", module.replace('.', "/")));
            bad["compiler"]["source"] = json!(commit);
            bad["compiler"]["version"] = json!(format!("lean-modules-{commit}"));
            let request: JsonRequest = serde_json::from_value(bad).unwrap();
            assert!(validate_compiler(&request).is_err());
        }
    }

    #[test]
    fn archive_names_keep_dots_and_sidecars_append_to_the_zip() {
        assert_eq!(
            paths("Root.Leaf"),
            [
                "lean-inspector/modules/Root.Leaf.zip",
                "lean-inspector/modules/Root.Leaf.zip.hash",
                "lean-inspector/modules/Root.Leaf.zip.trace"
            ]
        );
    }

    #[test]
    fn github_status_requires_u16_or_canonical_decimal_text() {
        for code in [0, 1, 200, 404, u16::MAX] {
            assert_eq!(github_status::<Native>(&json!(code)), Some(code));
            assert_eq!(
                github_status::<Native>(&json!(code.to_string())),
                Some(code)
            );
        }
        for value in [
            json!(null),
            json!(false),
            json!(-1),
            json!(404.0),
            json!(65536),
            json!("65536"),
            json!("0404"),
            json!("+404"),
            json!(" 404"),
            json!("404\n"),
        ] {
            assert_eq!(github_status::<Native>(&value), None, "{value}");
        }
    }

    #[test]
    fn companion_fallback_requires_four_independent_observations() {
        for code in [0, 1, 2] {
            for http in [None, Some(200), Some(404), Some(429)] {
                for status in [
                    json!(404),
                    json!("404"),
                    json!("0404"),
                    json!("+404"),
                    json!(429),
                    json!(null),
                ] {
                    for message in ["Not Found", "not found", "Not Found "] {
                        let body = json!({"message":message,"status":status}).to_string();
                        let lookup = ReleaseLookup {
                            exit_code: code,
                            http_status: http,
                            body: Some(body),
                            diagnostic: "gh".into(),
                        };
                        let e = companion_release::<Native>(&lookup).err().unwrap();
                        let fallback = code == 1
                            && http == Some(404)
                            && (status == 404 || status == "404")
                            && message == "Not Found";
                        assert_eq!(
                            e.is::<Unsupported>(),
                            fallback,
                            "{code} {http:?} {status} {message:?}"
                        );
                        if fallback {
                            assert_eq!(e.to_string(), "companion report release is missing");
                        } else if code == 0 && http == Some(200) {
                            assert!(e.is::<serde_json::Error>());
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn companion_prefers_transport_diagnostics_and_requires_success_to_decode_release() {
        let mut q = ReleaseLookup {
            exit_code: 1,
            http_status: None,
            body: None,
            diagnostic: String::new(),
        };
        let failure = |q: &ReleaseLookup| companion_release::<Native>(q).err().unwrap().to_string();
        assert_eq!(
            failure(&q),
            "companion report release lookup failed (gh exit 1, HTTP unavailable): missing or invalid GitHub response"
        );
        q.http_status = Some(429);
        q.body = Some(json!({"message":"slow down"}).to_string());
        assert_eq!(
            failure(&q),
            "companion report release lookup failed (gh exit 1, HTTP 429): slow down"
        );
        q.diagnostic = "network\n".into();
        assert_eq!(
            failure(&q),
            "companion report release lookup failed (gh exit 1, HTTP 429): network\n"
        );
        q.body =
            Some(json!({"tag_name":"v","draft":false,"prerelease":false,"assets":[]}).to_string());
        q.http_status = Some(200);
        assert_eq!(
            failure(&q),
            "companion report release lookup failed (gh exit 1, HTTP 200): network\n"
        );
        q.exit_code = 0;
        assert_eq!(companion_release::<Native>(&q).unwrap().tag_name, "v");
    }

    #[test]
    fn report_key_uses_compact_utf8_and_preserves_encoding_failure() {
        assert_eq!(
            key(json!(["Leaf", null, "α"])).unwrap(),
            "b771e067e936d1fb511f0a763ca2d135b277313a5768e9bfa84f2ea05c38f12b"
        );
        struct Broken;
        impl Record for Broken {
            type Error = &'static str;
            fn encode(&self) -> std::result::Result<Vec<u8>, Self::Error> {
                Err("encode")
            }
            fn hash(_: &[u8]) -> String {
                panic!("hash after encoding failed")
            }
        }
        assert_eq!(key(Broken), Err("encode"));
    }

    struct Observed {
        metadata: std::result::Result<u64, &'static str>,
        copied: std::result::Result<(u64, String), &'static str>,
        calls: Vec<&'static str>,
    }
    impl Payload for Observed {
        type Error = &'static str;
        type Hash = String;
        fn length(&mut self) -> std::result::Result<u64, Self::Error> {
            self.calls.push("metadata");
            self.metadata
        }
        fn copy_hash(&mut self) -> std::result::Result<(u64, String), Self::Error> {
            self.calls.push("copy");
            self.copied.clone()
        }
        fn finish(state: String) -> String {
            state
        }
        fn reject(reason: &'static str) -> Self::Error {
            reason
        }
    }

    #[test]
    fn authentication_returns_the_first_stat_length_or_read_error() {
        for (metadata, expected, calls) in [
            (Err("stat"), "stat", vec!["metadata"]),
            (
                Ok(4),
                "report asset length differs from the publication",
                vec!["metadata"],
            ),
            (Ok(5), "copy", vec!["metadata", "copy"]),
        ] {
            let mut file = Observed {
                metadata,
                copied: Err("copy"),
                calls: vec![],
            };
            assert_eq!(authenticate(&mut file, 5, &"a".repeat(64)), Err(expected));
            assert_eq!(file.calls, calls);
        }
    }

    #[test]
    fn authentication_rechecks_measured_length_and_digest_after_stat() {
        let correct = "b".repeat(64);
        let invalid = Err("report asset length or digest differs from the publication");
        for (bytes, n, expected, observed, want) in [
            (4, 4, correct.clone(), correct.clone(), Ok(())),
            (4, 3, correct.clone(), correct.clone(), invalid),
            (4, 5, correct.clone(), correct.clone(), invalid),
            (0, 0, correct.clone(), correct.clone(), invalid),
            (4, 4, correct.clone(), "c".repeat(64), invalid),
            (4, 4, "a".repeat(63), "a".repeat(63), invalid),
        ] {
            let mut file = Observed {
                metadata: Ok(bytes),
                copied: Ok((n, observed)),
                calls: vec![],
            };
            assert_eq!(authenticate(&mut file, bytes, &expected), want);
            assert_eq!(file.calls, ["metadata", "copy"]);
        }
    }

    #[test]
    fn published_commit_identity_and_flags_precede_asset_collisions() {
        let catalog = json!({"tag_name":"v1","draft":false,"prerelease":false,
            "assets":[{"name":"x"},{"name":"x"}]});
        let tag = json!({"ref":"refs/tags/v1","object":{"type":"commit","sha":"a"}});
        for (pointer, invalid) in [
            ("/draft", json!(true)),
            ("/prerelease", json!(true)),
            ("/tag_name", json!("V1")),
            ("/ref", json!("v1")),
            ("/object/type", json!("tag")),
            ("/object/sha", json!("b")),
        ] {
            let mut r = catalog.clone();
            let mut t = tag.clone();
            *r.pointer_mut(pointer)
                .or_else(|| t.pointer_mut(pointer))
                .unwrap() = invalid;
            let release: Release<UploadMap> = serde_json::from_value(r).unwrap();
            let reference: TagReference = serde_json::from_value(t).unwrap();
            assert_eq!(
                release_assets::<_, Assets<'_>>(&release, &reference, "v1", "a").err(),
                Some("release does not identify the published source")
            );
        }
    }

    #[test]
    fn assets_borrow_every_row_by_exact_name_and_reject_unrelated_duplicates() {
        let mut release: Release<UploadMap>=serde_json::from_value(json!({
            "tag_name":"v1", "draft":false,"prerelease":false,
            "assets":[{"name":"INDEX.json","label":"λ","id":1},{"name":""},{"name":"index.json","id":2}]
        })).unwrap();
        let tag: TagReference = serde_json::from_value(
            json!({"ref":"refs/tags/v1","object":{"type":"commit","sha":"a"}}),
        )
        .unwrap();
        let map: Assets<'_> = release_assets(&release, &tag, "v1", "a").unwrap();
        assert_eq!(map.len(), 3);
        for asset in &release.assets {
            assert!(std::ptr::eq(map[asset.name.as_str()], asset));
        }
        assert_eq!(map["INDEX.json"].label.as_deref(), Some("λ"));
        assert_eq!(map["index.json"].upload["id"], 2);
        release
            .assets
            .push(serde_json::from_value(json!({"name":"INDEX.json","id":3})).unwrap());
        assert_eq!(
            release_assets::<_, Assets<'_>>(&release, &tag, "v1", "a").err(),
            Some("duplicate release asset")
        );
        release.assets.clear();
        assert!(
            release_assets::<_, Assets<'_>>(&release, &tag, "v1", "a")
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn path_walk_preserves_components_symlink_rejection_and_native_errors() {
        let root = std::env::temp_dir().join(format!("admission-walk-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::create_dir(root.join("d")).unwrap();
        fs::write(root.join("d/data"), b"[7]").unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("d", root.join("link")).unwrap();
            std::os::unix::fs::symlink("d/data", root.join("leaf")).unwrap();
        }
        let fail = |p: &str| regular(location(&root, Path::new(p))).unwrap_err();
        let invalid = "report path does not identify a regular file";
        let traverses = "report path traverses a non-directory or link";
        let parsed: Vec<u8> = read(location(&root, Path::new("d//./data"))).unwrap();
        assert_eq!(parsed, [7]);
        for path in [
            "",
            ".",
            "./d/data",
            "d",
            "d/../d/data",
            "/d/data",
            "../data",
        ] {
            assert_eq!(fail(path).to_string(), invalid, "{path}");
        }
        assert_eq!(fail("d/data/x").to_string(), traverses);
        assert_eq!(fail("d/data/..").to_string(), traverses);
        assert_eq!(
            fail("missing/..")
                .downcast_ref::<io::Error>()
                .unwrap()
                .kind(),
            io::ErrorKind::NotFound
        );
        #[cfg(unix)]
        {
            assert_eq!(fail("link/data").to_string(), traverses);
            assert_eq!(fail("leaf").to_string(), invalid);
            fs::remove_file(root.join("link")).unwrap();
            fs::remove_file(root.join("leaf")).unwrap();
        }
        fs::remove_file(root.join("d/data")).unwrap();
        fs::remove_dir(root.join("d")).unwrap();
        fs::remove_dir(root).unwrap();
    }

    struct ScriptedPath<'a> {
        steps: std::collections::VecDeque<PathStep<&'static str>>,
        calls: &'a mut Vec<&'static str>,
        open: std::result::Result<&'static str, &'static str>,
    }

    impl Walk for ScriptedPath<'_> {
        type Part = &'static str;
        type Error = &'static str;
        type File = &'static str;
        fn next(&mut self) -> Option<PathStep<Self::Part>> {
            self.calls.push("next");
            self.steps.pop_front()
        }
        fn inspect(&mut self, part: Self::Part) -> std::result::Result<(bool, bool), Self::Error> {
            self.calls.push(part);
            match part {
                "dir" => Ok((true, false)),
                "leaf" => Ok((false, true)),
                "broken" => Err("stat"),
                _ => panic!(),
            }
        }
        fn peek(&mut self) -> bool {
            self.calls.push("peek");
            !self.steps.is_empty()
        }
        fn open(self) -> std::result::Result<Self::File, Self::Error> {
            self.calls.push("open");
            self.open
        }
        fn invalid(reason: &'static str) -> Self::Error {
            reason
        }
    }

    #[test]
    fn path_walk_inspects_before_peeking_and_stops_before_opening_a_non_file() {
        use PathStep::*;
        for (steps, error, expected) in [
            (
                vec![Prefix, Normal("broken")],
                "report path does not identify a regular file",
                vec!["next"],
            ),
            (
                vec![Normal("broken"), Parent],
                "stat",
                vec!["next", "broken"],
            ),
            (
                vec![Normal("leaf"), Normal("broken")],
                "report path traverses a non-directory or link",
                vec!["next", "leaf", "peek"],
            ),
            (
                vec![Normal("dir")],
                "report path does not identify a regular file",
                vec!["next", "dir", "peek"],
            ),
        ] {
            let mut calls = vec![];
            let path = ScriptedPath {
                steps: steps.into(),
                calls: &mut calls,
                open: Err("open"),
            };
            assert_eq!(regular(path), Err(error));
            assert_eq!(calls, expected);
        }
    }

    #[test]
    fn document_read_decodes_only_after_open_and_retains_each_error() {
        #[derive(Debug, PartialEq)]
        struct Row;
        impl Document<&'static str, &'static str> for Row {
            fn from_file(file: &'static str) -> std::result::Result<Self, &'static str> {
                match file {
                    "bad" => Err("decode"),
                    "good" => Ok(Row),
                    _ => panic!(),
                }
            }
        }
        for (open, want) in [
            (Err("open"), Err("open")),
            (Ok("bad"), Err("decode")),
            (Ok("good"), Ok(Row)),
        ] {
            let mut calls = vec![];
            let path = ScriptedPath {
                steps: [PathStep::Normal("dir"), PathStep::Normal("leaf")].into(),
                calls: &mut calls,
                open,
            };
            assert_eq!(read::<_, Row>(path), want);
            assert_eq!(
                calls,
                ["next", "dir", "peek", "next", "leaf", "peek", "open"]
            );
        }
    }

    #[test]
    fn receive_consumes_only_one_line_and_preserves_io_and_json_errors() {
        let mut input = io::Cursor::new(b"null\r\n[]\n{\ntrue");
        receive::<(), _>(&mut input).unwrap();
        assert_eq!(input.position(), 6);
        assert_eq!(receive::<Value, _>(&mut input).unwrap(), json!([]));
        assert!(
            receive::<Value, _>(&mut input)
                .unwrap_err()
                .is::<serde_json::Error>()
        );
        assert!(receive::<bool, _>(&mut input).unwrap());
        let eof = receive::<Value, _>(&mut input).unwrap_err();
        assert!(eof.downcast_ref::<serde_json::Error>().unwrap().is_eof());
        let mut binary = io::Cursor::new(b"\xff\nnull\n");
        let e = receive::<Value, _>(&mut binary).unwrap_err();
        assert_eq!(
            e.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::InvalidData
        );
        receive::<(), _>(&mut binary).unwrap();
    }

    #[derive(Default)]
    struct Pipe {
        bytes: Vec<u8>,
        flushed: Vec<usize>,
        stop: Option<usize>,
        fail_flush: bool,
    }
    impl Write for Pipe {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let remaining = self.stop.unwrap_or(usize::MAX) - self.bytes.len();
            if remaining == 0 {
                return Err(io::Error::other("write"));
            }
            let used = remaining.min(bytes.len());
            self.bytes.extend_from_slice(&bytes[..used]);
            Ok(used)
        }
        fn flush(&mut self) -> io::Result<()> {
            self.flushed.push(self.bytes.len());
            if self.fail_flush {
                Err(io::Error::other("flush"))
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn send_preserves_escape_bytes_and_flushes_each_complete_line_once() {
        let mut pipe = Pipe::default();
        send(&mut pipe, json!({"error":"A\n\"α\""})).unwrap();
        let line = "{\"error\":\"A\\n\\\"α\\\"\"}\n";
        assert_eq!(pipe.bytes, line.as_bytes());
        send(&mut pipe, json!(null)).unwrap();
        assert_eq!(pipe.flushed, [line.len(), line.len() + 5]);
        assert_eq!(&pipe.bytes[line.len()..], b"null\n");
    }

    #[test]
    fn send_preserves_partial_bytes_and_never_flushes_after_failed_writes() {
        for stop in 0..5 {
            let mut pipe = Pipe {
                stop: Some(stop),
                fail_flush: true,
                ..Default::default()
            };
            assert_eq!(
                send(&mut pipe, json!(null)).unwrap_err().to_string(),
                "write"
            );
            assert_eq!(pipe.bytes, &b"null\n"[..stop]);
            assert!(pipe.flushed.is_empty());
        }
        let mut pipe = Pipe {
            fail_flush: true,
            ..Default::default()
        };
        assert_eq!(
            send(&mut pipe, json!(null)).unwrap_err().to_string(),
            "flush"
        );
        assert_eq!(pipe.bytes, b"null\n");
        assert_eq!(pipe.flushed, [5]);
    }

    fn choose_module(inc: &[&str], exc: &[&str]) -> Result<()> {
        let report_modules = PathSet {
            include: inc
                .iter()
                .map(|p| Include {
                    pattern: p.to_string(),
                    _optional: true,
                })
                .collect(),
            exclude: exc.iter().map(|p| p.to_string()).collect(),
        };
        select_module::<Native>(Ok(ReportSelection { report_modules }), "Dir/Leaf.lean")
    }

    #[test]
    fn selection_keeps_the_first_bad_include_even_after_a_match() {
        let read_error = select_module::<Native>(Err("checkout".into()), "source").unwrap_err();
        assert_eq!(read_error.to_string(), "checkout");
        assert!(!read_error.is::<Unsupported>());
        let error = choose_module(&["Dir/**", "later?", "other?"], &["first?"]).unwrap_err();
        assert_eq!(
            error.to_string(),
            "unsafe report_modules pattern \"later?\""
        );
        assert!(!error.is::<Unsupported>());
    }

    #[test]
    fn selection_checks_late_exclusions_even_when_selection_is_already_decided() {
        for inc in [vec![], vec!["Dir/*"], vec!["Other.lean"]] {
            let error = choose_module(&inc, &["Dir/*", "bad?", "end?"]).unwrap_err();
            assert_eq!(error.to_string(), "unsafe report_modules pattern \"bad?\"");
            assert!(!error.is::<Unsupported>());
        }
    }

    #[test]
    fn selection_requires_a_hit_and_no_exclusion_for_optional_patterns_too() {
        assert!(choose_module(&["Other.lean", "Dir/**/Leaf.lean"], &["**/Other.lean"]).is_ok());
        for (inc, exc) in [
            (vec![], vec![]),
            (vec!["dir/*"], vec![]),
            (vec!["**"], vec!["Other", "**/Leaf.lean"]),
        ] {
            let e = choose_module(&inc, &exc).unwrap_err();
            assert!(e.is::<Unsupported>());
            assert_eq!(
                e.to_string(),
                "module is outside the checkout report selection"
            );
        }
    }

    struct ArchiveProbe {
        rows: BTreeMap<String, ManifestRow>,
        checked: Vec<String>,
        stop: Option<usize>,
    }

    impl Archive for ArchiveProbe {
        type Error = &'static str;
        type Manifest = BTreeMap<String, ManifestRow>;
        fn load(&mut self, file: &str) -> std::result::Result<Self::Manifest, Self::Error> {
            assert_eq!(file, "report/shard-members.json");
            if self.stop == Some(0) {
                return Err("manifest");
            }
            Ok(std::mem::take(&mut self.rows))
        }
        fn count(rows: &Self::Manifest) -> usize {
            Staged::count(rows)
        }
        fn get<'a>(rows: &'a Self::Manifest, name: &str) -> Option<&'a ManifestRow> {
            Staged::get(rows, name)
        }
        fn sorted(row: &ManifestRow) -> [&str; 3] {
            Staged::sorted(row)
        }
        fn visit(&mut self, root: &str, path: &str) -> std::result::Result<(), Self::Error> {
            assert_eq!(root, "report");
            self.checked.push(path.into());
            if self.stop == Some(self.checked.len()) {
                Err("open")
            } else {
                Ok(())
            }
        }
        fn reject(reason: &'static str) -> Self::Error {
            reason
        }
    }

    fn staging(stop: Option<usize>) -> ArchiveProbe {
        let rows = ["Z", "A"]
            .into_iter()
            .map(|name| {
                let [zip, hash, trace] = paths(name);
                (
                    name.into(),
                    ManifestRow {
                        paths: [trace, zip, hash],
                        report: true,
                    },
                )
            })
            .collect();
        ArchiveProbe {
            rows,
            checked: vec![],
            stop,
        }
    }

    #[test]
    fn archive_visits_members_in_index_order_but_returns_original_manifest_order() {
        let expected: Vec<_> = ["Z", "A"].into_iter().flat_map(paths).collect();
        for stop in 0..=7 {
            let mut io = staging(Some(stop));
            let want = io.rows["Z"].paths.clone();
            let out = archive_paths(&mut io, "Z", &["Z".into(), "A".into()], 7);
            assert_eq!(io.checked, &expected[..stop.min(6)]);
            assert_eq!(
                out,
                match stop {
                    0 => Err("manifest"),
                    7 => Ok(want),
                    _ => Err("open"),
                }
            );
        }
    }

    #[test]
    fn archive_flags_and_ownership_precede_opening_each_triple() {
        for change in 0..3 {
            let mut io = staging(None);
            let second = io.rows.get_mut("A").unwrap();
            match change {
                0 => second.report = false,
                1 => second.paths[1] = second.paths[0].clone(),
                _ => second.paths = paths("Z"),
            }
            let result = archive_paths(&mut io, "Z", &["Z".into(), "A".into()], 7);
            assert_eq!(
                result,
                Err("report archive paths differ from module ownership")
            );
            assert_eq!(io.checked, paths("Z"));
        }
    }

    #[test]
    fn archive_requires_three_files_per_member_plus_manifest_before_target_lookup() {
        let names = ["A".into(), "Z".into()];
        for n in [0, 6, 8, u64::MAX] {
            let mut io = staging(None);
            assert_eq!(
                archive_paths(&mut io, "unknown", &names, n),
                Err("report archive members differ from the index")
            );
            assert!(io.checked.is_empty());
        }
        let mut io = staging(None);
        assert_eq!(
            archive_paths(&mut io, "A", &["Z".into(), "missing".into()], 7),
            Err("report archive members differ from the index")
        );
        assert_eq!(io.checked, paths("Z"));
        let mut io = staging(None);
        assert_eq!(
            archive_paths(&mut io, "unknown", &names, 7),
            Err("requested module absent from report archive")
        );
        assert_eq!(io.checked.len(), 6);
    }

    #[test]
    fn pairing_requires_every_publication_field_and_treats_absent_parent_as_empty() {
        let c:JsonIndex=serde_json::from_value(json!({"schema":"s","kind":"compiler","version":"v","source":"commit","mathlib":"math","targets":{}})).unwrap();
        let row = json!({"schema":"s","kind":"report","version":"v-report","compiler_version":"v","source":"commit","mathlib":"math","targets":{}});
        let parse = |value| serde_json::from_value::<JsonIndex>(value).unwrap();
        assert!(paired_publication(&c, &parse(row.clone()), "v-report"));
        for name in [
            "schema",
            "kind",
            "version",
            "compiler_version",
            "source",
            "mathlib",
        ] {
            let mut wrong = row.clone();
            wrong[name] = json!("x");
            assert!(!paired_publication(&c, &parse(wrong), "v-report"), "{name}");
        }
        let mut no_parent = row;
        no_parent
            .as_object_mut()
            .unwrap()
            .remove("compiler_version");
        let report = parse(no_parent);
        assert!(!paired_publication(&c, &report, "v-report"));
        let mut empty = c;
        empty.version.clear();
        assert!(paired_publication(&empty, &report, "v-report"));
    }

    #[test]
    fn only_local_inputs_read_the_target_key_and_use_the_original_digest() {
        let mut t: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"root","report_inputs":["Root.Leaf","X"]}))
                .unwrap();
        let run = |target: &Target<JsonFields>| local_report(target, "Root.Leaf", &"c".repeat(64));
        assert!(!run(&t).unwrap());
        for value in [json!(["X"]), json!([]), json!(["Root.Leaf", "Root.Leaf"])] {
            t.fields.insert("report_inputs".into(), value);
            assert!(!run(&t).unwrap());
        }
        t.fields
            .insert("report_inputs".into(), json!(["Root.Leaf"]));
        assert_eq!(
            run(&t).unwrap_err().to_string(),
            "missing or invalid report target field"
        );
        t.fields.insert(
            "key".into(),
            json!("5d1bfdafd29e00c6733b9de8307877c8aa87f7828b6c7795dbb294c01c374df5"),
        );
        assert!(run(&t).unwrap());
        assert!(!local_report(&t, "Root.Leaf", "other").unwrap());
        t.fields.insert("report_inputs".into(), json!(null));
        assert!(run(&t).unwrap_err().is::<serde_json::Error>());
    }

    #[test]
    fn report_then_compiler_input_errors_precede_shard_divergence() {
        let mut c: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"c","key":"old","compiler_input":null})).unwrap();
        let mut r: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"r","key":"old"})).unwrap();
        assert_eq!(
            paired_target(&c, &r, "old"),
            Err("missing or invalid report target field")
        );
        r.fields.insert("compiler_input".into(), json!("old"));
        assert_eq!(paired_target(&c, &r, "old"), Err("invalid compiler input"));
        c.fields.remove("compiler_input");
        let different = Err("report differs from the admitted compiler target");
        assert_eq!(paired_target(&c, &r, "old"), different);
        r.shard = "c".into();
        assert_eq!(paired_target(&c, &r, "old"), Ok(()));
        assert_eq!(paired_target(&c, &r, "new"), different);
        c.fields.insert("compiler_input".into(), json!("other"));
        assert_eq!(paired_target(&c, &r, "old"), different);
    }

    #[test]
    fn member_keys_borrow_each_name_and_key_including_repetitions() {
        let a = "AAA".to_owned();
        let z = "Z".to_owned();
        let first: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"k1"})).unwrap();
        let second: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"k2"})).unwrap();
        let rows = [
            (z.as_str(), &second),
            (a.as_str(), &first),
            (z.as_str(), &second),
        ];
        let actual = member_keys(&rows).unwrap();
        assert_eq!(actual, [["Z", "k2"], ["AAA", "k1"], ["Z", "k2"]]);
        assert!(std::ptr::eq(actual[1][0], a.as_str()));
        assert!(std::ptr::eq(actual[0][1], second.text("key").unwrap()));
        let bad: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":null})).unwrap();
        assert_eq!(
            member_keys(&[(&z, &second), (&a, &bad)]),
            Err("missing or invalid report target field")
        );
    }

    #[test]
    fn indexed_members_require_identical_order_and_length() {
        let a = "A".to_owned();
        let b = "B".to_owned();
        let t = Target {
            shard: "s".into(),
            fields: (),
        };
        let rows = [(a.as_str(), &t), (b.as_str(), &t)];
        assert!(ordered_names(&rows, &[a.clone(), b.clone()]));
        for wrong in [
            vec![],
            vec![a.clone()],
            vec![a.clone(), a.clone()],
            vec![b.clone(), a.clone()],
            vec![a.clone(), b.clone(), b.clone()],
        ] {
            assert!(!ordered_names(&rows, &wrong));
        }
    }

    #[test]
    fn shard_requires_report_kind_fingerprint_and_both_suffixed_keys() {
        let name = "A".to_owned();
        let target = Target {
            shard: "s".into(),
            fields: (),
        };
        let rows = [(name.as_str(), &target)];
        let raw = json!({"version":"owner","members":["A"],"artifact_kind":"report",
            "fingerprint":"fp","key":"tool-report","asset":"tool-report"});
        let check = |value| {
            let shard: Shard<JsonFields> = serde_json::from_value(value).unwrap();
            report_shard(&rows, &shard, "fp", "tool")
        };
        assert!(check(raw.clone()));
        for (name, value) in [
            ("members", json!(["B"])),
            ("fingerprint", json!("other")),
            ("artifact_kind", json!("compiler")),
            ("key", json!("tool")),
            ("asset", json!("tool-reports")),
        ] {
            let mut wrong = raw.clone();
            wrong[name] = value;
            assert!(!check(wrong), "{name}");
        }
    }

    #[test]
    fn member_lookup_precedes_spelling_and_key_checks_before_membership() {
        let shard = CompilerShard {
            key: "k".into(),
            members: vec![],
        };
        let target: Target<JsonFields> = serde_json::from_value(json!({"shard":"s"})).unwrap();
        let mismatch = Err("report shard member differs from the paired compiler");
        assert_eq!(
            paired_member("..", &target, None, &shard, "s"),
            Err("missing paired compiler member")
        );
        assert_eq!(
            paired_member("..", &target, Some(&target), &shard, "s"),
            mismatch
        );
        assert_eq!(
            paired_member("A", &target, Some(&target), &shard, "s"),
            Err("missing or invalid report target field")
        );
        let valid: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"a".repeat(64)})).unwrap();
        assert_eq!(
            paired_member("A", &valid, Some(&target), &shard, "s"),
            mismatch
        );
    }

    #[test]
    fn member_uses_exact_name_lowercase_key_and_compiler_fallback_only() {
        let mut shard = CompilerShard {
            key: "k".into(),
            members: vec!["A".into(), "1.b".into(), "1.B".into(), "1.B".into()],
        };
        let mut r: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"a".repeat(64),"compiler_input":"id"}))
                .unwrap();
        let c: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"id"})).unwrap();
        let mismatch = Err("report shard member differs from the paired compiler");
        assert_eq!(paired_member("1.B", &r, Some(&c), &shard, "s"), Ok(()));
        assert_eq!(
            paired_member("1.B", &r, Some(&c), &shard, "other"),
            mismatch
        );
        shard.members.truncate(2);
        assert_eq!(paired_member("1.B", &r, Some(&c), &shard, "s"), mismatch);
        for k in ["F".repeat(64), "0".repeat(65), "0".repeat(63)] {
            r.fields.insert("key".into(), json!(k));
            assert_eq!(paired_member("1.b", &r, Some(&c), &shard, "s"), mismatch);
        }
    }

    #[test]
    fn member_compiler_input_error_precedes_report_input_and_physical_mismatch() {
        let shard = CompilerShard {
            key: "k".into(),
            members: vec!["A".into()],
        };
        let mut r: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"s","key":"1".repeat(64)})).unwrap();
        let mut c: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"other","compiler_input":null,"key":"old"}))
                .unwrap();
        assert_eq!(
            paired_member("A", &r, Some(&c), &shard, "s"),
            Err("invalid compiler input")
        );
        c.fields.insert("compiler_input".into(), json!("new"));
        assert_eq!(
            paired_member("A", &r, Some(&c), &shard, "s"),
            Err("missing or invalid report target field")
        );
        r.fields.insert("compiler_input".into(), json!("old"));
        assert_eq!(
            paired_member("A", &r, Some(&c), &shard, "other"),
            Err("report shard member differs from the paired compiler")
        );
        r.fields.insert("compiler_input".into(), json!("new"));
        assert_eq!(paired_member("A", &r, Some(&c), &shard, "other"), Ok(()));
    }

    #[test]
    fn physical_members_retain_borrowed_map_order_and_ignore_other_shards() {
        let table: BTreeMap<String, Target<JsonFields>> = serde_json::from_value(json!({
            "z":{"shard":"p","key":"last"},"a":{"shard":"P","key":false},
            "A":{"shard":"p","key":"first"},"B":{"shard":"p.1"}
        }))
        .unwrap();
        let members = shard_members(&table, "p");
        assert_eq!(
            member_keys(&members).unwrap(),
            [["A", "first"], ["z", "last"]]
        );
        let (name, row) = table.get_key_value("A").unwrap();
        assert!(std::ptr::eq(members[0].0, name.as_str()));
        assert!(std::ptr::eq(members[0].1, row));
        assert!(shard_members(&table, "missing").is_empty());
    }

    #[test]
    fn physical_members_fail_at_the_first_mismatched_compiler_row() {
        let r: Target<JsonFields> =
            serde_json::from_value(json!({"shard":"p","key":"a".repeat(64),"compiler_input":"id"}))
                .unwrap();
        let mut compiler: BTreeMap<String, Target<JsonFields>> = serde_json::from_value(json!({
            "A":{"shard":"p","compiler_input":null}, "C":{"shard":"q","key":"id"}
        }))
        .unwrap();
        let shard = CompilerShard {
            key: "z".into(),
            members: vec!["C".into(), "B".into(), "A".into()],
        };
        let rows = [("A", &r), ("B", &r), ("C", &r)];
        assert_eq!(
            validate_members(&rows, &compiler, &shard, "p"),
            Err("invalid compiler input")
        );
        compiler
            .get_mut("A")
            .unwrap()
            .fields
            .insert("compiler_input".into(), json!("id"));
        assert_eq!(
            validate_members(&rows, &compiler, &shard, "p"),
            Err("missing paired compiler member")
        );
        compiler.insert(
            "B".into(),
            serde_json::from_value(json!({"shard":"p","key":"id"})).unwrap(),
        );
        assert_eq!(
            validate_members(&rows, &compiler, &shard, "p"),
            Err("report shard member differs from the paired compiler")
        );
        compiler.get_mut("C").unwrap().shard = "p".into();
        assert_eq!(validate_members(&rows, &compiler, &shard, "p"), Ok(()));
    }

    #[test]
    fn physical_members_accept_compiler_supersets_and_only_check_borrowed_rows() {
        let table: BTreeMap<String, Target<JsonFields>> = serde_json::from_value(json!({
            "M":{"shard":"p","key":"2".repeat(64),"compiler_input":"id"},"extra":{"shard":"other"}
        }))
        .unwrap();
        let compiler: BTreeMap<String, Target<JsonFields>> = serde_json::from_value(json!({
            "M":{"shard":"p","key":"id"}, "extra":{"shard":"p","compiler_input":null}
        }))
        .unwrap();
        let shard = CompilerShard {
            key: "tool".into(),
            members: vec!["extra".into(), "M".into()],
        };
        assert_eq!(
            validate_members(&shard_members(&table, "p"), &compiler, &shard, "p"),
            Ok(())
        );
        assert_eq!(validate_members(&[], &compiler, &shard, "p"), Ok(()));
    }

    fn paired_indices() -> (JsonRequest, JsonIndex) {
        let current = "c".repeat(64);
        let id = "5d1bfdafd29e00c6733b9de8307877c8aa87f7828b6c7795dbb294c01c374df5";
        let fp = "52767edc0688ec3ce07caad4d29a4eac8dd04308fb28f50727a6a3ba1e78fff3";
        let req=serde_json::from_value(json!({
            "compiler":{"schema":SCHEMA,"kind":"compiler","version":"v","source":"commit","mathlib":"b".repeat(40),
                "targets":{"Root.Leaf":{"shard":"p","key":current}},
                "shards":{"p":{"key":"tool","members":["Root.Leaf","Root.More"]}}},
            "root":".","work":".","source":"Root/Leaf.lean","current":current,
            "module":"Root.Leaf","release_lookup":{"exit_code":0,"diagnostic":""}
        })).unwrap();
        let report=serde_json::from_value(json!({
            "schema":SCHEMA,"kind":"report","version":"v-report","source":"commit","mathlib":"b".repeat(40),"compiler_version":"v",
            "targets":{"Root.Leaf":{"shard":"p","key":id,"compiler_input":current,"report_inputs":["Root.Leaf"]}},
            "shards":{"p":{"artifact_kind":"report","key":"tool-report","asset":"tool-report",
                "version":"another-owner","members":["Root.Leaf"],"fingerprint":fp,"bytes":17,"marker":null}}
        })).unwrap();
        (req, report)
    }

    #[test]
    fn pairing_only_falls_back_for_unselected_or_nonlocal_report_inputs() {
        let (mut req, mut report) = paired_indices();
        req.compiler.targets.clear();
        let mut row = report.targets.remove("Root.Leaf").unwrap();
        let failure = |report: &JsonIndex, v: &str| {
            let e = paired_shard(&req, report, v).err().unwrap();
            (e.is::<Unsupported>(), e.to_string())
        };
        assert_eq!(
            failure(&report, "bad"),
            (false, "unpaired report publication".into())
        );
        assert_eq!(
            failure(&report, "v-report"),
            (true, "module needs the report selection reader".into())
        );
        row.fields.insert("report_inputs".into(), json!([]));
        report.targets.insert("Root.Leaf".into(), row);
        assert_eq!(
            failure(&report, "v-report"),
            (true, "module has additional report inputs".into())
        );
        report
            .targets
            .get_mut("Root.Leaf")
            .unwrap()
            .fields
            .insert("report_inputs".into(), json!(null));
        let (fallback, msg) = failure(&report, "v-report");
        assert!(!fallback && msg.contains("null"), "{msg}");
        report
            .targets
            .get_mut("Root.Leaf")
            .unwrap()
            .fields
            .insert("report_inputs".into(), json!(["Root.Leaf"]));
        assert_eq!(
            failure(&report, "v-report"),
            (false, "missing compiler target".into())
        );
    }

    #[test]
    fn pairing_checks_compiler_shard_and_decoder_before_report_lookup() {
        let (mut req, mut report) = paired_indices();
        let failure = |req: &JsonRequest, report: &JsonIndex| {
            let e = paired_shard(req, report, "v-report").err().unwrap();
            assert!(!e.is::<Unsupported>());
            e.to_string()
        };
        let tool = req.compiler.shards.remove("p").unwrap();
        report.shards.clear();
        assert_eq!(failure(&req, &report), "missing paired compiler shard");
        req.compiler.shards.insert("p".into(), Value::Null);
        assert!(failure(&req, &report).contains("CompilerShard"));
        req.compiler.shards.insert("p".into(), tool);
        assert_eq!(failure(&req, &report), "missing report shard");
        report.shards.insert("p".into(), Value::Null);
        assert!(failure(&req, &report).contains("struct Shard"));
    }

    #[test]
    fn pairing_retains_archive_and_owner_and_requires_keys_before_fingerprint_and_members() {
        let (req, mut report) = paired_indices();
        let admitted = paired_shard(&req, &report, "v-report").unwrap();
        assert_eq!(admitted.version, "another-owner");
        assert_eq!(admitted.archive["bytes"], 17);
        assert_eq!(admitted.archive.get("marker"), Some(&Value::Null));
        report.targets.insert(
            "Z".into(),
            serde_json::from_value(json!({"shard":"p"})).unwrap(),
        );
        let failure = |report: &JsonIndex| {
            let e = paired_shard(&req, report, "v-report").err().unwrap();
            assert!(!e.is::<Unsupported>());
            e.to_string()
        };
        assert_eq!(failure(&report), "missing or invalid report target field");
        report
            .targets
            .get_mut("Z")
            .unwrap()
            .fields
            .insert("key".into(), json!("x"));
        assert_eq!(
            failure(&report),
            "report shard differs from compiler membership or fingerprint"
        );
        report.shards.get_mut("p").unwrap()["members"] = json!(["Root.Leaf", "Z"]);
        let pairs = json!([
            [
                "Root.Leaf",
                report.targets["Root.Leaf"].text("key").unwrap()
            ],
            ["Z", "x"]
        ]);
        let expected = key(json!([[SCHEMA, "report"], "b".repeat(40), pairs])).unwrap();
        report.shards.get_mut("p").unwrap()["fingerprint"] = json!(expected);
        assert_eq!(failure(&report), "missing paired compiler member");
    }

    #[test]
    fn report_version_appends_one_suffix_to_the_original_compiler_version() {
        assert_eq!(companion_version(""), "-report");
        assert_eq!(companion_version("v-report"), "v-report-report");
        assert_eq!(companion_version("a/α "), "a/α -report");
    }

    #[test]
    fn index_requires_the_exact_verified_label_before_decoding_metadata() {
        for (name, label) in [
            ("Index.json", json!("verified-report-index")),
            ("index.json", Value::Null),
            ("index.json", json!("verified-Report-index")),
            ("index.json", json!("verified-report-index ")),
        ] {
            let row: Asset<UploadMap> =
                serde_json::from_value(json!({"name":name,"label":label,"id":false})).unwrap();
            let table: Assets<'_> = BTreeMap::from([(row.name.as_str(), &row)]);
            assert_eq!(
                index_upload(&table),
                Err("promotion requires the rolling publication reader")
            );
        }
        let row: Asset<UploadMap> = serde_json::from_value(
            json!({"name":"index.json","label":"verified-report-index","id":false}),
        )
        .unwrap();
        let table: Assets<'_> = BTreeMap::from([(row.name.as_str(), &row)]);
        assert!(std::ptr::eq(index_upload(&table).unwrap(), &row.upload));
    }

    #[test]
    fn archive_uses_asset_name_and_owner_only_without_requiring_the_index_label() {
        let (req, report) = paired_indices();
        let mut shard = paired_shard(&req, &report, "v-report").unwrap();
        let item: Asset<UploadMap> =
            serde_json::from_value(json!({"name":"tool-report","id":null})).unwrap();
        let table: Assets<'_> = BTreeMap::from([(item.name.as_str(), &item)]);
        let absent = Err("report shard uses a separate publication owner");
        assert_eq!(shard_upload(&table, &shard, "v-report"), absent);
        assert!(std::ptr::eq(
            shard_upload(&table, &shard, "another-owner").unwrap(),
            &item.upload
        ));
        shard.asset = "Tool-report".into();
        assert_eq!(shard_upload(&table, &shard, "another-owner"), absent);
    }

    #[test]
    fn archive_checks_numeric_bytes_then_digest_type_then_release_decoder() {
        let raw = UploadMap::new();
        let check = |value| {
            let fields: JsonFields = serde_json::from_value(value).unwrap();
            archive_descriptor(&fields, &raw).unwrap_err().to_string()
        };
        for value in [Value::Null, json!(-1), json!(1.0), json!("17"), json!(true)] {
            assert_eq!(
                check(json!({"bytes":value,"sha256":false})),
                "invalid report shard length"
            );
        }
        assert_eq!(check(json!({"bytes":0})), "invalid report shard digest");
        assert_eq!(
            check(json!({"bytes":1,"sha256":null})),
            "invalid report shard digest"
        );
        assert_eq!(
            check(json!({"bytes":1,"sha256":""})),
            raw.deserialize_upload().err().unwrap().to_string()
        );
    }

    #[test]
    fn archive_rejects_oversize_as_metadata_and_undersize_as_difference() {
        let sha = "a".repeat(64);
        let fields: JsonFields = serde_json::from_value(json!({"bytes":17,"sha256":sha})).unwrap();
        for (n, msg) in [
            (18, "invalid report release asset metadata"),
            (0, "invalid report release asset metadata"),
            (
                16,
                "report shard length or digest differs from release asset metadata",
            ),
        ] {
            let raw: UploadMap = serde_json::from_value(
                json!({"id":7,"size":n,"state":"uploaded","digest":format!("sha256:{sha}")}),
            )
            .unwrap();
            assert_eq!(
                archive_descriptor(&fields, &raw).unwrap_err().to_string(),
                msg
            );
        }
    }

    #[test]
    fn archive_requires_the_same_lowercase_digest_and_borrows_the_index_text() {
        let sha = "a".repeat(64);
        let raw: UploadMap = serde_json::from_value(
            json!({"id":7,"size":u64::MAX,"state":"uploaded","digest":format!("sha256:{sha}")}),
        )
        .unwrap();
        for other in [
            "b".repeat(64),
            "a".repeat(63),
            "A".repeat(64),
            format!("sha256:{sha}"),
        ] {
            let fields: JsonFields =
                serde_json::from_value(json!({"bytes":u64::MAX,"sha256":other})).unwrap();
            assert_eq!(
                archive_descriptor(&fields, &raw).unwrap_err().to_string(),
                "report shard length or digest differs from release asset metadata"
            );
        }
        let fields: JsonFields =
            serde_json::from_value(json!({"bytes":u64::MAX,"sha256":sha})).unwrap();
        let (id, n, text) = archive_descriptor(&fields, &raw).unwrap();
        assert_eq!((id, n, text), (7, u64::MAX, sha.as_str()));
        assert!(std::ptr::eq(text, fields["sha256"].as_str().unwrap()));
    }

    #[test]
    fn observation_keeps_the_two_digests_separate_and_preserves_the_rejection_text() {
        let ok = serde_json::from_value(
            json!({"inspector":"valid","document_sha256":"d","lake_hashes":["l"]}),
        )
        .unwrap();
        assert_eq!(inspection(ok), Ok(("d".into(), "l".into())));
        let no =
            serde_json::from_value(json!({"inspector":"invalid","error":"fatal α\n"})).unwrap();
        assert_eq!(inspection(no), Err("fatal α\n".into()));
        for hashes in [json!([]), json!(["a", "b"]), Value::Null] {
            assert!(
                serde_json::from_value::<Observations>(
                    json!({"inspector":"valid","document_sha256":"d","lake_hashes":hashes})
                )
                .is_err()
            );
        }
    }

    #[test]
    fn identifies_inspected_document_only_with_the_current_module_source_and_prefixed_hash() {
        let raw = json!({"schema":FORMAT,"modules":[{"module":"A","source_path":"A.lean","source_sha256":"sha256:α"}]});
        let check = |doc, sha: &str| {
            identifies_document(
                &serde_json::from_value(doc).unwrap(),
                "A",
                "A.lean",
                "α",
                "doc",
                sha,
            )
        };
        assert!(check(raw.clone(), "doc"));
        assert!(!check(raw.clone(), "Doc"));
        for (pointer, other) in [
            ("/schema", "report-v1"),
            ("/modules/0/module", "a"),
            ("/modules/0/source_path", "./A.lean"),
            ("/modules/0/source_sha256", "α"),
            ("/modules/0/source_sha256", "sha256:Α"),
        ] {
            let mut bad = raw.clone();
            *bad.pointer_mut(pointer).unwrap() = json!(other);
            assert!(!check(bad, "doc"), "{pointer}");
        }
    }

    #[test]
    fn lake_requires_a_valid_hash_and_a_text_output_before_reopening_files() {
        let work = Path::new("");
        let check = |hash: &str, trace: &Value| {
            recheck_lake(
                location(work, Path::new("../blocked")),
                location(work, Path::new("../forbidden")),
                hash,
                trace,
                "",
                "z",
                "t",
            )
            .unwrap_err()
            .to_string()
        };
        for hash in ["", "0123456789abcdeF", "0123456789abcdef0"] {
            assert_eq!(
                check(hash, &Value::Null),
                "report differs from its Lake output or sidecar"
            );
        }
        for trace in [Value::Null, json!({}), json!({"outputs":[]})] {
            assert_eq!(
                check("0123456789abcdef", &trace),
                "missing report Lake output"
            );
        }
    }

    #[test]
    fn lake_reopens_zip_then_trace_even_after_sidecar_or_output_mismatch() {
        const HASH: &str = "0123456789abcdef";
        let base = std::env::temp_dir().join(format!("paired-recheck-{}", std::process::id()));
        fs::create_dir(&base).unwrap();
        let zip = Path::new("artifact.zip");
        let trace = Path::new("artifact.zip.trace");
        let data = json!({"outputs":"wrong"});
        let check = || {
            recheck_lake(
                location(&base, zip),
                location(&base, trace),
                HASH,
                &data,
                "wrong",
                "old",
                "old",
            )
            .unwrap_err()
        };
        fs::create_dir(base.join(trace)).unwrap();
        assert_eq!(
            check().downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        fs::write(base.join(zip), b"new").unwrap();
        assert_eq!(
            check().to_string(),
            "report path does not identify a regular file"
        );
        fs::remove_dir(base.join(trace)).unwrap();
        fs::write(base.join(trace), b"contents").unwrap();
        assert_eq!(
            check().to_string(),
            "report differs from its Lake output or sidecar"
        );
        fs::remove_file(base.join(zip)).unwrap();
        fs::remove_file(base.join(trace)).unwrap();
        fs::remove_dir(base).unwrap();
    }

    #[test]
    fn lake_binds_the_exact_output_suffix_sidecar_and_both_fresh_digests() {
        let hash = "0123456789abcdef";
        let base = std::env::temp_dir().join(format!("paired-output-{}", std::process::id()));
        fs::create_dir(&base).unwrap();
        fs::write(base.join("zip"), b"zip").unwrap();
        fs::write(base.join("trace"), b"trace").unwrap();
        let z = format!("{:x}", Sha256::digest(b"zip"));
        let t = format!("{:x}", Sha256::digest(b"trace"));
        let check = |name: &str, text: &str, zip: &str, trace: &str| {
            recheck_lake(
                location(&base, Path::new("zip")),
                location(&base, Path::new("trace")),
                hash,
                &json!({"outputs":name}),
                text,
                zip,
                trace,
            )
            .map_err(|e| e.to_string())
        };
        let name = "0123456789abcdef.zip";
        assert_eq!(check(name, hash, &z, &t), Ok(()));
        let diff = Err("report differs from its Lake output or sidecar".to_owned());
        assert_eq!(check(hash, hash, &z, &t), diff);
        assert_eq!(check(name, "0123456789abcdef\n", &z, &t), diff);
        assert_eq!(check(name, hash, &t, &t), diff);
        assert_eq!(check(name, hash, &z, &z), diff);
        fs::remove_file(base.join("zip")).unwrap();
        fs::remove_file(base.join("trace")).unwrap();
        fs::remove_dir(base).unwrap();
    }

    impl Seekable for Observed {
        fn rewind(mut self) -> std::result::Result<Self, Self::Error> {
            if self.calls.first() == Some(&"unseekable") {
                return Err("rewind");
            }
            self.calls.push("rewind");
            Ok(self)
        }
    }
    #[derive(PartialEq, Debug)]
    struct Decoded(Vec<&'static str>);
    impl Document<Observed, &'static str> for Decoded {
        fn from_file(mut file: Observed) -> std::result::Result<Self, &'static str> {
            if file.calls.last() != Some(&"rewind") {
                return Err("not rewound");
            }
            if file.calls.first() == Some(&"broken") {
                return Err("decode");
            }
            file.calls.push("decode");
            Ok(Decoded(file.calls))
        }
    }
    fn seek_probe(flags: Vec<&'static str>) -> Observed {
        Observed {
            metadata: Ok(4),
            copied: Ok((4, "a".repeat(64))),
            calls: flags,
        }
    }
    #[test]
    fn index_authenticates_the_same_descriptor_before_rewind_and_decode() {
        let sha = "a".repeat(64);
        let parse = |file| read_index::<_, Decoded>(file, 4, &sha);
        assert_eq!(
            parse(seek_probe(vec![])),
            Ok(Decoded(vec!["metadata", "copy", "rewind", "decode"]))
        );
        assert_eq!(parse(seek_probe(vec!["unseekable"])), Err("rewind"));
        assert_eq!(parse(seek_probe(vec!["broken"])), Err("decode"));
        let mut bad = seek_probe(vec!["unseekable"]);
        bad.copied = Ok((4, "b".repeat(64)));
        assert_eq!(
            parse(bad),
            Err("report asset length or digest differs from the publication")
        );
        let mut bad = seek_probe(vec!["broken"]);
        bad.metadata = Err("stat");
        assert_eq!(parse(bad), Err("stat"));
    }

    #[test]
    fn inspected_document_hashes_before_rewind_without_requesting_metadata() {
        let parse = |file| inspection_document::<_, Decoded>(file);
        let mut probe = seek_probe(vec![]);
        probe.metadata = Err("metadata not requested");
        assert_eq!(
            parse(probe),
            Ok(("a".repeat(64), Decoded(vec!["copy", "rewind", "decode"])))
        );
        assert_eq!(parse(seek_probe(vec!["unseekable"])), Err("rewind"));
        assert_eq!(parse(seek_probe(vec!["broken"])), Err("decode"));
        let mut bad = seek_probe(vec!["unseekable"]);
        bad.copied = Err("read");
        assert_eq!(parse(bad), Err("read"));
    }

    impl AdmissionError for &'static str {
        fn unavailable(message: &'static str) -> Self {
            assert_eq!(
                message,
                "the independent Inspector is required for paired reports"
            );
            "fallback"
        }
    }

    #[test]
    fn staged_digest_and_manifest_errors_precede_inspector_availability() {
        let names = ["Z".to_owned(), "A".to_owned()];
        let unpacked = Unpacked {
            members: 7,
            inspector_available: false,
        };
        let mut archive = staging(None);
        assert_eq!(
            verify_unpack(
                seek_probe(vec![]),
                4,
                &"b".repeat(64),
                &mut archive,
                "A",
                &names,
                &unpacked
            ),
            Err("report asset length or digest differs from the publication")
        );
        assert_eq!(archive.rows.len(), 2);
        for (stop, error) in [(0, "manifest"), (2, "open"), (6, "open")] {
            let mut archive = staging(Some(stop));
            assert_eq!(
                verify_unpack(
                    seek_probe(vec![]),
                    4,
                    &"a".repeat(64),
                    &mut archive,
                    "A",
                    &names,
                    &unpacked
                ),
                Err(error)
            );
            assert_eq!(archive.checked.len(), stop);
        }
    }

    #[test]
    fn staged_archive_only_falls_back_after_opening_every_manifest_path() {
        let names = ["Z".to_owned(), "A".to_owned()];
        for available in [false, true] {
            let mut archive = staging(None);
            let info = Unpacked {
                members: 7,
                inspector_available: available,
            };
            let actual = verify_unpack(
                seek_probe(vec![]),
                4,
                &"a".repeat(64),
                &mut archive,
                "A",
                &names,
                &info,
            );
            let [zip, hash, trace] = paths("A");
            assert_eq!(
                actual,
                if available {
                    Ok([trace, zip, hash])
                } else {
                    Err("fallback")
                }
            );
            assert_eq!(archive.checked.len(), 6);
        }
    }

    #[test]
    fn source_read_follows_document_decode_and_precedes_any_identity_mismatch() {
        let root = std::env::temp_dir().join(format!("report-identity-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let doc = Path::new("result");
        let source = Path::new("A.lean");
        let check = || {
            check_document(
                location(&root, doc),
                location(&root, source),
                "A",
                "A.lean",
                "inspected",
            )
            .unwrap_err()
        };
        fs::write(root.join(doc), b"null").unwrap();
        assert!(check().is::<serde_json::Error>());
        let invalid = json!({"schema":"incorrect","modules":[{"module":"B","source_path":"x","source_sha256":"unknown"}]});
        fs::write(root.join(doc), invalid.to_string()).unwrap();
        assert_eq!(
            check().downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        fs::write(root.join(source), b"").unwrap();
        assert_eq!(
            check().to_string(),
            "report does not identify the inspected document, current module and source"
        );
        fs::remove_file(root.join(source)).unwrap();
        fs::remove_file(root.join(doc)).unwrap();
        fs::remove_dir(root).unwrap();
    }

    #[test]
    fn trace_decode_and_sidecar_read_precede_even_an_invalid_lake_hash() {
        let base = std::env::temp_dir().join(format!("report-sidecar-{}", std::process::id()));
        fs::create_dir(&base).unwrap();
        let metadata = Path::new("meta");
        let hash = Path::new("hash");
        let check = || {
            check_lake::<_, Value>(
                location(&base, metadata),
                location(&base, hash),
                location(&base, Path::new("miss")),
                location(&base, metadata),
                "invalid",
                "z",
                "t",
            )
            .unwrap_err()
        };
        fs::write(base.join(metadata), b"{").unwrap();
        assert!(check().is::<serde_json::Error>());
        fs::write(base.join(metadata), b"{}").unwrap();
        assert_eq!(
            check().downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        fs::write(base.join(hash), [0xff]).unwrap();
        assert_eq!(
            check().downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::InvalidData
        );
        fs::write(base.join(hash), b"").unwrap();
        assert_eq!(
            check().to_string(),
            "report differs from its Lake output or sidecar"
        );
        fs::remove_file(base.join(hash)).unwrap();
        fs::remove_file(base.join(metadata)).unwrap();
        fs::remove_dir(base).unwrap();
    }

    fn inspection_files<T>(case: impl FnOnce(&PathBuf, &PathBuf, &PathBuf, &PathBuf) -> T) -> T {
        let dir = std::env::temp_dir().join(format!(
            "inspect-protocol-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        fs::create_dir(&dir).unwrap();
        let [zip, hash, trace] = paths("M").map(|p| Path::new("report").join(p));
        fs::create_dir_all(dir.join(&zip).parent().unwrap()).unwrap();
        fs::write(dir.join(&zip), b"inspected").unwrap();
        fs::write(dir.join(&hash), b"0123456789abcdef").unwrap();
        fs::write(dir.join(&trace), br#"{"outputs":"0123456789abcdef.zip"}"#).unwrap();
        let out = case(&dir, &zip, &hash, &trace);
        for p in [&zip, &hash, &trace] {
            fs::remove_file(dir.join(p)).unwrap();
        }
        for p in [
            "report/lean-inspector/modules",
            "report/lean-inspector",
            "report",
            "",
        ] {
            fs::remove_dir(dir.join(p)).unwrap();
        }
        out
    }

    #[test]
    fn inspector_reports_rejection_and_decode_failure_after_exact_request_only() {
        inspection_files(|dir, zip, _, trace| {
            for (body, reason) in [
                (
                    r#"{"inspector":"invalid","error":"bad α"}"#,
                    "Inspector rejected the report: bad α",
                ),
                ("", "EOF while parsing a value at line 1 column 0"),
            ] {
                let mut output = vec![];
                let err = inspect(
                    &mut std::io::Cursor::new(body),
                    &mut output,
                    dir,
                    dir,
                    "M",
                    "M.lean",
                    paths("M"),
                )
                .unwrap_err();
                assert_eq!(err.to_string(), reason);
                assert_eq!(
                    output,
                    format!("{}\n", json!({"artifact":zip,"trace":trace})).as_bytes()
                );
            }
        });
    }

    #[test]
    fn inspector_checks_both_measurements_and_request_write_before_receiving() {
        inspection_files(|dir, _, _, trace| {
            let body = r#"{"inspector":"invalid","error":"unread"}"#;
            let mut input = std::io::Cursor::new(body);
            let mut output = vec![];
            fs::remove_file(dir.join(trace)).unwrap();
            assert!(
                inspect(&mut input, &mut output, dir, dir, "M", "M.lean", paths("M"))
                    .unwrap_err()
                    .is::<io::Error>()
            );
            assert!(output.is_empty());
            assert_eq!(input.position(), 0);
            fs::write(dir.join(trace), b"trace").unwrap();
            let mut short = &mut [0u8; 3][..];
            let err =
                inspect(&mut input, &mut short, dir, dir, "M", "M.lean", paths("M")).unwrap_err();
            assert_eq!(
                err.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::WriteZero
            );
            assert_eq!(input.position(), 0);
        });
    }

    #[test]
    fn inspector_returns_the_original_three_paths_only_after_document_and_lake_checks() {
        inspection_files(|dir, zip, hash, trace| {
            let digest = |data: &[u8]| format!("{:x}", Sha256::digest(data));
            let source = b"def m := 1";
            fs::write(dir.join("M.lean"), source).unwrap();
            let document=json!({"schema":FORMAT,"modules":[{"module":"M","source_path":"M.lean","source_sha256":format!("sha256:{}",digest(source))}]}).to_string();
            fs::create_dir(dir.join("inspection")).unwrap();
            fs::write(dir.join("inspection/raw-lean-report.json"), &document).unwrap();
            let request = json!({"artifact":zip,"trace":trace});
            let owned = ["trace".to_owned(), "zip".into(), "hash".into()];
            for (sha, sidecar, expected) in [
                (digest(document.as_bytes()), "0123456789abcdef", None),
                (
                    "wrong".into(),
                    "bad",
                    Some(
                        "report does not identify the inspected document, current module and source",
                    ),
                ),
                (
                    digest(document.as_bytes()),
                    "bad",
                    Some("report differs from its Lake output or sidecar"),
                ),
            ] {
                fs::write(dir.join(hash), sidecar).unwrap();
                let body=json!({"inspector":"valid","document_sha256":sha,"lake_hashes":["0123456789abcdef"]}).to_string();
                let mut output = vec![];
                let r = inspect(
                    &mut std::io::Cursor::new(body),
                    &mut output,
                    dir,
                    dir,
                    "M",
                    "M.lean",
                    owned.clone(),
                );
                assert_eq!(r.err().map(|e| e.to_string()).as_deref(), expected);
                let final_line = if expected.is_none() {
                    format!("{}\n", json!({"paths":owned}))
                } else {
                    String::new()
                };
                assert_eq!(output, format!("{request}\n{final_line}").as_bytes());
            }
            fs::remove_file(dir.join("inspection/raw-lean-report.json")).unwrap();
            fs::remove_dir(dir.join("inspection")).unwrap();
            fs::remove_file(dir.join("M.lean")).unwrap();
        });
    }

    #[test]
    fn unpack_response_is_consumed_before_open_and_before_reading_the_selection() {
        let dir = std::env::temp_dir().join(format!("unpacked-absent-{}", std::process::id()));
        let mut output = Vec::new();
        let check = |input: &mut std::io::Cursor<String>, out: &mut Vec<u8>| {
            accept_staged(
                input,
                out,
                &dir,
                &dir,
                "M",
                "M.lean",
                &["M".to_owned()],
                4,
                "sha",
            )
            .unwrap_err()
        };
        let mut broken = std::io::Cursor::new("null\nnext".to_owned());
        assert!(check(&mut broken, &mut output).is::<serde_json::Error>());
        assert_eq!(broken.position(), 5);
        let first = format!("{}\n", json!({"members":4,"inspector_available":false}));
        let mut valid = std::io::Cursor::new(format!("{first}next"));
        assert_eq!(
            check(&mut valid, &mut output)
                .downcast_ref::<io::Error>()
                .unwrap()
                .kind(),
            io::ErrorKind::NotFound
        );
        assert_eq!(valid.position(), first.len() as u64);
        assert!(output.is_empty());
    }

    #[test]
    fn staged_response_uses_checkout_selection_only_after_verifying_work_files() {
        inspection_files(|dir, _, _, _| {
            let root = dir.join("checkout");
            fs::create_dir(&root).unwrap();
            let manifest = dir.join("report/shard-members.json");
            fs::write(
                &manifest,
                json!({"M":{"report":true,"paths":paths("M")}}).to_string(),
            )
            .unwrap();
            let tar = dir.join("report.tar.gz");
            fs::write(&tar, b"data").unwrap();
            let sha = format!("{:x}", Sha256::digest(b"data"));
            let selection = root.join("lean-report-inputs.json");
            let run = |available: bool, expected: &str, fallback: bool| {
                let first = format!("{}\n", json!({"members":4,"inspector_available":available}));
                let mut input = std::io::Cursor::new(format!("{first}next"));
                let mut output = vec![];
                let e = accept_staged(
                    &mut input,
                    &mut output,
                    dir,
                    &root,
                    "M",
                    "M.lean",
                    &["M".to_owned()],
                    4,
                    &sha,
                )
                .unwrap_err();
                assert_eq!(e.is::<Unsupported>(), fallback);
                assert!(e.to_string().contains(expected), "{e}");
                assert_eq!(input.position(), first.len() as u64);
                assert!(output.is_empty());
            };
            fs::write(&selection, b"null").unwrap();
            run(false, "the independent Inspector is required", true);
            run(true, "null", false);
            fs::write(&selection,json!({"report_modules":{"include":[{"pattern":"M","optional":false}],"exclude":[]}}).to_string()).unwrap();
            run(true, "outside the checkout report selection", true);
            fs::write(&tar, b"bad!").unwrap();
            run(false, "length or digest differs", false);
            fs::remove_file(tar).unwrap();
            fs::remove_file(selection).unwrap();
            fs::remove_file(manifest).unwrap();
            fs::remove_dir(root).unwrap();
        });
    }

    #[test]
    fn archive_exchange_checks_owner_before_metadata_and_sends_no_partial_request() {
        let (req, mut report) = paired_indices();
        let raw: Asset<UploadMap> =
            serde_json::from_value(json!({"name":"tool-report","id":false})).unwrap();
        let table: Assets<'_> = BTreeMap::from([(raw.name.as_str(), &raw)]);
        let failure = |r: &JsonIndex| {
            let mut input = std::io::Cursor::new(b"unread\n");
            let mut output = vec![];
            let error =
                request_archive(&mut input, &mut output, &req, &table, "v-report", r).unwrap_err();
            assert!(output.is_empty());
            assert_eq!(input.position(), 0);
            (error.is::<Unsupported>(), error.to_string())
        };
        assert_eq!(
            failure(&report),
            (
                true,
                "report shard uses a separate publication owner".into()
            )
        );
        let row = report.shards.get_mut("p").unwrap();
        row["version"] = json!("v-report");
        assert_eq!(
            failure(&report),
            (false, "invalid report shard digest".into())
        );
        report.shards.get_mut("p").unwrap()["sha256"] = json!("a".repeat(64));
        assert_eq!(
            failure(&report),
            (
                false,
                raw.upload.deserialize_upload().err().unwrap().to_string()
            )
        );
    }

    #[test]
    fn archive_exchange_writes_the_full_descriptor_before_reading_unpack() {
        let (req, mut report) = paired_indices();
        let row = report.shards.get_mut("p").unwrap();
        row["version"] = json!("v-report");
        let sha = "a".repeat(64);
        row["sha256"] = json!(sha);
        let asset:Asset<UploadMap>=serde_json::from_value(json!({"name":"tool-report","id":12,"size":17,"state":"uploaded","digest":format!("sha256:{sha}")})).unwrap();
        let table: Assets<'_> = BTreeMap::from([(asset.name.as_str(), &asset)]);
        let mut input = std::io::Cursor::new(b"null\nnext");
        let mut output = &mut [0u8; 2][..];
        let e = request_archive(&mut input, &mut output, &req, &table, "v-report", &report)
            .unwrap_err();
        assert_eq!(
            e.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::WriteZero
        );
        assert_eq!(input.position(), 0);
        let mut output = vec![];
        let e = request_archive(&mut input, &mut output, &req, &table, "v-report", &report)
            .unwrap_err();
        assert!(e.is::<serde_json::Error>());
        assert_eq!(input.position(), 5);
        let expected = json!({"archive_asset":12,"unpack":{"sha256":sha,"bytes":17,"manifest_path":"shard-members.json","manifest_max_bytes":134217728}});
        assert_eq!(output, format!("{expected}\n").as_bytes());
    }

    #[test]
    fn index_request_requires_the_verified_asset_before_output_or_acknowledgement() {
        let (req, _) = paired_indices();
        let mut input = std::io::Cursor::new(b"null\n");
        let mut output = vec![];
        for (name, size, fallback) in [("other", 17, true), ("index.json", 134217729, false)] {
            let raw:Asset<UploadMap>=serde_json::from_value(json!({"name":name,"label":"verified-report-index",
                "size":size,"id":13,"state":"uploaded","digest":format!("sha256:{}","1".repeat(64))})).unwrap();
            let table: Assets<'_> = BTreeMap::from([(raw.name.as_str(), &raw)]);
            let e = request_index(&mut input, &mut output, &req, &table, "v-report").unwrap_err();
            assert_eq!(e.is::<Unsupported>(), fallback);
            if !fallback {
                assert_eq!(e.to_string(), "invalid report release asset metadata");
            }
            assert!(output.is_empty());
            assert_eq!(input.position(), 0);
        }
    }

    #[test]
    fn index_request_flush_precedes_null_acknowledgement_and_work_file_authentication() {
        let (mut req, _) = paired_indices();
        let base = std::env::temp_dir().join(format!("admission-index-{}", std::process::id()));
        fs::create_dir(&base).unwrap();
        req.work = base.clone();
        let data = b"null";
        let raw:Asset<UploadMap>=serde_json::from_value(json!({"name":"index.json","label":"verified-report-index",
            "size":4,"id":13,"state":"uploaded","digest":format!("sha256:{:x}",Sha256::digest(data))})).unwrap();
        let table: Assets<'_> = BTreeMap::from([(raw.name.as_str(), &raw)]);
        let mut input = std::io::Cursor::new(b"null\nnext");
        let mut short = &mut [0u8; 2][..];
        let e = request_index(&mut input, &mut short, &req, &table, "v-report").unwrap_err();
        assert_eq!(
            e.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::WriteZero
        );
        assert_eq!(input.position(), 0);
        let run = |body: &str| {
            let mut input = std::io::Cursor::new(format!("{body}\nnext"));
            let mut out = vec![];
            let err = request_index(&mut input, &mut out, &req, &table, "v-report").unwrap_err();
            assert_eq!(out, b"{\"index_asset\":13}\n");
            assert_eq!(input.position(), body.len() as u64 + 1);
            err
        };
        assert!(run("{}").is::<serde_json::Error>());
        assert_eq!(
            run("null").downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        let path = base.join("report-index.json");
        fs::write(&path, b"null\n").unwrap();
        assert_eq!(
            run("null").to_string(),
            "report asset length differs from the publication"
        );
        fs::write(&path, data).unwrap();
        assert!(run("null").to_string().contains("struct Index"));
        fs::remove_file(&path).unwrap();
        fs::remove_dir(base).unwrap();
    }

    fn initial_records(assets: Value) -> (Value, Value, String) {
        let source = "a".repeat(40);
        let compiler = format!("lean-modules-{source}");
        let version = format!("{compiler}-report");
        let release = json!({"tag_name":version,"draft":false,"prerelease":false,"assets":assets});
        let request = json!({
            "root":"root","work":"work","module":"A","source":"A.lean","current":"c".repeat(64),
            "compiler":{"kind":"compiler","schema":SCHEMA,"targets":{},"mathlib":"b".repeat(40),
                "source":source,"version":compiler},
            "release_lookup":{"body":release.to_string(),"exit_code":0,"http_status":200,"diagnostic":""}
        });
        let reference =
            json!({"ref":format!("refs/tags/{version}"),"object":{"type":"commit","sha":source}});
        (request, reference, version)
    }

    #[test]
    fn protocol_checks_request_and_lookup_before_announcing_any_tag() {
        let (mut req, _, _) = initial_records(json!([]));
        req["release_lookup"]["body"] = json!("invalid");
        for (path, invalid) in [("X.lean", true), ("A.lean", false)] {
            req["source"] = json!(path);
            let line = format!("{req}\n");
            let mut input = std::io::Cursor::new(format!("{line}unread\n"));
            let mut output = vec![];
            let e = run(&mut input, &mut output).unwrap_err();
            if invalid {
                assert_eq!(
                    e.to_string(),
                    "invalid prerequisite compiler identity or source path"
                );
            } else {
                assert!(e.is::<serde_json::Error>());
            }
            assert!(output.is_empty());
            assert_eq!(input.position(), line.len() as u64);
        }
    }

    #[test]
    fn protocol_writes_the_exact_report_tag_before_reference_validation_and_duplicates() {
        let (request, mut reference, version) = initial_records(json!([{"name":"x"},{"name":"x"}]));
        let line = format!("{request}\n");
        let mut input = std::io::Cursor::new(format!("{line}{reference}\n"));
        let mut short = &mut [0u8; 5][..];
        assert_eq!(
            run(&mut input, &mut short)
                .unwrap_err()
                .downcast_ref::<io::Error>()
                .unwrap()
                .kind(),
            io::ErrorKind::WriteZero
        );
        assert_eq!(input.position(), line.len() as u64);
        for (kind, expected) in [
            ("tag", "release does not identify the published source"),
            ("commit", "duplicate release asset"),
        ] {
            reference["object"]["type"] = json!(kind);
            let both = format!("{line}{reference}\n");
            let mut input = std::io::Cursor::new(format!("{both}unread\n"));
            let mut output = vec![];
            let e = run(&mut input, &mut output).unwrap_err();
            assert!(!e.is::<Unsupported>());
            assert_eq!(e.to_string(), expected);
            assert_eq!(input.position(), both.len() as u64);
            assert_eq!(output, format!("{}\n", json!({"tag":version})).as_bytes());
        }
    }

    #[test]
    fn protocol_only_announces_a_verified_index_after_receiving_the_matching_reference() {
        let (req, reference, version) =
            initial_records(json!([{"name":"index.json","label":"verified-report-index",
            "id":8,"size":7,"state":"uploaded","digest":format!("sha256:{}","d".repeat(64))}]));
        let records = format!("{req}\n{reference}\nfalse\n");
        let mut input = std::io::Cursor::new(format!("{records}unread\n"));
        let mut output = vec![];
        let e = run(&mut input, &mut output).unwrap_err();
        assert!(e.is::<serde_json::Error>());
        assert_eq!(input.position(), records.len() as u64);
        assert_eq!(
            output,
            format!("{}\n{}\n", json!({"tag":version}), json!({"index_asset":8})).as_bytes()
        );
    }

    #[test]
    fn successful_exit_never_appends_an_extra_record() {
        let mut bytes = b"prior\n".to_vec();
        let status = finish::<Box<dyn Error>, _>(&mut bytes, Ok(()));
        assert_eq!(status, 0);
        assert_eq!(bytes, b"prior\n");
    }

    #[test]
    fn error_exit_depends_on_type_even_if_error_text_is_identical() {
        let message = "missing α\n\"component\"";
        for (e, unsupported, status) in [
            (Box::new(Unsupported(message)) as Box<dyn Error>, true, 2u8),
            (message.into(), false, 1u8),
        ] {
            let mut output = vec![];
            assert_eq!(finish(&mut output, Err(e)), status);
            assert_eq!(
                output,
                format!("{}\n", json!({"error":message,"unsupported":unsupported})).as_bytes()
            );
            let mut short = &mut [0u8; 4][..];
            let e: Box<dyn Error> = if unsupported {
                Unsupported(message).into()
            } else {
                message.into()
            };
            assert_eq!(finish(&mut short, Err(e)), status);
            assert!(short.is_empty());
        }
    }

    #[test]
    fn command_keeps_tag_and_appends_one_error_line_for_fallback_or_bad_reference() {
        let (req, reference, version) = initial_records(json!([]));
        for (target, code, message) in [
            (
                "commit",
                2,
                "promotion requires the rolling publication reader",
            ),
            ("tag", 1, "release does not identify the published source"),
        ] {
            let mut r = reference.clone();
            r["object"]["type"] = json!(target);
            let lines = format!("{req}\n{r}\n");
            let mut input = std::io::Cursor::new(format!("{lines}next\n"));
            let mut output = vec![];
            assert_eq!(command(&mut input, &mut output), code);
            assert_eq!(input.position(), lines.len() as u64);
            assert_eq!(
                output,
                format!(
                    "{}\n{}\n",
                    json!({"tag":version}),
                    json!({"error":message,"unsupported":code==2})
                )
                .as_bytes()
            );
        }
    }
}
