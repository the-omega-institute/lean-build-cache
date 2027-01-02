#![cfg_attr(verus_keep_ghost, allow(dead_code))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const REPORT_PROGRAM: &str = concat!(
    "import sys\nif sys.path[:1] == ['']:\n    del sys.path[0]\n",
    include_str!("python_json_wire.py"),
    "\nwrite_report_wire(sys.argv[1])\n"
);

#[cfg_attr(verus_keep_ghost,verus_spec(program=>ensures program==REPORT_PROGRAM))]
fn report_wire_reader() -> &'static str {
    REPORT_PROGRAM
}

#[cfg_attr(verus_keep_ghost, verus_spec(canonical => ensures
    canonical.is_some() == (success && stdout@.len() > 0),
    canonical.is_some() ==> canonical.unwrap()@ == stdout@,
))]
fn report_wire_bytes(success: bool, stdout: &[u8]) -> Option<&[u8]> {
    if success && !stdout.is_empty() {
        Some(stdout)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (0 < selected_id && selected_id == current_id
        && 0 < selected_size && selected_size <= 134217728 && selected_size == current_size
        && same_digest && both_uploaded)))]
fn same_index_asset(
    selected_id: u64, current_id: u64, selected_size: u64, current_size: u64,
    same_digest: bool, both_uploaded: bool,
) -> bool {
    selected_id > 0 && selected_id == current_id
        && selected_size > 0 && selected_size <= 134217728 && selected_size == current_size
        && same_digest && both_uploaded
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (0 < expected && expected <= 134217728 && actual == expected && digest_matches)))]
fn index_matches(actual: u64, expected: u64, digest_matches: bool) -> bool {
    expected > 0 && expected <= 134217728 && actual == expected && digest_matches
}

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures escape == (codepoint >= 0x7f)))]
fn needs_ascii_escape(codepoint: u32) -> bool {
    codepoint >= 0x7f
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
        ((selected == 1) == candidate_uploaded)
            && ((selected == 2) == (!candidate_uploaded && index_uploaded))
            && ((selected == 0) == (!candidate_uploaded && !index_uploaded))))]
fn candidate(candidate_uploaded: bool, index_uploaded: bool) -> u8 {
    if candidate_uploaded { 1 } else if index_uploaded { 2 } else { 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(failure => ensures
        ((failure == 1) == !kind)
            && ((failure == 2) == (kind && !versions))
            && ((failure == 3) == (kind && versions && !headers))
            && ((failure == 0) == (kind && versions && headers))))]
fn plan_gate(kind: bool, versions: bool, headers: bool) -> u8 {
    if !kind { 1 } else if !versions { 2 } else if !headers { 3 } else { 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (!coherent || verified)))]
fn imports_admitted(coherent: bool, verified: bool) -> bool {
    !coherent || verified
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (members_match && fingerprint_matches)))]
fn group_matches(members_match: bool, fingerprint_matches: bool) -> bool {
    members_match && fingerprint_matches
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (group && assembly && (!report || key))))]
fn receipt_matches(group: bool, assembly: bool, report: bool, key: bool) -> bool {
    group && assembly && (!report || key)
}

// JSON indexing treats an absent field as null. Only the planned assembly
// uses presence as a separate condition, so keep both observations.
#[cfg(verus_keep_ghost)]
verus! {
pub(crate) trait ShardFields: Sized {
    spec fn at(&self, name: Seq<char>) -> &Self;
    spec fn equal_json(&self, other: &Self) -> bool;
    spec fn item(&self, name: Seq<char>) -> Option<&Self>;
    spec fn as_name(&self) -> Option<&str>;

    fn same_field(&self, other: &Self, name: &str) -> (same: bool)
        ensures same == self.at(name@).equal_json(other.at(name@));
    fn has_field(&self, name: &str) -> (present: bool)
        ensures present == self.item(name@).is_some();
    fn string_field(&self, name: &str) -> (text: bool)
        ensures text == self.at(name@).as_name().is_some();
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait ShardFields: Sized {
    fn same_field(&self, other: &Self, name: &str) -> bool;
    fn has_field(&self, name: &str) -> bool;
    fn string_field(&self, name: &str) -> bool;
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (row.at("members"@).equal_json(shard.at("members"@))
        && row.at("fingerprint"@).equal_json(shard.at("fingerprint"@))
        && (shard.item("assembly"@).is_none() || row.at("assembly"@).equal_json(shard.at("assembly"@)))
        && (!report || (shard.at("key"@).as_name().is_some() && row.at("key"@).equal_json(shard.at("key"@))))),
))]
pub(crate) fn matches_plan<V: ShardFields>(row: &V, shard: &V, report: bool) -> bool {
    receipt_matches(
        group_matches(
            row.same_field(shard, "members"),
            row.same_field(shard, "fingerprint"),
        ),
        !shard.has_field("assembly") || row.same_field(shard, "assembly"),
        report,
        shard.string_field("key") && row.same_field(shard, "key"),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (schema && addressed && (compiler || (report && !historical)))))]
fn reusable_layout(compiler: bool, report: bool, historical: bool, addressed: bool, schema: bool) -> bool {
    schema && addressed && (compiler || (report && !historical))
}

#[cfg_attr(verus_keep_ghost, verus_spec(status => ensures
    (status == 0) == !present,
    (status == 1) == (present && uploaded && same_size && same_digest),
    (status == 2) == (present && !(uploaded && same_size && same_digest))
))]
pub(crate) fn confirmation(
    present: bool,
    uploaded: bool,
    same_size: bool,
    same_digest: bool,
) -> u8 {
    if !present {
        0
    } else if uploaded && same_size && same_digest {
        1
    } else {
        2
    }
}

use crate::publication_policy::{MAX_COMPILER_PLAN_BYTES, release_metadata_size};

const MAX_INDEX: u64 = 128 * 1024 * 1024;

// The #1116 checkout writes the v2 payload followed by one LF to
// module-plan.json. Release bytes, v1 plans and indexes get no LF allowance.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (size is Some && 0 < size->Some_0 && (
        size->Some_0 <= 134217728
        || ((name@ == "compiler-plan-v2.json"@ || name@ == "module-plan.json"@)
            && size->Some_0 <= 1073741824)
        || (name@ == "module-plan.json"@ && size->Some_0 == 1073741825 && lf)
    )),
))]
fn staged_plan_size(name: &str, size: Option<u64>, lf: bool) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    let Some(size) = size else { return false };
    if name == "module-plan.json" {
        size > 0 && (size <= MAX_COMPILER_PLAN_BYTES || (size == MAX_COMPILER_PLAN_BYTES + 1 && lf))
    } else {
        release_metadata_size(name, size)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|n: u64| #[trigger] read.requires((n,)),
        invalid.requires(()),
    ensures
        out matches Ok(bytes) ==> size is Some && bytes@.len() == size->Some_0
            && 0 < bytes@.len() <= 1073741825
            && read.ensures(((size->Some_0 + 1) as u64,), Ok(bytes))
            && (bytes@.len() > 134217728 ==> name@ == "compiler-plan-v2.json"@ || name@ == "module-plan.json"@)
            && (bytes@.len() > 1073741824 ==> name@ == "module-plan.json"@ && bytes@.last() == 10),
        size is None ==> out is Err,
))]
fn read_plan<E, R, F>(name: &str, size: Option<u64>, read: R, invalid: F) -> Result<Vec<u8>, E>
where
    R: FnOnce(u64) -> Result<Vec<u8>, E>,
    F: FnOnce() -> E,
{
    // Allow space for the possible LF, then check the actual last byte.
    if !staged_plan_size(name, size, true) {
        return Err(invalid());
    }
    let length = size.unwrap();
    let bytes = read(length + 1)?;
    let n = bytes.len();
    if n as u64 != length || !staged_plan_size(name, size, n > 0 && bytes[n - 1] == b'\n') {
        return Err(invalid());
    }
    Ok(bytes)
}

#[cfg(test)]
use crate::publication_policy::addressed_tag;
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
spec fn hex_of_length(bytes:Seq<u8>,width:int)->bool{
    bytes.len()==width && forall|j:int| 0<=j<bytes.len() ==>
        ('0' as u8)<=(#[trigger] bytes[j])<=('9' as u8) || ('a' as u8)<=bytes[j]<=('f' as u8)
}

#[cfg(test)]
spec fn generation(tag:Seq<u8>)->bool{
    tag.len()>=53 && tag.take(13)=="lean-modules-".spec_bytes() &&
        hex_of_length(tag.subrange(13,53),40)
}

pub(crate) open spec fn valid_part(suffix:Seq<u8>)->bool{
    suffix.len()==0 || (suffix.len()>6 && suffix.take(6)=="-part-".spec_bytes() &&
        suffix[6]!=('0' as u8) && (suffix.len()>7 || suffix[6]!=('1' as u8)) &&
        forall |j:int| 6<=j<suffix.len()==>('0' as u8)<=(#[trigger] suffix[j])<=('9' as u8))
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Some)==generation(tag@),
    out is Some ==> out.unwrap()@==tag@.subrange(13,53),
))]
#[cfg(test)]
fn source_bytes(tag: &[u8]) -> Option<&[u8]> {
    if tag.len() < 53 {
        return None;
    }
    let commit = &tag[13..53];
    let prefix = &tag[..53];
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("lean-modules-");
        vstd::string::is_ascii_spec_bytes("lean-modules-");
        reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("");
        assert(prefix@.subrange(0,13)==tag@.take(13));
        assert(prefix@.subrange(13,53)==commit@);
        assert(commit@.subrange(0,40)==commit@);
        vstd::assert_seqs_equal!(commit@.subrange(40,40),"".spec_bytes());
    }
    if addressed_tag(prefix, commit, false) {
        Some(commit)
    } else {
        None
    }
}

// Parts use decimal names without a machine-integer limit. The first part
// belongs to the generation tag itself, never "-part-1".
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==valid_part(suffix@)))]
pub(crate) fn canonical_part(suffix: &[u8]) -> bool {
    if suffix.is_empty() {
        return true;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("-part-");
        vstd::string::is_ascii_spec_bytes("-part-");
    }
    if suffix.len() <= 6
        || !equal_bytes(&suffix[..6], "-part-".as_bytes())
        || suffix[6] == b'0'
        || (suffix.len() == 7 && suffix[6] == b'1')
    {
        return false;
    }
    let mut i = 6;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 6<=i<=suffix.len(),
            forall|j:int| 6<=j<i ==> ('0' as u8)<=(#[trigger] suffix@[j])<=('9' as u8),
        decreases suffix.len()-i,
    ))]
    while i < suffix.len() {
        if suffix[i] < b'0' || suffix[i] > b'9' {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn part_boundary(tag: Seq<u8>, end: int) -> bool {
    64 <= end <= tag.len() && (end == tag.len() || tag[end] == b'-')
        && forall|j:int| 64 <= j < end ==> (#[trigger] tag[j]) != b'-'
}

pub(crate) open spec fn compiler_part_root(tag: Seq<u8>, end: int) -> bool {
    if tag.len() < 53 { false }
    else if tag.len() >= 64 && tag.subrange(53,64) == "-workspace-".spec_bytes() {
        part_boundary(tag,end)
            && crate::publication_policy::compiler_root(tag.take(end))
            && valid_part(tag.skip(end))
    } else {
        end == 53 && crate::publication_policy::compiler_root(tag.take(53)) && valid_part(tag.skip(53))
    }
}

pub(crate) open spec fn compiler_physical(tag: Seq<u8>) -> bool {
    exists|end:int| #[trigger] compiler_part_root(tag,end)
}

proof fn unique_boundary(tag: Seq<u8>, left: int, right: int)
    requires part_boundary(tag,left), part_boundary(tag,right)
    ensures left == right
{
    if left < right { assert(tag[left] != b'-'); }
    if right < left { assert(tag[right] != b'-'); }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.is_some()==compiler_physical(tag.spec_bytes()),
    out matches Some(end) ==> compiler_part_root(tag.spec_bytes(), end as int) && end <= tag.spec_bytes().len(),
    out matches Some(end) ==> forall|other:int| #[trigger] compiler_part_root(tag.spec_bytes(),other) ==> other==end,
))]
pub(crate) fn shard_root_length(tag: &str) -> Option<usize> {
    let bytes = tag.as_bytes();
    if bytes.len() < 53 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("-workspace-");
        vstd::string::is_ascii_spec_bytes("-workspace-");
    }
    let mut end = 53;
    let scoped = bytes.len() >= 64 && equal_bytes(&bytes[53..64], "-workspace-".as_bytes());
    if scoped {
        end = 64;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant 64 <= end <= bytes.len(),
                forall|j:int| 64 <= j < end ==> (#[trigger] bytes@[j]) != b'-',
            decreases bytes.len()-end,
        ))]
        while end < bytes.len() && bytes[end] != b'-' {
            end += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(part_boundary(bytes@,end as int));
            assert forall|i:int| #[trigger] part_boundary(bytes@,i) implies i==end as int by {
                unique_boundary(bytes@,i,end as int);
            }
        }
    }
    let root = crate::publication_policy::compiler_release_tag(&bytes[..end]);
    let part = canonical_part(&bytes[end..]);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(compiler_part_root(bytes@,end as int) == (root && part));
        assert forall|other:int| #[trigger] compiler_part_root(bytes@,other)
            implies other==end as int by {
            if scoped { unique_boundary(bytes@,end as int,other); }
        }
        assert(compiler_physical(bytes@) == (root && part)) by {
            if compiler_part_root(bytes@,end as int) {
                assert(exists|i:int| #[trigger] compiler_part_root(bytes@,i));
            }
            if compiler_physical(bytes@) {
                let witness = choose|i:int| compiler_part_root(bytes@,i);
                assert(witness==end as int);
            }
        }
    }
    if root && part {
        Some(end)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==compiler_physical(tag.spec_bytes())))]
pub(crate) fn shard_tag(tag: &str) -> bool {
    shard_root_length(tag).is_some()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==
    (exists|end:int| #[trigger] compiler_part_root(tag.spec_bytes(),end)
        && crate::publication_policy::same_workspace(tag.spec_bytes().take(end), version.spec_bytes())),
))]
pub(crate) fn same_shard_workspace(tag: &str, version: &str) -> bool {
    let Some(end) = shard_root_length(tag) else {
        return false;
    };
    crate::publication_policy::matching_workspace(&tag.as_bytes()[..end], version.as_bytes())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Some)==(raw.len()==64 && hex_of_length(raw@,64) ||
        raw.len()==71 && raw@.take(7)=="sha256:".spec_bytes() && hex_of_length(raw@.skip(7),64)),
    out is Some ==> out.unwrap()@==raw@.skip(raw.len()-64),
))]
fn digest_bytes(raw: &[u8]) -> Option<&[u8]> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("sha256:");
        vstd::string::is_ascii_spec_bytes("sha256:");
        assert(raw@.skip(0)==raw@);
    }
    let bytes = if raw.len() == 71 && equal_bytes(&raw[..7], "sha256:".as_bytes()) {
        &raw[7..]
    } else {
        raw
    };
    if lowercase_hex(bytes, 64) {
        Some(bytes)
    } else {
        None
    }
}

const CANDIDATE: &str = "candidate-index.json";
const INDEX: &str = "index.json";
const SCHEMA: &str = "lean-module-shards-v1";
const CHANGED: &str = "staged index asset changed during lookup";

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) trait IndexFields:ShardFields {
    spec fn number(&self,name:Seq<char>)->u64;
    spec fn address(&self)->Option<&str>;
    fn number_field(&self,name:&str)->(n:u64) ensures n==self.number(name@);
    fn text_field<'a>(&'a self,name:&str)->(s:Option<&'a str>) ensures s==self.at(name@).as_name();
    fn checksum(&self)->(s:Option<&str>) ensures s==self.address();
    fn same_size(&self,row:&Self)->(ok:bool) ensures ok==self.at("size"@).equal_json(row.at("bytes"@));
    fn copy_row(&self)->(v:Self) ensures v==*self;
}

spec fn equals<V:IndexFields>(v:&V,field:Seq<char>,value:Seq<char>)->bool {
    match v.at(field).as_name(){None=>false,Some(text)=>text@==value}
}
spec fn published<V:IndexFields>(v:&V)->bool { equals(v,"state"@,"uploaded"@) }
spec fn same_address<V:IndexFields>(first:&V,second:&V,sha:&str)->bool {
    first.number("id"@)>0 && first.number("id"@)==second.number("id"@) &&
    0<first.number("size"@)<=134217728 && first.number("size"@)==second.number("size"@) &&
    published(first) && published(second) &&
    first.address() is Some && first.address().unwrap()@==sha@
}

spec fn index_identity<V:IndexFields>(v:&V,tag:&str,source:Seq<u8>)->bool {
    equals(v,"schema"@,SCHEMA@) && equals(v,"version"@,tag@) &&
    v.at("source"@).as_name() is Some &&
    v.at("source"@).as_name().unwrap().spec_bytes()==source &&
    (v.item("kind"@) is None || equals(v,"kind"@,"compiler"@))
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait IndexFields: ShardFields {
    fn number_field(&self, name: &str) -> u64;
    fn text_field<'a>(&'a self, name: &str) -> Option<&'a str>;
    fn checksum(&self) -> Option<&str>;
    fn same_size(&self, row:&Self) -> bool;
    fn copy_row(&self) -> Self;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==equals(row,field@,expected@)))]
fn text_matches<V: IndexFields>(row: &V, field: &str, expected: &str) -> bool {
    match row.text_field(field) {
        Some(value) => value == expected,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==match asset {Some(v)=>published(v),None=>false},
))]
fn uploaded<V: IndexFields>(asset: Option<&V>) -> bool {
    match asset {
        Some(v) => text_matches(v, "state", "uploaded"),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==same_address(selected,asset,address),
))]
fn unchanged<V: IndexFields>(selected: &V, asset: &V, address: &str) -> bool {
    let same = match selected.checksum() {
        Some(s) => s == address,
        None => false,
    };
    same_index_asset(
        selected.number_field("id"),
        asset.number_field("id"),
        selected.number_field("size"),
        asset.number_field("size"),
        same,
        uploaded(Some(selected)) && uploaded(Some(asset)),
    )
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==index_identity(index,tag,source@)))]
fn identifies<V: IndexFields>(index: &V, tag: &str, source: &[u8]) -> bool {
    text_matches(index, "schema", SCHEMA)
        && text_matches(index, "version", tag)
        && match index.text_field("source") {
            None => false,
            Some(s) => equal_bytes(s.as_bytes(), source),
        }
        && (!index.has_field("kind") || text_matches(index, "kind", "compiler"))
}

type IndexResult<O, T> = Result<T, <O as IndexRead>::Error>;
#[cfg(verus_keep_ghost)]
verus! {
pub(crate) trait IndexRead:Sized {
    type Row:IndexFields;
    type Files;
    type Error;
    spec fn lookup(&self,tag:Seq<char>)->(Self,IndexResult<Self,Self::Files>);
    spec fn item(files:&Self::Files,name:Seq<char>)->Option<&Self::Row>;
    spec fn download(&self,tag:Seq<char>,row:&Self::Row,sha:Seq<char>)->IndexResult<Self,Self::Row>;
    spec fn output(&self)->bool;
    spec fn publish(&self,key:Seq<char>,sha:Seq<char>)->IndexResult<Self,()>;
    spec fn message(reason:Seq<char>)->Self::Error;
    spec fn conflict_error(name:Seq<char>)->Self::Error;
    fn conflict(name:&str)->(e:Self::Error) ensures e==Self::conflict_error(name@);
    spec fn incomplete_error(name:Seq<char>)->Self::Error;

    fn files<'a>(&'a mut self,tag:&str)->(out:IndexResult<Self,&'a Self::Files>)
        ensures (*final(self),match out {Err(e)=>Err(e),Ok(files)=>Ok(*files)})==old(self).lookup(tag@);
    fn get<'a>(files:&'a Self::Files,name:&str)->(row:Option<&'a Self::Row>) ensures row==Self::item(files,name@);
    fn read(&self,tag:&str,row:&Self::Row,sha:&str)->(out:IndexResult<Self,Self::Row>)
        ensures out==self.download(tag@,row,sha@);
    fn enabled(&self)->(yes:bool) ensures yes==self.output();
    fn write(&self,key:&str,sha:&str)->(out:IndexResult<Self,()>) ensures out==self.publish(key@,sha@);
    fn error(reason:&'static str)->(e:Self::Error) ensures e==Self::message(reason@);
    fn incomplete(name:&str)->(e:Self::Error) ensures e==Self::incomplete_error(name@);
}

spec fn best<O:IndexRead>(files:&O::Files)->Option<(&'static str,O::Row)> {
    let draft=O::item(files,CANDIDATE@);
    let public=O::item(files,INDEX@);
    if draft is Some && published(draft.unwrap()){Some((CANDIDATE,*draft.unwrap()))}
    else if public is Some && published(public.unwrap()){Some((INDEX,*public.unwrap()))}
    else{None}
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait IndexRead: Sized {
    type Row: IndexFields;
    type Files;
    type Error;
    fn files<'a>(&'a mut self, tag: &str) -> IndexResult<Self, &'a Self::Files>;
    fn get<'a>(files: &'a Self::Files, name: &str) -> Option<&'a Self::Row>;
    fn read(&self, tag: &str, row: &Self::Row, sha: &str) -> IndexResult<Self, Self::Row>;
    fn enabled(&self) -> bool;
    fn write(&self, key: &str, sha: &str) -> IndexResult<Self, ()>;
    fn error(reason: &'static str) -> Self::Error;
    fn conflict(name: &str) -> Self::Error;
    fn incomplete(name: &str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==best::<O>(files)))]
fn choose_index<O: IndexRead>(files: &O::Files) -> Option<(&'static str, O::Row)> {
    let draft = O::get(files, CANDIDATE);
    let public = O::get(files, INDEX);
    match candidate(uploaded(draft), uploaded(public)) {
        1 => Some((CANDIDATE, draft.unwrap().copy_row())),
        2 => Some((INDEX, public.unwrap().copy_row())),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn checked_index<O:IndexRead>(io:&O,tag:&str,source:Seq<u8>,name:&str,first:&O::Row,asset:&O::Row)->IndexResult<O,O::Row>{
    match asset.address(){
        None=>Err(O::incomplete_error(name@)),
        Some(sha)=>if !same_address(first,asset,sha){Err(O::message(CHANGED@))}
        else {match io.download(tag@,asset,sha@){
            Err(e)=>Err(e),
            Ok(index)=>if !index_identity(&index,tag,source){Err(O::message("module index identity differs from its version"@))}
                else if io.output(){match io.publish("candidate_sha256"@,sha@){
                    Err(e)=>Err(e),Ok(())=>Ok(index)
                }}else{Ok(index)}
        }}
    }
}

spec fn rechecked<O:IndexRead>(io:&O,tag:&str,source:Seq<u8>,name:&str,first:&O::Row)->(O,IndexResult<O,Option<O::Row>>){
    let (after,result)=io.lookup(tag@);
    let out=match result {
        Err(e)=>Err(e),
        Ok(files)=>match O::item(&files,name@){
            None=>Err(O::message(CHANGED@)),
            Some(asset)=>match checked_index(&after,tag,source,name,first,asset){
                Err(e)=>Err(e),Ok(index)=>Ok(Some(index))
            }
        }
    };
    (after,out)
}
pub(crate) closed spec fn lookup_index<O:IndexRead>(io:&O,tag:&str)->(O,IndexResult<O,Option<O::Row>>){
    if !crate::publication_policy::compiler_root(tag.spec_bytes()) {
        (*io,Err(O::message("invalid staged module version"@)))
    } else {
        let (after,result)=io.lookup(tag@);
        match result {
            Err(e)=>(after,Err(e)),
            Ok(files)=>match best::<O>(&files){
                None=>(after,Ok(None)),
                Some((name,first))=>rechecked(&after,tag,tag.spec_bytes().subrange(13,53),name,&first)
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==checked_index(io,tag,source@,name,selected,asset),
))]
fn read_index<O: IndexRead>(
    io: &O,
    tag: &str,
    source: &[u8],
    name: &str,
    selected: &O::Row,
    asset: &O::Row,
) -> IndexResult<O, O::Row> {
    let Some(address) = asset.checksum() else {
        return Err(O::incomplete(name));
    };
    if !unchanged(selected, asset, address) {
        return Err(O::error(CHANGED));
    }
    let index = io.read(tag, asset, address)?;
    if !identifies(&index, tag, source) {
        return Err(O::error("module index identity differs from its version"));
    }
    if io.enabled() {
        io.write("candidate_sha256", address)?;
    }
    Ok(index)
}

// A traced, exact read of a promoted index returns its own authenticated
// address. Only a staged read can supply the candidate used for promotion.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if code == 0 && traced && address is Some && io.output() {
        match io.publish("published_sha256"@, address.unwrap()@) {
            Ok(()) => Ok(0u8),
            Err(e) => Err(e),
        }
    } else { Ok(code) },
))]
pub(crate) fn finish_published<O: IndexRead>(
    io: &O,
    code: u8,
    traced: bool,
    address: Option<&str>,
) -> IndexResult<O, u8> {
    if code == 0 && traced {
        if let Some(sha) = address {
            if io.enabled() {
                io.write("published_sha256", sha)?;
            }
        }
    }
    Ok(code)
}

// A prerelease may change between the two observations. Re-read only
// the selected name. Never downgrade a changed candidate to index.json.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==rechecked(old(io),tag,source@,name,selected),
))]
fn recheck_index<O: IndexRead>(
    io: &mut O,
    tag: &str,
    source: &[u8],
    name: &str,
    selected: &O::Row,
) -> IndexResult<O, Option<O::Row>> {
    let files = io.files(tag)?;
    let Some(row) = O::get(files, name) else {
        return Err(O::error(CHANGED));
    };
    let asset = row.copy_row();
    Ok(Some(read_index(io, tag, source, name, selected, &asset)?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(observer),out)==lookup_index(old(observer),tag),
))]
pub(crate) fn staged_index<O: IndexRead>(
    observer: &mut O,
    tag: &str,
) -> IndexResult<O, Option<O::Row>> {
    let bytes = tag.as_bytes();
    if !crate::publication_policy::compiler_release_tag(bytes) {
        return Err(O::error("invalid staged module version"));
    }
    let source = &bytes[13..53];
    let Some((name, selected)) = choose_index::<O>(observer.files(tag)?) else {
        return Ok(None);
    };
    recheck_index(observer, tag, source, name, &selected)
}

#[cfg(verus_keep_ghost)]
verus! {
trait ShardRows<'a>:IndexFields+'a {
    type Iter;
    spec fn remaining(it:&Self::Iter)->Seq<&'a Self>;
    fn next(it:&mut Self::Iter)->(out:Option<&'a Self>)
        ensures match out {
            None=>Self::remaining(old(it)).len()==0,
            Some(row)=>Self::remaining(old(it)).len()>0 && row==Self::remaining(old(it))[0] &&
                Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
        };
}

spec fn same_digest<V:IndexFields>(file:&V,row:&V)->bool {
    match (file.at("digest"@).as_name(),row.at("sha256"@).as_name()){
        (Some(d),Some(s))=>d.spec_bytes().len()>=7 &&
            d.spec_bytes().take(7)=="sha256:".spec_bytes() && d.spec_bytes().skip(7)==s.spec_bytes(),
        _=>false,
    }
}

spec fn confirmed<V:IndexFields>(file:Option<&V>,row:&V)->bool {
    match file {
        None=>false,
        Some(v)=>published(v) && v.at("size"@).equal_json(row.at("bytes"@)) && same_digest(v,row),
    }
}
type Address<'a>=(&'a str,&'a str);

spec fn location<O:IndexRead>(row:&O::Row)->IndexResult<O,Address> {
    match row.at("version"@).as_name(){
        None=>Err(O::message("missing or invalid version"@)),
        Some(owner)=>if !compiler_physical(owner.spec_bytes()) {
            Err(O::message("invalid module cache release tag"@))
        } else {match row.at("asset"@).as_name(){
            None=>Err(O::message("missing or invalid asset"@)),
            Some(name)=>Ok((owner,name)),
        }}
    }
}

spec fn scanned<'a,O:IndexRead>(io:&O,rows:Seq<&'a O::Row>,missing:Seq<Address<'a>>)
    ->(O,IndexResult<O,Seq<Address<'a>>>)
    decreases rows.len()
{
    if rows.len()==0 {(*io,Ok(missing))}
    else {match location::<O>(rows[0]){
        Err(e)=>(*io,Err(e)),
        Ok((owner,name))=>{
            let (after,result)=io.lookup(owner@);
            match result {
                Err(e)=>(after,Err(e)),
                Ok(files)=>scanned(&after,rows.drop_first(),
                    if confirmed(O::item(&files,name@),rows[0]) {missing} else {missing.push((owner,name))}),
            }
        }
    }}
}

spec fn absent<O:IndexRead>(io:&O,items:Seq<Address>)->(O,IndexResult<O,()>)
    decreases items.len()
{
    if items.len()==0 {(*io,Ok(()))}
    else {
        let (tag,name)=items[0];
        let (after,result)=io.lookup(tag@);
        match result {
            Err(e)=>(after,Err(e)),
            Ok(files)=>if O::item(&files,name@) is Some {(after,Err(O::conflict_error(name@)))}
                else {absent(&after,items.drop_first())},
        }
    }
}

spec fn shard_result<O:IndexRead>(io:&O,rows:Seq<&O::Row>)->(O,IndexResult<O,bool>){
    let (after,first)=scanned(io,rows,Seq::empty());
    match first {
        Err(e)=>(after,Err(e)),
        Ok(items)=>{
            let (last,result)=absent(&after,items);
            (last,match result {Err(e)=>Err(e),Ok(())=>Ok(items.len()==0)})
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ShardRows<'a>: IndexFields + 'a {
    type Iter;
    fn next(it: &mut Self::Iter) -> Option<&'a Self>;
}

// The shard protocol requires the prefix even though index assets allow a bare digest.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==same_digest(file,row)))]
fn shard_digest<V: IndexFields>(file: &V, row: &V) -> bool {
    let Some(d) = file.text_field("digest") else {
        return false;
    };
    let Some(sha) = row.text_field("sha256") else {
        return false;
    };
    let bytes = d.as_bytes();
    bytes.len() >= 7
        && equal_bytes(&bytes[..7], "sha256:".as_bytes())
        && equal_bytes(&bytes[7..], sha.as_bytes())
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==confirmed(file,row)))]
fn shard_confirmed<V: IndexFields>(file: Option<&V>, row: &V) -> bool {
    let Some(v) = file else {
        return false;
    };
    confirmation(true, uploaded(file), v.same_size(row), shard_digest(v, row)) == 1
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==location::<O>(row)))]
fn shard_location<O: IndexRead>(row: &O::Row) -> IndexResult<O, (&str, &str)> {
    let Some(owner) = row.text_field("version") else {
        return Err(O::error("missing or invalid version"));
    };
    if !shard_tag(owner) {
        return Err(O::error("invalid module cache release tag"));
    }
    let Some(name) = row.text_field("asset") else {
        return Err(O::error("missing or invalid asset"));
    };
    Ok((owner, name))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    scanned(old(io),O::Row::remaining(&rows),Seq::empty())==
    (*final(io),match out {Err(e)=>Err(e),Ok(items)=>Ok(items@)}),
))]
fn scan_shards<'a, O: IndexRead>(
    io: &mut O,
    rows: <O::Row as ShardRows<'a>>::Iter,
) -> IndexResult<O, Vec<(&'a str, &'a str)>>
where
    O::Row: ShardRows<'a>,
{
    let mut iter = rows;
    let mut missing = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant scanned(io,O::Row::remaining(&iter),missing@)==scanned(old(io),O::Row::remaining(&rows),Seq::empty()),
        decreases O::Row::remaining(&iter).len(),
    ))]
    loop {
        let Some(row) = O::Row::next(&mut iter) else {
            return Ok(missing);
        };
        let (owner, name) = shard_location::<O>(row)?;
        let files = io.files(owner)?;
        if !shard_confirmed(O::get(files, name), row) {
            missing.push((owner, name));
        }
    }
}

// A name seen again after a miss or mismatch is a conflict. Even a now
// matching entry must not turn a mixed snapshot into a completed publication.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==absent(old(io),items@),
))]
fn check_absence<O: IndexRead>(io: &mut O, items: &[(&str, &str)]) -> IndexResult<O, ()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(items@.skip(0)==items@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),absent(io,items@.skip(i as int))==absent(old(io),items@),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(items@.skip(i as int)[0]==items@[i as int]);
            assert(items@.skip(i as int).drop_first()==items@.skip(i+1));
        }
        let (owner, name) = items[i];
        if O::get(io.files(owner)?, name).is_some() {
            return Err(O::conflict(name));
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==shard_result(old(io),O::Row::remaining(&rows)),
))]
fn confirm_shards<'a, O: IndexRead>(
    io: &mut O,
    rows: <O::Row as ShardRows<'a>>::Iter,
) -> IndexResult<O, bool>
where
    O::Row: ShardRows<'a>,
{
    let missing = scan_shards(io, rows)?;
    check_absence(io, &missing)?;
    Ok(missing.is_empty())
}

const STAGED_USAGE: &str = "usage: check-staged-compiler --repository ROOT --plan PLAN";

#[cfg(verus_keep_ghost)]
verus! {
trait PlanRows<'a>: ShardRows<'a>{
    type Fault;
    spec fn plan_rows(&'a self,plan:&Self)->Result<Seq<&'a Self>,Self::Fault>;
    fn checked_rows(&'a self,plan:&Self)->(out:Result<Self::Iter,Self::Fault>)
        ensures self.plan_rows(plan)==match out {Err(e)=>Err(e),Ok(it)=>Ok(Self::remaining(&it))};
}

trait StagedCommand<'a>:IndexRead {
    type Arg:'a;
    spec fn argument(arg:&Self::Arg,name:Seq<char>)->bool;
    spec fn start_at(root:&'a Self::Arg)->IndexResult<Self,Self>;
    spec fn load_at(path:&Self::Arg)->IndexResult<Self,Self::Row>;
    fn flag(arg:&Self::Arg,name:&str)->(ok:bool) ensures ok==Self::argument(arg,name@);
    fn open(root:&'a Self::Arg)->(out:IndexResult<Self,Self>) ensures out==Self::start_at(root);
    fn load(path:&Self::Arg)->(out:IndexResult<Self,Self::Row>) ensures out==Self::load_at(path);
}

spec fn staged_check<O:IndexRead>(io:&O,plan:&O::Row)->(O,IndexResult<O,bool>)
    where O::Row:for<'a> PlanRows<'a, Fault=O::Error>
{
    if !equals(plan,"kind"@,"compiler"@){(*io,Err(O::message("expected a compiler publication plan"@)))}
    else {match plan.at("version"@).as_name(){
        None=>(*io,Err(O::message("missing or invalid version"@))),
        Some(tag)=>{
            let (after,result)=lookup_index(io,tag);
            match result {
                Err(e)=>(after,Err(e)),
                Ok(None)=>(after,Ok(false)),
                Ok(Some(index))=>match index.plan_rows(plan){
                    Err(e)=>(after,Err(e)),
                    Ok(rows)=>shard_result(&after,rows),
                },
            }
        }
    }}
}

spec fn stage_command<'a,O:StagedCommand<'a>>(args:Seq<O::Arg>)->IndexResult<O,()>
    where O::Row:for<'b> PlanRows<'b, Fault=O::Error>
{
    if args.len()!=4 || !O::argument(&args[0],"--repository"@) || !O::argument(&args[2],"--plan"@){
        Err(O::message(STAGED_USAGE@))
    } else { match O::start_at(&args[1]){
        Err(e)=>Err(e),
        Ok(io)=>match O::load_at(&args[3]){
            Err(e)=>Err(e),
            Ok(plan)=>{
                let (after,result)=staged_check(&io,&plan);
                match result {
                    Err(e)=>Err(e),
                    Ok(done)=>after.publish("staged_complete"@,if done{"true"@}else{"false"@}),
                }
            }
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanRows<'a>: ShardRows<'a> {
    type Fault;
    fn checked_rows(&'a self, plan: &Self) -> Result<Self::Iter, Self::Fault>;
}
#[cfg(not(verus_keep_ghost))]
trait StagedCommand<'a>: IndexRead {
    type Arg: 'a;
    fn flag(arg: &Self::Arg, name: &str) -> bool;
    fn open(root: &'a Self::Arg) -> IndexResult<Self, Self>;
    fn load(path: &Self::Arg) -> IndexResult<Self, Self::Row>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==staged_check(old(io),plan),
))]
fn check<O: IndexRead>(io: &mut O, plan: &O::Row) -> IndexResult<O, bool>
where
    O::Row: for<'a> PlanRows<'a, Fault = O::Error>,
{
    if !text_matches(plan, "kind", "compiler") {
        return Err(O::error("expected a compiler publication plan"));
    }
    let Some(tag) = plan.text_field("version") else {
        return Err(O::error("missing or invalid version"));
    };
    let Some(index) = staged_index(io, tag)? else {
        return Ok(false);
    };
    let rows = index.checked_rows(plan)?;
    confirm_shards(io, rows)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==stage_command::<O>(args@)))]
fn execute<'a, O: StagedCommand<'a>>(args: &'a [O::Arg]) -> IndexResult<O, ()>
where
    O::Row: for<'b> PlanRows<'b, Fault = O::Error>,
{
    if args.len() != 4 || !O::flag(&args[0], "--repository") || !O::flag(&args[2], "--plan") {
        return Err(O::error(STAGED_USAGE));
    }
    let mut io = O::open(&args[1])?;
    let plan = O::load(&args[3])?;
    let done = check(&mut io, &plan)?;
    io.write("staged_complete", if done { "true" } else { "false" })
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>
    requires forall|e:E| #[trigger] stderr.requires((e,)),
    ensures match result {
        Ok(())=>code==0,
        Err(e)=>code==1 && stderr.ensures((e,),()),
    },
))]
fn finish<E, F: FnOnce(E)>(result: Result<(), E>, stderr: F) -> u8 {
    match result {
        Ok(()) => 0,
        Err(e) => {
            stderr(e);
            1
        }
    }
}

const BAD_READBACK: &str = "Release asset readback differs from metadata";
#[cfg(verus_keep_ghost)]
verus! {
trait IndexSource:Sized {
    type Data;
    type Fault;
    spec fn advertised(asset:&Self::Data)->Option<u64>;
    spec fn use_cache(&self)->bool;
    spec fn key(tag:Seq<char>)->Seq<char>;
    spec fn cache(&self,key:Seq<char>,sha:Seq<char>)->Result<Option<Vec<u8>>,Self::Fault>;
    spec fn release(&self,tag:Seq<char>,asset:&Self::Data)->Result<Vec<u8>,Self::Fault>;
    spec fn hash(bytes:Seq<u8>)->Seq<char>;
    spec fn parsed(bytes:Seq<u8>)->Result<Self::Data,Self::Fault>;
    spec fn message(reason:Seq<char>)->Self::Fault;

    fn size(asset:&Self::Data)->(n:Option<u64>) ensures n==Self::advertised(asset);
    fn enabled(&self)->(yes:bool) ensures yes==self.use_cache();
    fn index_key(tag:&str)->(name:String) ensures name@==Self::key(tag@);
    fn cached(&self,key:&str,sha:&str)->(out:Result<Option<Vec<u8>>,Self::Fault>) ensures out==self.cache(key@,sha@);
    fn download(&self,tag:&str,asset:&Self::Data)->(out:Result<Vec<u8>,Self::Fault>) ensures out==self.release(tag@,asset);
    fn checksum(bytes:&[u8])->(hash:String) ensures hash@==Self::hash(bytes@);
    fn decode(bytes:&[u8])->(out:Result<Self::Data,Self::Fault>) ensures out==Self::parsed(bytes@);
    fn invalid(reason:&'static str)->(e:Self::Fault) ensures e==Self::message(reason@);
}

spec fn verified_bytes<S:IndexSource>(bytes:Seq<u8>,size:u64,sha:&str)->bool {
    0<size<=134217728 && bytes.len()==size && S::hash(bytes)==sha@
}
spec fn from_release<S:IndexSource>(io:&S,tag:&str,asset:&S::Data,size:u64,sha:&str)->Result<S::Data,S::Fault>{
    match io.release(tag@,asset){
        Err(e)=>Err(e),
        Ok(bytes)=>if verified_bytes::<S>(bytes@,size,sha) { S::parsed(bytes@) }
            else{Err(S::message(BAD_READBACK@))},
    }
}
spec fn from_store<S:IndexSource>(io:&S,tag:&str,asset:&S::Data,sha:&str)->Result<S::Data,S::Fault>{
    match S::advertised(asset){
        None=>Err(S::message("invalid index size"@)),
        Some(size)=>{
            let result=if io.use_cache(){io.cache(S::key(tag@),sha@)}else{Ok(None)};
            match result {
                Ok(Some(bytes)) if verified_bytes::<S>(bytes@,size,sha)=>S::parsed(bytes@),
                _=>from_release(io,tag,asset,size,sha),
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait IndexSource: Sized {
    type Data;
    type Fault;
    fn size(asset: &Self::Data) -> Option<u64>;
    fn enabled(&self) -> bool;
    fn index_key(tag: &str) -> String;
    fn cached(&self, key: &str, sha: &str) -> Result<Option<Vec<u8>>, Self::Fault>;
    fn download(&self, tag: &str, asset: &Self::Data) -> Result<Vec<u8>, Self::Fault>;
    fn checksum(bytes: &[u8]) -> String;
    fn decode(bytes: &[u8]) -> Result<Self::Data, Self::Fault>;
    fn invalid(reason: &'static str) -> Self::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==verified_bytes::<S>(bytes@,size,sha)))]
fn valid_index_bytes<S: IndexSource>(bytes: &[u8], size: u64, sha: &str) -> bool {
    index_matches(bytes.len() as u64, size, S::checksum(bytes).as_str() == sha)
}

// Only a cache miss, transport failure or byte mismatch can fall back.
// Parsing is terminal once the exact bytes have been found in either store.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|key:&str,e:S::Fault| #[trigger] warn.requires((key,e)),
    ensures out==from_store(io,tag,asset,sha),
        S::advertised(asset) is Some && io.use_cache() && io.cache(S::key(tag@),sha@) is Err ==>
          exists|key:&str| key@==S::key(tag@) &&
            #[trigger] warn.ensures((key,io.cache(S::key(tag@),sha@)->Err_0),()),
))]
fn read_asset<S: IndexSource, F: FnOnce(&str, S::Fault)>(
    io: &S,
    tag: &str,
    asset: &S::Data,
    sha: &str,
    warn: F,
) -> Result<S::Data, S::Fault> {
    let Some(size) = S::size(asset) else {
        return Err(S::invalid("invalid index size"));
    };
    if io.enabled() {
        let key = S::index_key(tag);
        match io.cached(key.as_str(), sha) {
            Ok(Some(bytes)) => {
                if valid_index_bytes::<S>(&bytes, size, sha) {
                    return S::decode(&bytes);
                }
            }
            Ok(None) => {}
            Err(error) => warn(key.as_str(), error),
        }
    }
    let bytes = io.download(tag, asset)?;
    if !valid_index_bytes::<S>(&bytes, size, sha) {
        return Err(S::invalid(BAD_READBACK));
    }
    S::decode(&bytes)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|n:u64| #[trigger] read.requires((n,)), too_large.requires(()),
    ensures match out{
        Ok(bytes)=>bytes@.len()<=134217728 && read.ensures((134217729u64,),Ok(bytes)),
        Err(e)=>read.ensures((134217729u64,),Err(e)) ||
            (too_large.ensures((),e) && exists|bytes:Vec<u8>| bytes@.len()>134217728 && #[trigger] read.ensures((134217729u64,),Ok(bytes))),
    },
))]
fn capped_index<E, R: FnOnce(u64) -> Result<Vec<u8>, E>, F: FnOnce() -> E>(
    read: R,
    too_large: F,
) -> Result<Vec<u8>, E> {
    let bytes = read(MAX_INDEX + 1)?;
    if bytes.len() as u64 > MAX_INDEX {
        return Err(too_large());
    }
    Ok(bytes)
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
spec fn read_regular<E,M:FnOnce()->Result<bool,E>,R:FnOnce()->Result<Vec<u8>,E>>(meta:M,read:R,out:Result<Option<Vec<u8>>,E>)->bool{
    match out {
        Ok(None)=>meta.ensures((),Ok(false)),
        Ok(Some(bytes))=>meta.ensures((),Ok(true)) && read.ensures((),Ok(bytes)),
        Err(e)=>meta.ensures((),Err(e)) || meta.ensures((),Ok(true)) && read.ensures((),Err(e)),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires sdk.requires(()),process.requires(()),meta.requires(()),read.requires(()),
        forall|s:T| #[trigger] diagnostic.requires((s,)),
    ensures if bound {
        exists|r:Result<(),E>| #[trigger] sdk.ensures((),r) &&
            if r is Ok {read_regular(meta,read,out)} else {out==Ok(None)}
    } else {
        exists|r:Result<(Option<i32>,T),E>| #[trigger] process.ensures((),r) &&
            match r {
                Err(e)=>out==Err(e),
                Ok((Some(0),_))=>read_regular(meta,read,out),
                Ok((Some(4),_))=>out==Ok(None),
                Ok((_,status))=>out is Err && diagnostic.ensures((status,),out->Err_0),
            }
    },
))]
fn cache_file<E, T, S, P, D, M, R>(
    bound: bool,
    sdk: S,
    process: P,
    diagnostic: D,
    meta: M,
    read: R,
) -> Result<Option<Vec<u8>>, E>
where
    S: FnOnce() -> Result<(), E>,
    P: FnOnce() -> Result<(Option<i32>, T), E>,
    D: FnOnce(T) -> E,
    M: FnOnce() -> Result<bool, E>,
    R: FnOnce() -> Result<Vec<u8>, E>,
{
    if bound {
        if sdk().is_err() {
            return Ok(None);
        }
    } else {
        let (code, status) = process()?;
        match code {
            Some(0) => {}
            Some(4) => return Ok(None),
            _ => return Err(diagnostic(status)),
        }
    }
    if !meta()? {
        return Ok(None);
    }
    Ok(Some(read()?))
}

pub(crate) enum JsonShape {
    Null,
    Bool(bool),
    Number { zero: bool },
    Collection(usize),
}

type Stored<V> = std::collections::BTreeMap<String, <V as ReleaseRow>::Assets>;
type DirectoryResult<V, T> = Result<T, <V as ReleaseRow>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) trait ReleaseRow:IndexFields {
    type Assets;
    type Fault;
    spec fn shape(&self)->JsonShape;
    spec fn list(&self)->Option<&[Self]>;
    spec fn table(files:&Self::Assets)->Map<Seq<char>,Self>;
    spec fn saved(stable:&Stored<Self>)->Map<Seq<char>,Self::Assets>;
    spec fn invalid_tag(tag:Seq<char>)->Self::Fault;
    spec fn diagnostic(reason:Seq<char>)->Self::Fault;
    fn json_shape(&self)->(out:JsonShape) ensures out==self.shape();
    fn get_field<'a>(&'a self,key:&str)->(v:&'a Self) ensures v==self.at(key@);
    fn array(&self)->(v:Option<&[Self]>) ensures v==self.list();
    fn new_assets()->(files:Self::Assets) ensures Self::table(&files)==Map::<Seq<char>,Self>::empty();
    fn register(files:&mut Self::Assets,name:&str,row:&Self)
        ensures Self::table(final(files))==Self::table(old(files)).insert(name@,*row);
    fn find<'a>(stable:&'a Stored<Self>,tag:&str)->(out:Option<&'a Self::Assets>)
        ensures (out is Some)==Self::saved(stable).contains_key(tag@),
            out is Some ==> *out.unwrap()==Self::saved(stable)[tag@];
    fn save<'a>(stable:&'a mut Stored<Self>,tag:&str,files:Self::Assets)->(out:&'a Self::Assets)
        requires !Self::saved(old(stable)).contains_key(tag@),
        ensures Self::saved(final(stable))==Self::saved(old(stable)).insert(tag@,files),*out==files;
    fn unexpected(tag:&str)->(e:Self::Fault) ensures e==Self::invalid_tag(tag@);
    fn problem(reason:&'static str)->(e:Self::Fault) ensures e==Self::diagnostic(reason@);
}

pub(crate) closed spec fn nonempty(value:JsonShape)->bool{
    match value{
        JsonShape::Null=>false,
        JsonShape::Bool(b)=>b,
        JsonShape::Number{zero}=>!zero,
        JsonShape::Collection(n)=>n>0,
    }
}

spec fn fill_assets<V:ReleaseRow>(rows:Seq<V>,files:Map<Seq<char>,V>)->DirectoryResult<V,Map<Seq<char>,V>>
    decreases rows.len()
{
    if rows.len()==0{Ok(files)}
    else {match rows[0].at("name"@).as_name(){
        None=>Err(V::diagnostic("missing or invalid name"@)),
        Some(name)=>fill_assets(rows.drop_first(),files.insert(name@,rows[0])),
    }}
}

spec fn listed_assets<V:ReleaseRow>(release:&V,tag:&str)->DirectoryResult<V,Map<Seq<char>,V>>{
    if release.shape()==JsonShape::Null{Ok(Map::<Seq<char>,V>::empty())}
    else if !equals(release,"tag_name"@,tag@) || release.at("draft"@).shape()!=JsonShape::Bool(false){
        Err(V::invalid_tag(tag@))
    } else { match release.at("assets"@).list(){
        None=>Err(V::diagnostic("invalid module Release assets"@)),
        Some(rows)=>fill_assets(rows@,Map::empty()),
    }}
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait ReleaseRow: IndexFields {
    type Assets;
    type Fault;
    fn json_shape(&self) -> JsonShape;
    fn get_field<'a>(&'a self, key: &str) -> &'a Self;
    fn array(&self) -> Option<&[Self]>;
    fn new_assets() -> Self::Assets;
    fn register(files: &mut Self::Assets, name: &str, row: &Self);
    fn find<'a>(stable: &'a Stored<Self>, tag: &str) -> Option<&'a Self::Assets>;
    fn save<'a>(stable: &'a mut Stored<Self>, tag: &str, files: Self::Assets) -> &'a Self::Assets;
    fn unexpected(tag: &str) -> Self::Fault;
    fn problem(reason: &'static str) -> Self::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes=>ensures yes==nonempty(value.shape())))]
pub(crate) fn truthy<V: ReleaseRow>(value: &V) -> bool {
    match value.json_shape() {
        JsonShape::Null => false,
        JsonShape::Bool(b) => b,
        JsonShape::Number { zero } => !zero,
        JsonShape::Collection(n) => n != 0,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    listed_assets(release,tag)==match out{Err(e)=>Err(e),Ok(files)=>Ok(V::table(&files))},
))]
fn release_assets<V: ReleaseRow>(release: &V, tag: &str) -> DirectoryResult<V, V::Assets> {
    let mut files = V::new_assets();
    if matches!(release.json_shape(), JsonShape::Null) {
        return Ok(files);
    }
    if !text_matches(release, "tag_name", tag)
        || !matches!(
            release.get_field("draft").json_shape(),
            JsonShape::Bool(false)
        )
    {
        return Err(V::unexpected(tag));
    }
    let Some(rows) = release.get_field("assets").array() else {
        return Err(V::problem("invalid module Release assets"));
    };
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),fill_assets(rows@.skip(i as int),V::table(&files))==listed_assets(release,tag),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let asset = &rows[i];
        let Some(name) = asset.text_field("name") else {
            return Err(V::problem("missing or invalid name"));
        };
        V::register(&mut files, name, asset);
        i += 1;
    }
    Ok(files)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires fetch.requires((tag,)),
    ensures ({
        let before=V::saved(old(stable));
        let after=V::saved(final(stable));
        if before.contains_key(tag@) {
            before==after && *final(transient)==*old(transient) && out is Ok && *(out->Ok_0)==before[tag@]
        } else {
            exists|r:DirectoryResult<V,V>| #[trigger] fetch.ensures((tag,),r) &&
            match r {
                Err(e)=>before==after && *final(transient)==*old(transient) && out==Err(e),
                Ok(release)=>match listed_assets(&release,tag) {
                    Err(e)=>before==after && *final(transient)==*old(transient) && out==Err(e),
                    Ok(files)=> out is Ok && V::table((out->Ok_0))==files &&
                      if nonempty(release.at("prerelease"@).shape()){
                        after==before && *final(transient)==*(out->Ok_0)
                      } else {
                        after==before.insert(tag@,*(out->Ok_0)) && *final(transient)==*old(transient)
                      }
                }
            }
        }
    }),
))]
fn observe<'a, V: ReleaseRow, F: FnOnce(&str) -> DirectoryResult<V, V>>(
    stable: &'a mut Stored<V>,
    transient: &'a mut V::Assets,
    tag: &str,
    fetch: F,
) -> DirectoryResult<V, &'a V::Assets> {
    if V::find(stable, tag).is_some() {
        return Ok(V::find(stable, tag).unwrap());
    }
    let release = fetch(tag)?;
    let files = release_assets(&release, tag)?;
    if truthy(release.get_field("prerelease")) {
        *transient = files;
        return Ok(transient);
    }
    Ok(V::save(stable, tag, files))
}

type Groups<'a, V> = std::collections::BTreeMap<&'a str, Vec<(&'a str, &'a V)>>;

#[cfg(verus_keep_ghost)]
verus! {
type Entries<'a,V>=Seq<(&'a str,&'a V)>;
type Members<'a,V>=Map<Seq<char>,Entries<'a,V>>;

trait PlanFields:ReleaseRow{
    spec fn object(&self)->bool;
    spec fn names(&self)->Seq<Seq<char>>;
    spec fn replaced(&self,group:Seq<char>)->Self;
    spec fn field_error(key:Seq<char>)->Self::Fault;
    spec fn mismatch(name:Seq<char>)->Self::Fault;
    spec fn groups<'a>(members:&Groups<'a,Self>)->Members<'a,Self>;
    fn is_object(&self)->(ok:bool) ensures ok==self.object();
    fn same_names(&self,other:&Self)->(ok:bool)
        requires self.object(),other.object(),
        ensures ok==(self.names()==other.names());
    fn with_shard(&self,group:&str)->(copy:Self)
        requires self.object(), ensures copy==self.replaced(group@);
    fn same_value(&self,other:&Self)->(ok:bool) ensures ok==self.equal_json(other);
    fn missing(key:&str)->(e:Self::Fault) ensures e==Self::field_error(key@);
    fn different(name:&str)->(e:Self::Fault) ensures e==Self::mismatch(name@);
    fn empty_groups<'a>()->(m:Groups<'a,Self>) ensures Self::groups(&m)==Members::<Self>::empty();
    fn add_member<'a>(m:&mut Groups<'a,Self>,group:&'a str,name:&'a str,key:&'a Self)
        ensures Self::groups(final(m))==append_member(Self::groups(old(m)),group@,name,key);
}

trait PlanEntries<'a>:PlanFields+'a{
    type Cursor;
    spec fn ordered(&'a self)->Entries<'a,Self>;
    spec fn unread(cursor:&Self::Cursor)->Entries<'a,Self>;
    fn entries(&'a self)->(it:Self::Cursor)
        requires self.object(), ensures Self::unread(&it)==self.ordered();
    fn advance(cursor:&mut Self::Cursor)->(row:Option<(&'a str,&'a Self)>)
        ensures match row{
            None=>Self::unread(old(cursor)).len()==0,
            Some(pair)=>Self::unread(old(cursor)).len()>0 && pair==Self::unread(old(cursor))[0] &&
                Self::unread(final(cursor))==Self::unread(old(cursor)).drop_first(),
        };
}

spec fn append_member<'a,V>(m:Members<'a,V>,group:Seq<char>,name:&'a str,key:&'a V)->Members<'a,V>{
    let prior=if m.contains_key(group){m[group]}else{Seq::empty()};
    m.insert(group,prior.push((name,key)))
}

spec fn required_field<V:PlanFields>(row:&V,key:Seq<char>)->DirectoryResult<V,&str>{
    match row.at(key).as_name(){
        None=>Err(V::field_error(key)),
        Some(s)=>Ok(s),
    }
}
spec fn agrees<V:PlanFields>(plan:&V,index:&V,name:Seq<char>)->bool {
    plan.at(name).shape()!=JsonShape::Null && index.at(name).equal_json(plan.at(name))
}
spec fn gate<V:PlanFields>(plan:&V,index:&V)->DirectoryResult<V,()>{
    let indexed=index.at("targets"@);
    let expected=plan.at("targets"@);
    let kind=if nonempty(plan.at("historical_index"@).shape()){
        index.at("kind"@).shape()==JsonShape::Null
    }else {index.at("kind"@).equal_json(plan.at("kind"@))};
    if !indexed.object(){Err(V::diagnostic("invalid indexed targets"@))}
    else if !expected.object(){Err(V::diagnostic("invalid planned targets"@))}
    else if !kind{Err(V::diagnostic("staged module publication kind differs from plan"@))}
    else if !index.at("compiler_version"@).equal_json(plan.at("compiler_version"@)) ||
        !index.at("combined_report_version"@).equal_json(plan.at("combined_report_version"@)){
        Err(V::diagnostic("staged publication input version differs from plan"@))
    }else if !agrees(plan,index,"schema"@) || !agrees(plan,index,"source"@) ||
        !agrees(plan,index,"version"@) || !agrees(plan,index,"mathlib"@) || indexed.names()!=expected.names(){
        Err(V::diagnostic("staged module index differs from publication plan"@))
    }else{Ok(())}
}

spec fn input<'a,V:PlanFields>(planned:&V,name:&str,row:&'a V)->DirectoryResult<V,(&'a str,&'a V)>{
    let target=planned.at(name@);
    if !row.object(){Err(V::diagnostic("invalid indexed target"@))}
    else{match required_field(target,"shard"@){
        Err(e)=>Err(e),
        Ok(group)=>if !row.replaced(group@).equal_json(target){Err(V::mismatch(name@))}
            else{match required_field(row,"shard"@){
                Err(e)=>Err(e),
                Ok(owner)=>if row.at("key"@).shape()==JsonShape::Null{Err(V::diagnostic("missing target key"@))}
                    else{Ok((owner,row.at("key"@)))},
            }},
    }}
}

spec fn grouped<'a,V:PlanFields>(planned:&V,rows:Entries<'a,V>,m:Members<'a,V>)->DirectoryResult<V,Members<'a,V>>
    decreases rows.len()
{
    if rows.len()==0{Ok(m)}
    else{
        let (name,row)=rows[0];
        match input(planned,name,row){
            Err(e)=>Err(e),
            Ok((owner,key))=>grouped(planned,rows.drop_first(),append_member(m,owner@,name,key)),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanFields: ReleaseRow {
    fn is_object(&self) -> bool;
    fn same_names(&self, other: &Self) -> bool;
    fn with_shard(&self, group: &str) -> Self;
    fn same_value(&self, other: &Self) -> bool;
    fn missing(key: &str) -> Self::Fault;
    fn different(name: &str) -> Self::Fault;
    fn empty_groups<'a>() -> Groups<'a, Self>;
    fn add_member<'a>(m: &mut Groups<'a, Self>, group: &'a str, name: &'a str, key: &'a Self);
}
#[cfg(not(verus_keep_ghost))]
trait PlanEntries<'a>: PlanFields + 'a {
    type Cursor;
    fn entries(&'a self) -> Self::Cursor;
    fn advance(cursor: &mut Self::Cursor) -> Option<(&'a str, &'a Self)>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==required_field(row,key@)))]
fn field<'a, V: PlanFields>(row: &'a V, key: &str) -> DirectoryResult<V, &'a str> {
    match row.text_field(key) {
        Some(s) => Ok(s),
        None => Err(V::missing(key)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==agrees(plan,index,key@)))]
fn header<V: PlanFields>(plan: &V, index: &V, key: &str) -> bool {
    !matches!(plan.get_field(key).json_shape(), JsonShape::Null) && index.same_field(plan, key)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==gate(plan,index)))]
fn check_headers<V: PlanFields>(plan: &V, index: &V) -> DirectoryResult<V, ()> {
    let kind = if truthy(plan.get_field("historical_index")) {
        matches!(index.get_field("kind").json_shape(), JsonShape::Null)
    } else {
        index.same_field(plan, "kind")
    };
    let indexed = index.get_field("targets");
    let expected = plan.get_field("targets");
    if !indexed.is_object() {
        return Err(V::problem("invalid indexed targets"));
    }
    if !expected.is_object() {
        return Err(V::problem("invalid planned targets"));
    }
    match plan_gate(
        kind,
        index.same_field(plan, "compiler_version")
            && index.same_field(plan, "combined_report_version"),
        header(plan, index, "schema")
            && header(plan, index, "source")
            && header(plan, index, "version")
            && header(plan, index, "mathlib")
            && indexed.same_names(expected),
    ) {
        1 => Err(V::problem(
            "staged module publication kind differs from plan",
        )),
        2 => Err(V::problem(
            "staged publication input version differs from plan",
        )),
        3 => Err(V::problem(
            "staged module index differs from publication plan",
        )),
        _ => Ok(()),
    }
}

// The physical group may differ after splitting. Compare the complete target
// with only its shard restored to the original plan's value.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==input(planned,name,row)))]
fn target_input<'a, V: PlanFields>(
    planned: &V,
    name: &str,
    row: &'a V,
) -> DirectoryResult<V, (&'a str, &'a V)> {
    if !row.is_object() {
        return Err(V::problem("invalid indexed target"));
    }
    let target = planned.get_field(name);
    let group = field(target, "shard")?;
    if !row.with_shard(group).same_value(target) {
        return Err(V::different(name));
    }
    let owner = field(row, "shard")?;
    let key = row.get_field("key");
    if matches!(key.json_shape(), JsonShape::Null) {
        return Err(V::problem("missing target key"));
    }
    Ok((owner, key))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{Err(e)=>Err(e),Ok(m)=>Ok(V::groups(&m))})==match gate(plan,index){
        Err(e)=>Err(e),
        Ok(())=>grouped(plan.at("targets"@),index.at("targets"@).ordered(),Map::empty()),
    },
))]
fn collect_targets<'a, V: PlanEntries<'a>>(
    plan: &V,
    index: &'a V,
) -> DirectoryResult<V, Groups<'a, V>> {
    check_headers(plan, index)?;
    let expected = plan.get_field("targets");
    let mut it = index.get_field("targets").entries();
    let mut groups = V::empty_groups();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant gate(plan,index)==Ok(()),expected==plan.at("targets"@),
            grouped(expected,V::unread(&it),V::groups(&groups))==
                grouped(expected,index.at("targets"@).ordered(),Map::empty()),
        decreases V::unread(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::advance(&mut it) else {
            return Ok(groups);
        };
        let (owner, key) = target_input(expected, name, row)?;
        V::add_member(&mut groups, owner, name, key);
    }
}

const SHARD_MISMATCH: &str = "staged module shards differ from indexed targets";
const NO_IMPORTS: &str = "existing immutable compiler index has no verified import selection";
type Group<'a, V> = Vec<(&'a str, &'a V)>;

#[cfg(verus_keep_ghost)]
verus! {
trait GroupFields:PlanFields{
    spec fn keys<'a>(m:Members<'a,Self>)->Seq<Seq<char>>;
    spec fn member_json<'a>(pairs:Entries<'a,Self>)->Self;
    spec fn schema()->Self;
    spec fn qualified(&self)->Self;
    spec fn address_of<'a>(domain:&Self,mathlib:&Self,pairs:Entries<'a,Self>)->DirectoryResult<Self,String>;
    spec fn one(&self)->bool;
    fn same_groups(&self,m:&Groups<Self>)->(yes:bool)
        requires self.object(),ensures yes==(self.names()==Self::keys(Self::groups(m)));
    fn members<'a,'b>(m:&'b Groups<'a,Self>,name:&str)->(out:Option<&'b Group<'a,Self>>)
        ensures (out is Some)==Self::groups(m).contains_key(name@),
            out is Some ==> out.unwrap()@==Self::groups(m)[name@];
    fn names_for(pairs:&Group<Self>)->(v:Self) ensures v==Self::member_json(pairs@);
    fn bare_schema()->(v:Self) ensures v==Self::schema();
    fn with_kind(&self)->(v:Self) ensures v==self.qualified();
    fn fingerprint(domain:&Self,mathlib:&Self,pairs:&Group<Self>)->(out:DirectoryResult<Self,String>)
        ensures out==Self::address_of(domain,mathlib,pairs@);
    fn numeric_one(&self)->(yes:bool) ensures yes==self.one();
}

spec fn group_check<V:GroupFields>(kind:&V,mathlib:&V,row:&V,pairs:Entries<V>)->DirectoryResult<V,()>{
    let domain=if kind.shape()==JsonShape::Null{V::schema()}else{kind.qualified()};
    match V::address_of(&domain,mathlib,pairs){
        Err(e)=>Err(e),
        Ok(sha)=>if row.at("members"@).equal_json(&V::member_json(pairs)) &&
            equals(row,"fingerprint"@,sha@){Ok(())}else{Err(V::diagnostic(SHARD_MISMATCH@))},
    }
}

spec fn verify_groups<V:GroupFields>(kind:&V,mathlib:&V,rows:Entries<V>,m:Members<V>)->DirectoryResult<V,()>
    decreases rows.len()
{
    if rows.len()==0{Ok(())}
    else{
        let (key,row)=rows[0];
        if !m.contains_key(key@){Err(V::diagnostic(SHARD_MISMATCH@))}
        else{match group_check(kind,mathlib,row,m[key@]){
            Err(e)=>Err(e),
            Ok(())=>verify_groups(kind,mathlib,rows.drop_first(),m),
        }}
    }
}

spec fn verify_index<'a,V:GroupFields+PlanEntries<'a>>(plan:&V,index:&'a V,m:Members<'a,V>)->DirectoryResult<V,()>{
    let shards=index.at("shards"@);
    if !shards.object() || shards.names()!=V::keys(m){Err(V::diagnostic(SHARD_MISMATCH@))}
    else {match verify_groups(index.at("kind"@),plan.at("mathlib"@),shards.ordered(),m){
        Err(e)=>Err(e),
        Ok(())=>{
            let receipt=index.at("compiler_imports_verified"@);
            if nonempty(plan.at("compiler_dag"@).at("coherent"@).shape()) &&
                !(receipt.one() || receipt.shape()==JsonShape::Bool(true)){Err(V::diagnostic(NO_IMPORTS@))}
            else{Ok(())}
        }
    }}
}

spec fn validated_plan<'a,V:GroupFields+PlanEntries<'a>>(plan:&V,index:&'a V)->DirectoryResult<V,()>{
    match gate(plan,index){
        Err(e)=>Err(e),
        Ok(())=>match grouped(plan.at("targets"@),index.at("targets"@).ordered(),Map::empty()){
            Err(e)=>Err(e),
            Ok(m)=>verify_index(plan,index,m),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait GroupFields: PlanFields {
    fn same_groups(&self, m: &Groups<Self>) -> bool;
    fn members<'a, 'b>(m: &'b Groups<'a, Self>, name: &str) -> Option<&'b Group<'a, Self>>;
    fn names_for(pairs: &Group<Self>) -> Self;
    fn bare_schema() -> Self;
    fn with_kind(&self) -> Self;
    fn fingerprint(
        domain: &Self,
        mathlib: &Self,
        pairs: &Group<Self>,
    ) -> DirectoryResult<Self, String>;
    fn numeric_one(&self) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==group_check(kind,mathlib,row,pairs@)))]
fn check_group<V: GroupFields>(
    kind: &V,
    mathlib: &V,
    row: &V,
    pairs: &Group<V>,
) -> DirectoryResult<V, ()> {
    let names = V::names_for(pairs);
    let domain = if matches!(kind.json_shape(), JsonShape::Null) {
        V::bare_schema()
    } else {
        kind.with_kind()
    };
    let address = V::fingerprint(&domain, mathlib, pairs)?;
    if !group_matches(
        row.get_field("members").same_value(&names),
        text_matches(row, "fingerprint", address.as_str()),
    ) {
        return Err(V::problem(SHARD_MISMATCH));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires shards.object(),
    ensures out==verify_groups(kind,mathlib,shards.ordered(),V::groups(m)),
))]
fn check_groups<'a, V: GroupFields + PlanEntries<'a>>(
    kind: &V,
    mathlib: &V,
    shards: &'a V,
    m: &Groups<V>,
) -> DirectoryResult<V, ()> {
    let mut cursor = shards.entries();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant verify_groups(kind,mathlib,V::unread(&cursor),V::groups(m))==
            verify_groups(kind,mathlib,shards.ordered(),V::groups(m)),
        decreases V::unread(&cursor).len(),
    ))]
    loop {
        let Some((key, row)) = V::advance(&mut cursor) else {
            return Ok(());
        };
        let Some(pairs) = V::members(m, key) else {
            return Err(V::problem(SHARD_MISMATCH));
        };
        check_group(kind, mathlib, row, pairs)?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==validated_plan(plan,index)))]
fn validate_index<'a, V: GroupFields + PlanEntries<'a>>(
    plan: &V,
    index: &'a V,
) -> DirectoryResult<V, ()> {
    let members = collect_targets(plan, index)?;
    let shards = index.get_field("shards");
    if !shards.is_object() || !shards.same_groups(&members) {
        return Err(V::problem(SHARD_MISMATCH));
    }
    check_groups(
        index.get_field("kind"),
        plan.get_field("mathlib"),
        shards,
        &members,
    )?;
    let verified = index.get_field("compiler_imports_verified");
    let verified = verified.numeric_one() || matches!(verified.json_shape(), JsonShape::Bool(true));
    if !imports_admitted(
        truthy(plan.get_field("compiler_dag").get_field("coherent")),
        verified,
    ) {
        return Err(V::problem(NO_IMPORTS));
    }
    Ok(())
}

const COLUMNS: [&str; 8] = [
    "schema",
    "source",
    "version",
    "mathlib",
    "targets",
    "kind",
    "compiler_version",
    "combined_report_version",
];

#[cfg(verus_keep_ghost)]
verus! {
trait Compose:GroupFields{
    spec fn from_map(rows:Map<Seq<char>,Self>)->Self;
    spec fn inserted(&self,key:Seq<char>,v:&Self)->Self;
    spec fn flag()->Self;
    spec fn missing_shards(count:nat,first:Seq<char>)->Self::Fault;
    spec fn encoded(&self)->DirectoryResult<Self,Vec<u8>>;
    fn lookup<'a>(&'a self,key:&str)->(v:Option<&'a Self>) ensures v==self.item(key@);
    fn index(rows:Self::Assets)->(v:Self) ensures v==Self::from_map(Self::table(&rows));
    fn set(&mut self,key:&str,v:&Self) ensures *final(self)==old(self).inserted(key@,v);
    fn one_flag()->(v:Self) ensures v==Self::flag();
    fn unavailable(count:usize,first:&str)->(e:Self::Fault) ensures e==Self::missing_shards(count as nat,first@);
    fn encode(&self)->(out:DirectoryResult<Self,Vec<u8>>) ensures out==self.encoded();
}

spec fn aligned<V:Compose>(row:&V,shard:&V,report:bool)->bool{
    row.at("members"@).equal_json(shard.at("members"@))
    && row.at("fingerprint"@).equal_json(shard.at("fingerprint"@))
    && (shard.item("assembly"@).is_none() || row.at("assembly"@).equal_json(shard.at("assembly"@)))
    && (!report || (shard.at("key"@).as_name().is_some() && row.at("key"@).equal_json(shard.at("key"@))))
}
spec fn pick<'a,V:Compose>(inherited:&'a V,partials:&'a V,name:&str,shard:&V,report:bool)->Option<&'a V>{
    match inherited.item(name@){
        Some(row) if aligned(row,shard,report)=>Some(row),
        _=>match partials.item(name@) {
            Some(row) if aligned(row,shard,report)=>Some(row),
            _=>None,
        }
    }
}

spec fn gathered<'a,V:Compose>(entries:Entries<'a,V>,prior:&V,parts:&V,report:bool,
        rows:Map<Seq<char>,V>,missing:Seq<&'a str>)->DirectoryResult<V,Map<Seq<char>,V>>
    decreases entries.len()
{
    if entries.len()==0{
        if missing.len()==0 {Ok(rows)}
        else{Err(V::missing_shards(missing.len(),missing[0]@))}
    }else{
        let (name,shard)=entries[0];
        match pick(prior,parts,name,shard,report){
            Some(row)=>gathered(entries.drop_first(),prior,parts,report,rows.insert(name@,*row),missing),
            None=>gathered(entries.drop_first(),prior,parts,report,rows,missing.push(name)),
        }
    }
}

spec fn chosen_rows<'a,V:Compose+PlanEntries<'a>>(plan:&'a V,partials:&V)->DirectoryResult<V,Map<Seq<char>,V>>{
    let planned=plan.at("shards"@);
    let prior=plan.at("inherited"@);
    if nonempty(plan.at("historical_index"@).shape()){Err(V::diagnostic("historical compiler index unavailable"@))}
    else if !planned.object(){Err(V::diagnostic("invalid planned shards"@))}
    else if !prior.object(){Err(V::diagnostic("invalid inherited receipts"@))}
    else if !partials.object(){Err(V::diagnostic("invalid partial receipts"@))}
    else{gathered(planned.ordered(),prior,partials,equals(plan,"kind"@,"report"@),Map::empty(),Seq::empty())}
}

spec fn optional<V:Compose>(index:V,src:&V,name:&str,key:&str)->V{
    match src.item(name@){None=>index,Some(value)=>index.inserted(key@,value)}
}
spec fn copied<V:Compose>(plan:&V,fields:Seq<&str>,index:V)->V
    decreases fields.len()
{
    if fields.len()==0{index}
    else{copied(plan,fields.drop_first(),optional(index,plan,fields[0],fields[0]))}
}
spec fn built<V:Compose>(plan:&V,rows:Map<Seq<char>,V>)->V{
    let index=copied(plan,COLUMNS@,V::from_map(rows));
    let dag=plan.at("compiler_dag"@);
    let index=if equals(plan,"kind"@,"report"@){index}else{optional(index,dag,"environment","compiler_environment")};
    if nonempty(dag.at("coherent"@).shape()){index.inserted("compiler_imports_verified"@,&V::flag())}else{index}
}

spec fn assembly<V:Compose+for<'a> PlanEntries<'a>>(plan:&V,partials:&V)->DirectoryResult<V,Vec<u8>>{
    match chosen_rows(plan,partials){
        Err(e)=>Err(e),
        Ok(rows)=>{
            let index=built(plan,rows);
            match validated_plan(plan,&index){Err(e)=>Err(e),Ok(())=>index.encoded()}
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Compose: GroupFields {
    fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self>;
    fn index(rows: Self::Assets) -> Self;
    fn set(&mut self, key: &str, v: &Self);
    fn one_flag() -> Self;
    fn unavailable(count: usize, first: &str) -> Self::Fault;
    fn encode(&self) -> DirectoryResult<Self, Vec<u8>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==pick(prior,partials,name,shard,report)))]
fn choose_receipt<'a, V: Compose>(
    prior: &'a V,
    partials: &'a V,
    name: &str,
    shard: &V,
    report: bool,
) -> Option<&'a V> {
    if let Some(row) = prior.lookup(name) {
        if matches_plan(row, shard, report) {
            return Some(row);
        }
    }
    if let Some(row) = partials.lookup(name) {
        if matches_plan(row, shard, report) {
            return Some(row);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    chosen_rows(plan,partials)==match out{Err(e)=>Err(e),Ok(files)=>Ok(V::table(&files))},
))]
fn assemble_rows<'a, V: Compose + PlanEntries<'a>>(
    plan: &'a V,
    partials: &V,
) -> DirectoryResult<V, V::Assets> {
    if truthy(plan.get_field("historical_index")) {
        return Err(V::problem("historical compiler index unavailable"));
    }
    let report = text_matches(plan, "kind", "report");
    let planned = plan.get_field("shards");
    if !planned.is_object() {
        return Err(V::problem("invalid planned shards"));
    }
    let prior = plan.get_field("inherited");
    if !prior.is_object() {
        return Err(V::problem("invalid inherited receipts"));
    }
    if !partials.is_object() {
        return Err(V::problem("invalid partial receipts"));
    }
    let mut rows = V::new_assets();
    let mut missing = Vec::new();
    let mut cursor = planned.entries();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant gathered(V::unread(&cursor),prior,partials,report,V::table(&rows),missing@)==chosen_rows(plan,partials),
        decreases V::unread(&cursor).len(),
    ))]
    loop {
        let Some((name, shard)) = V::advance(&mut cursor) else {
            if !missing.is_empty() {
                return Err(V::unavailable(missing.len(), missing[0]));
            }
            return Ok(rows);
        };
        match choose_receipt(prior, partials, name, shard, report) {
            Some(row) => V::register(&mut rows, name, row),
            None => missing.push(name),
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures *final(index)==optional(*old(index),src,key,dest)))]
fn copy_field<V: Compose>(index: &mut V, src: &V, key: &str, dest: &str) {
    if let Some(value) = src.lookup(key) {
        index.set(dest, value);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==built(plan,V::table(&rows))))]
fn compose_index<V: Compose>(plan: &V, rows: V::Assets) -> V {
    let mut index = V::index(rows);
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(COLUMNS@.skip(0)==COLUMNS@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=COLUMNS.len(),
            copied(plan,COLUMNS@.skip(i as int),index)==copied(plan,COLUMNS@,V::from_map(V::table(&rows))),
        decreases COLUMNS.len()-i,
    ))]
    while i < COLUMNS.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(COLUMNS@.skip(i as int)[0]==COLUMNS@[i as int]);
            assert(COLUMNS@.skip(i as int).drop_first()==COLUMNS@.skip(i+1));
        }
        let key = COLUMNS[i];
        copy_field(&mut index, plan, key, key);
        i += 1;
    }
    let dag = plan.get_field("compiler_dag");
    if !text_matches(plan, "kind", "report") {
        copy_field(&mut index, dag, "environment", "compiler_environment");
    }
    if truthy(dag.get_field("coherent")) {
        index.set("compiler_imports_verified", &V::one_flag());
    }
    index
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==assembly(plan,partials)))]
fn assemble_index<V: Compose + for<'a> PlanEntries<'a>>(
    plan: &V,
    partials: &V,
) -> DirectoryResult<V, Vec<u8>> {
    let rows = assemble_rows(plan, partials)?;
    let index = compose_index(plan, rows);
    validate_index(plan, &index)?;
    index.encode()
}

const REUSE_USAGE: &str = "usage: reuse-module-index PLAN INDEX";
const ASSEMBLE_USAGE: &str = "usage: assemble-module-index PLAN PARTIALS";
const BAD_PLAN: &str = "invalid staged publication plan identity";

#[cfg(verus_keep_ghost)]
verus! {
trait IndexFile:Sized{
    spec fn raw(&self)->Result<Vec<u8>,Self::Fault>;
    type Fault;
    fn read(&self)->(out:Result<Vec<u8>,Self::Fault>) ensures out==self.raw();
}

trait ModuleValue:Compose {
    spec fn decoded(bytes:Seq<u8>)->DirectoryResult<Self,Self>;
    fn parse(bytes:&[u8])->(out:DirectoryResult<Self,Self>) ensures out==Self::decoded(bytes@);
}

spec fn is_address(version:Seq<u8>,source:Seq<u8>,report:bool)->bool{
    crate::publication_policy::publication_address(version,source,report)
}

spec fn may_reuse<V:Compose>(plan:&V)->DirectoryResult<V,()>{
    let report=equals(plan,"kind"@,"report"@);
    match required_field(plan,"version"@){
        Err(e)=>Err(e),
        Ok(version)=>match required_field(plan,"source"@){
            Err(e)=>Err(e),
            Ok(source)=>if is_address(version.spec_bytes(),source.spec_bytes(),report) &&
                equals(plan,"schema"@,SCHEMA@) && (equals(plan,"kind"@,"compiler"@) ||
                    (report && !nonempty(plan.at("historical_index"@).shape()))){
                Ok(())
            }else{Err(V::diagnostic(BAD_PLAN@))},
        }
    }
}

spec fn module_data<V:ModuleValue+for<'a> PlanEntries<'a>>(plan:&V,bytes:Vec<u8>,reuse:bool)->DirectoryResult<V,Vec<u8>>{
    match V::decoded(bytes@){
        Err(e)=>Err(e),
        Ok(data)=>if reuse{match validated_plan(plan,&data){Err(e)=>Err(e),Ok(())=>Ok(bytes)}}
            else{assembly(plan,&data)},
    }
}

spec fn module_bytes<V:ModuleValue+for<'a> PlanEntries<'a>,P:IndexFile<Fault=V::Fault>>(args:Seq<P>,reuse:bool)->DirectoryResult<V,Vec<u8>>{
    if args.len()!=2{Err(V::diagnostic(if reuse{REUSE_USAGE@}else{ASSEMBLE_USAGE@}))}
    else{match args[0].raw(){
        Err(e)=>Err(e),
        Ok(input)=>match V::decoded(input@){
            Err(e)=>Err(e),
            Ok(plan)=>match may_reuse(&plan){
                Err(e)=>Err(e),
                Ok(())=>match args[1].raw(){
                    Err(e)=>Err(e),
                    Ok(bytes)=>module_data(&plan,bytes,reuse),
                }
            }
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait IndexFile: Sized {
    type Fault;
    fn read(&self) -> Result<Vec<u8>, Self::Fault>;
}
#[cfg(not(verus_keep_ghost))]
trait ModuleValue: Compose {
    fn parse(bytes: &[u8]) -> DirectoryResult<Self, Self>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==may_reuse(plan)))]
fn check_layout<V: Compose>(plan: &V) -> DirectoryResult<V, ()> {
    let report = text_matches(plan, "kind", "report");
    let addressed = crate::publication_policy::publication_tag(
        field(plan, "version")?.as_bytes(),
        field(plan, "source")?.as_bytes(),
        report,
    );
    if !reusable_layout(
        text_matches(plan, "kind", "compiler"),
        report,
        truthy(plan.get_field("historical_index")),
        addressed,
        text_matches(plan, "schema", SCHEMA),
    ) {
        return Err(V::problem(BAD_PLAN));
    }
    Ok(())
}

// Reuse verifies the parsed index but returns the exact original bytes.
// Only the assembly path invokes the wire encoder.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==module_bytes::<V,P>(args@,reuse)))]
fn module_request<V: ModuleValue + for<'a> PlanEntries<'a>, P: IndexFile<Fault = V::Fault>>(
    args: &[P],
    reuse: bool,
) -> DirectoryResult<V, Vec<u8>> {
    if args.len() != 2 {
        return Err(V::problem(if reuse { REUSE_USAGE } else { ASSEMBLE_USAGE }));
    }
    let plan = V::parse(&args[0].read()?)?;
    check_layout(&plan)?;
    let bytes = args[1].read()?;
    let data = V::parse(&bytes)?;
    if reuse {
        validate_index(&plan, &data)?;
        Ok(bytes)
    } else {
        assemble_index(&plan, &data)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|bytes:Vec<u8>| #[trigger] write.requires((bytes,)),
    ensures match result{
        Err(e)=>out==Err(e),
        Ok(bytes)=>write.ensures((bytes,),out),
    },
))]
fn write_index<E, W: FnOnce(Vec<u8>) -> Result<(), E>>(
    result: Result<Vec<u8>, E>,
    write: W,
) -> Result<(), E> {
    write(result?)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Wire:Sized {
    type Fault;
    spec fn compact(&self)->Result<String,Self::Fault>;
    spec fn utf16(c:char)->Seq<u16>;
    spec fn escape(w:u16)->Result<Seq<char>,Self::Fault>;
    fn serialize(&self)->(out:Result<String,Self::Fault>) ensures out==self.compact();
    fn reserve(text:&String)->(s:String) ensures s@==Seq::<char>::empty();
    fn units(c:char)->(pair:([u16;2],usize)) ensures pair.1<=2, pair.0@.take(pair.1 as int)==Self::utf16(c);
    fn write_word(dest:&mut String,w:u16)->(out:Result<(),Self::Fault>)
        ensures match Self::escape(w){
            Err(e)=>out==Err(e),
            Ok(chars)=>out==Ok(()) && final(dest)@==old(dest)@+chars,
        };
}
trait Chars<'a>:Wire{
    type Iter;
    spec fn left(it:&Self::Iter)->Seq<char>;
    fn chars(s:&'a str)->(it:Self::Iter) ensures Self::left(&it)==s@;
    fn pull(it:&mut Self::Iter)->(out:Option<char>)
        ensures match out {
            None=>Self::left(old(it)).len()==0,
            Some(c)=>Self::left(old(it)).len()>0 && c==Self::left(old(it))[0] &&
                Self::left(final(it))==Self::left(old(it)).drop_first()
        };
}

spec fn escaped_units<V:Wire>(words:Seq<u16>,s:Seq<char>)->Result<Seq<char>,V::Fault>
    decreases words.len()
{
    if words.len()==0{Ok(s)}
    else{match V::escape(words[0]){
        Err(e)=>Err(e),
        Ok(piece)=>escaped_units::<V>(words.drop_first(),s+piece),
    }}
}

spec fn escaped_scalars<V:Wire>(chars:Seq<char>,s:Seq<char>)->Result<Seq<char>,V::Fault>
    decreases chars.len()
{
    if chars.len()==0{Ok(s)}
    else if (chars[0] as u32)<127{escaped_scalars::<V>(chars.drop_first(),s.push(chars[0]))}
    else{match escaped_units::<V>(V::utf16(chars[0]),s){
        Err(e)=>Err(e),
        Ok(after)=>escaped_scalars::<V>(chars.drop_first(),after)
    }}
}

spec fn encoded_json<V:Wire>(value:&V)->Result<Seq<char>,V::Fault>{
    match value.compact(){
        Err(e)=>Err(e),
        Ok(s)=>escaped_scalars::<V>(s@,Seq::empty()),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Wire: Sized {
    type Fault;
    fn serialize(&self) -> Result<String, Self::Fault>;
    fn reserve(text: &String) -> String;
    fn units(c: char) -> ([u16; 2], usize);
    fn write_word(dest: &mut String, w: u16) -> Result<(), Self::Fault>;
}
#[cfg(not(verus_keep_ghost))]
trait Chars<'a>: Wire {
    type Iter;
    fn chars(s: &'a str) -> Self::Iter;
    fn pull(it: &mut Self::Iter) -> Option<char>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    escaped_units::<V>(V::utf16(c),old(dest)@)==match out{Err(e)=>Err(e),Ok(())=>Ok(final(dest)@)},
))]
fn escape_character<V: Wire>(dest: &mut String, c: char) -> Result<(), V::Fault> {
    let (words, n) = V::units(c);
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(V::utf16(c).skip(0)==V::utf16(c));}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=n<=2,words@.take(n as int)==V::utf16(c),
            escaped_units::<V>(V::utf16(c).skip(i as int),dest@)==escaped_units::<V>(V::utf16(c),old(dest)@),
        decreases n-i,
    ))]
    while i < n {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(V::utf16(c).skip(i as int)[0]==words@[i as int]);
            assert(V::utf16(c).skip(i as int).drop_first()==V::utf16(c).skip(i+1));
        }
        V::write_word(dest, words[i])?;
        i += 1;
    }
    Ok(())
}

// Iterate the original compact string directly. Each scalar from U+007F upward contributes
// one or two escaped UTF-16 units, including DEL at the 0x7f boundary.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    encoded_json(value)==match out{Err(e)=>Err(e),Ok(text)=>Ok(text@)},
))]
fn encode_wire<V: for<'a> Chars<'a>>(value: &V) -> Result<String, V::Fault> {
    let serialized = value.serialize()?;
    let mut encoded = V::reserve(&serialized);
    let mut it = V::chars(serialized.as_str());
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant escaped_scalars::<V>(V::left(&it),encoded@)==encoded_json(value),
        decreases V::left(&it).len(),
    ))]
    loop {
        let Some(c) = V::pull(&mut it) else {
            return Ok(encoded);
        };
        if needs_ascii_escape(c as u32) {
            escape_character::<V>(&mut encoded, c)?;
        } else {
            encoded.push(c);
        }
    }
}

const REPORT_USAGE: &str = "usage: trureturing-compiler-publication report-index-digest INDEX";
const CODEC_FLAGS: [&str; 3] = ["-S", "-B", "-c"];
struct CodecOutput<T> {
    success: bool,
    stdout: Vec<u8>,
    status: T,
    stderr: Vec<u8>,
}

#[cfg(verus_keep_ghost)]
verus! {
trait ReportCodec:Sized{
    type Path;
    type Status;
    type Fault;
    spec fn call(&self,exe:Seq<char>,flags:Seq<&str>,program:Seq<char>,path:&Self::Path,remove:Seq<char>)->Result<CodecOutput<Self::Status>,Self::Fault>;
    spec fn usage_error(reason:Seq<char>)->Self::Fault;
    spec fn failed(status:&Self::Status,stderr:Seq<u8>)->Self::Fault;
    spec fn written(&self,canonical:Seq<u8>)->Result<(),Self::Fault>;
    fn invoke(&self,exe:&str,flags:&[&str],program:&str,path:&Self::Path,remove:&str)->(out:Result<CodecOutput<Self::Status>,Self::Fault>)
        ensures out==self.call(exe@,flags@,program@,path,remove@);
    fn usage(reason:&'static str)->(e:Self::Fault) ensures e==Self::usage_error(reason@);
    fn failure(status:&Self::Status,stderr:&[u8])->(e:Self::Fault) ensures e==Self::failed(status,stderr@);
    fn write_sha(&self,canonical:&[u8])->(out:Result<(),Self::Fault>) ensures out==self.written(canonical@);
}
spec fn report_result<C:ReportCodec>(codec:&C,args:Seq<C::Path>)->Result<(),C::Fault>{
    if args.len()!=1{Err(C::usage_error(REPORT_USAGE@))}
    else{match codec.call("python3"@,CODEC_FLAGS@,REPORT_PROGRAM@,&args[0],"PYTHONPATH"@){
        Err(e)=>Err(e),
        Ok(r)=>if !r.success || r.stdout@.len()==0{Err(C::failed(&r.status,r.stderr@))}
        else{codec.written(r.stdout@)},
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait ReportCodec: Sized {
    type Path;
    type Status;
    type Fault;
    fn invoke(
        &self,
        exe: &str,
        flags: &[&str],
        program: &str,
        path: &Self::Path,
        remove: &str,
    ) -> Result<CodecOutput<Self::Status>, Self::Fault>;
    fn usage(reason: &'static str) -> Self::Fault;
    fn failure(status: &Self::Status, stderr: &[u8]) -> Self::Fault;
    fn write_sha(&self, canonical: &[u8]) -> Result<(), Self::Fault>;
}

// Report-only compatibility keeps the existing external codec. The compiler
// publication path uses the Rust encoder above.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==report_result(codec,args@)))]
fn write_report_index_digest<C: ReportCodec>(codec: &C, args: &[C::Path]) -> Result<(), C::Fault> {
    if args.len() != 1 {
        return Err(C::usage(REPORT_USAGE));
    }
    let reply = codec.invoke(
        "python3",
        &CODEC_FLAGS,
        report_wire_reader(),
        &args[0],
        "PYTHONPATH",
    )?;
    let Some(canonical) = report_wire_bytes(reply.success, &reply.stdout) else {
        return Err(C::failure(&reply.status, &reply.stderr));
    };
    codec.write_sha(canonical)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    pub(crate) use super::{matches_plan, truthy};
    use super::*;
    use crate::module_promotion::runtime::Scratch;
    use crate::release_catalog::runtime::Catalog;
    use crate::sparse_manifest::runtime::decode;
    use serde_json::{Map, Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::fs::{File, OpenOptions};
    use std::io::{self, Read, Write};
    use std::path::Path;
    use std::process::{Command, ExitCode};

    pub(crate) use super::staged_index;

    #[test]
    fn wire_json_preserves_utf16_escape_order_and_hash_input() {
        let value =
            json!({"z":{"𐀀":2,"b":"é😀","\u{e000}":1,"a":"\n\t\0\u{7f}"},"a":[true,null,u64::MAX]});
        let expected = r#"{"a":[true,null,18446744073709551615],"z":{"a":"\n\t\u0000\u007f","b":"\u00e9\ud83d\ude00","\ue000":1,"\ud800\udc00":2}}"#;
        assert_eq!(wire_json(&value).unwrap(), expected);
        assert_eq!(
            fingerprint(&value).unwrap(),
            format!("{:x}", Sha256::digest(expected))
        );
        let edges = json!("~\u{7f}\u{80}\u{ffff}\u{10000}\u{10ffff}");
        assert_eq!(
            wire_json(&edges).unwrap(),
            r#""~\u007f\u0080\uffff\ud800\udc00\udbff\udfff""#
        );
    }

    #[test]
    fn report_command_never_hashes_empty_or_failed_codec_output() {
        use std::cell::RefCell;
        struct Mock {
            case: &'static str,
            calls: RefCell<Vec<&'static str>>,
        }
        impl ReportCodec for Mock {
            type Path = &'static str;
            type Status = i32;
            type Fault = String;
            fn invoke(
                &self,
                exe: &str,
                flags: &[&str],
                program: &str,
                path: &&'static str,
                remove: &str,
            ) -> std::result::Result<CodecOutput<i32>, String> {
                assert_eq!(exe, "python3");
                assert_eq!(flags, ["-S", "-B", "-c"]);
                assert_eq!(program, REPORT_PROGRAM);
                assert_eq!(*path, "input path");
                assert_eq!(remove, "PYTHONPATH");
                self.calls.borrow_mut().push("codec");
                if self.case == "transport" {
                    return Err("spawn failed".into());
                }
                Ok(CodecOutput {
                    success: self.case != "failed",
                    status: if self.case == "failed" { 9 } else { 0 },
                    stdout: if self.case == "empty" {
                        vec![]
                    } else {
                        b"[1]\n".to_vec()
                    },
                    stderr: b"diagnostic\n".to_vec(),
                })
            }
            fn usage(reason: &'static str) -> String {
                reason.into()
            }
            fn failure(status: &i32, stderr: &[u8]) -> String {
                assert_eq!(stderr, b"diagnostic\n");
                format!("codec {status}")
            }
            fn write_sha(&self, canonical: &[u8]) -> std::result::Result<(), String> {
                assert_eq!(canonical, b"[1]\n");
                self.calls.borrow_mut().push("write");
                if self.case == "write" {
                    Err("broken pipe".into())
                } else {
                    Ok(())
                }
            }
        }
        let usage = "usage: trureturing-compiler-publication report-index-digest INDEX";
        for (case, calls, error) in [
            ("short", "", usage),
            ("extra", "", usage),
            ("transport", "codec", "spawn failed"),
            ("empty", "codec", "codec 0"),
            ("failed", "codec", "codec 9"),
            ("write", "codec write", "broken pipe"),
            ("ok", "codec write", ""),
        ] {
            let mock = Mock {
                case,
                calls: RefCell::new(vec![]),
            };
            let args: &[&str] = match case {
                "short" => &[],
                "extra" => &["one", "two"],
                _ => &["input path"],
            };
            let result = write_report_index_digest(&mock, args);
            assert_eq!(mock.calls.into_inner().join(" "), calls, "{case}");
            if error.is_empty() {
                result.unwrap();
            } else {
                assert_eq!(result.unwrap_err(), error, "{case}");
            }
        }
    }

    #[test]
    fn assembled_index_prefers_matching_inheritance_and_keeps_original_fields() {
        let fp = format!(
            "{:x}",
            Sha256::digest(br#"[["lean-module-shards-v1","compiler"],"m",[["A","key"]]]"#)
        );
        let shard = json!({"members":["A"],"fingerprint":fp,"assembly":"id"});
        let mut inherited = shard.clone();
        inherited["asset"] = json!("old");
        let mut fresh = shard.clone();
        fresh["asset"] = json!("new");
        let version = format!("lean-modules-{}", "a".repeat(40));
        let mut plan = json!({"source":"a".repeat(40),"version":version,"schema":SCHEMA,"mathlib":"m","kind":"compiler",
            "compiler_version":"cv","combined_report_version":null,"targets":{"A":{"shard":"s","key":"key"}},
            "compiler_dag":{"coherent":true,"environment":"env"},"extra":"skip","shards":{"s":shard},"inherited":{"s":inherited}});
        let partials = json!({"s":fresh,"unplanned":{"asset":"excluded"}});
        let expected = json!({"source":"a".repeat(40),"version":version,"schema":SCHEMA,"mathlib":"m","kind":"compiler",
            "targets":{"A":{"shard":"s","key":"key"}},"compiler_version":"cv","combined_report_version":null,
            "shards":{"s":inherited},"compiler_environment":"env","compiler_imports_verified":1});
        assert_eq!(
            assemble(&plan, &partials).unwrap(),
            serde_json::to_vec(&expected).unwrap()
        );
        plan["inherited"]["s"]["assembly"] = json!("changed");
        let actual: Value = serde_json::from_slice(&assemble(&plan, &partials).unwrap()).unwrap();
        assert_eq!(actual["shards"]["s"], fresh);
        let mut wrong = partials.clone();
        wrong["s"]["fingerprint"] = json!("changed");
        plan["shards"]["t"] = json!({"members":["T"]});
        assert_eq!(
            assemble(&plan, &wrong).unwrap_err().to_string(),
            "2 planned shards unavailable, including s"
        );
        plan["historical_index"] = json!(true);
        plan["shards"] = Value::Null;
        assert_eq!(
            assemble(&plan, &Value::Null).unwrap_err().to_string(),
            "historical compiler index unavailable"
        );
        plan["historical_index"] = Value::Null;
        assert_eq!(
            assemble(&plan, &Value::Null).unwrap_err().to_string(),
            "invalid planned shards"
        );
        plan["shards"] = json!({});
        plan["inherited"] = Value::Null;
        assert_eq!(
            assemble(&plan, &Value::Null).unwrap_err().to_string(),
            "invalid inherited receipts"
        );
        plan["inherited"] = json!({});
        assert_eq!(
            assemble(&plan, &Value::Null).unwrap_err().to_string(),
            "invalid partial receipts"
        );
        assert_eq!(
            assemble(&plan, &json!({})).unwrap_err().to_string(),
            "staged module shards differ from indexed targets"
        );
        plan["targets"] = json!({});
        plan["kind"] = json!("report");
        let report: Value = serde_json::from_slice(&assemble(&plan, &json!({})).unwrap()).unwrap();
        assert!(report.get("compiler_environment").is_none());
        assert_eq!(report["compiler_imports_verified"], 1);
    }

    #[test]
    fn reuse_validates_before_writing_and_preserves_original_index_bytes() {
        use std::cell::Cell;
        struct Input(Vec<u8>, Cell<usize>);
        impl IndexFile for Input {
            type Fault = Box<dyn Error>;
            fn read(&self) -> Result<Vec<u8>> {
                self.1.set(self.1.get() + 1);
                if self.0.is_empty() {
                    Err("read failed".into())
                } else {
                    Ok(self.0.clone())
                }
            }
        }
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}");
        let plan = json!({"schema":SCHEMA,"source":source,"version":tag,"kind":"compiler","mathlib":"m","targets":{},"shards":{},"inherited":{}});
        let mut index = plan.clone();
        index.as_object_mut().unwrap().remove("inherited");
        let bytes = format!("  {}\n", serde_json::to_string_pretty(&index).unwrap()).into_bytes();
        for (case, reuse, reads, error) in [
            ("usage", true, 0, "usage: reuse-module-index PLAN INDEX"),
            (
                "usage",
                false,
                0,
                "usage: assemble-module-index PLAN PARTIALS",
            ),
            ("missing", true, 0, "read failed"),
            ("version", true, 0, "missing or invalid version"),
            ("source", true, 0, "missing or invalid source"),
            (
                "wrong-tag",
                true,
                0,
                "invalid staged publication plan identity",
            ),
            (
                "wrong-kind",
                false,
                0,
                "invalid staged publication plan identity",
            ),
            (
                "schema",
                false,
                0,
                "invalid staged publication plan identity",
            ),
            (
                "report",
                false,
                0,
                "invalid staged publication plan identity",
            ),
            (
                "report-legacy",
                true,
                0,
                "invalid staged publication plan identity",
            ),
            ("incomplete", true, 1, "read failed"),
            ("malformed", true, 1, "expected value at line 1 column 1"),
            (
                "mismatch",
                true,
                1,
                "staged module index differs from publication plan",
            ),
            ("short-write", true, 1, "disk full"),
            ("reuse", true, 1, ""),
            ("assemble", false, 1, ""),
        ] {
            let mut p = plan.clone();
            let mut payload = if reuse { bytes.clone() } else { b"{}".to_vec() };
            match case {
                "version" => p["version"] = Value::Null,
                "source" => p["source"] = Value::Null,
                "wrong-tag" => p["source"] = json!("b".repeat(40)),
                "wrong-kind" => p["kind"] = json!("unknown"),
                "schema" => p["schema"] = json!("other"),
                "report" => p["kind"] = json!("report"),
                "report-legacy" => {
                    p["kind"] = json!("report");
                    p["version"] = json!(format!("{tag}-report"));
                    p["historical_index"] = json!(true);
                }
                "incomplete" => payload.clear(),
                "malformed" => payload = b"x".to_vec(),
                "mismatch" => p["mathlib"] = json!("changed"),
                _ => {}
            }
            let data = if case == "missing" {
                vec![]
            } else {
                serde_json::to_vec(&p).unwrap()
            };
            let args = [Input(data, Cell::new(0)), Input(payload, Cell::new(0))];
            let mut written = None;
            let mut diagnostic = None;
            let result =
                module_request::<Value, _>(if case == "usage" { &args[..1] } else { &args }, reuse);
            let code = finish(
                write_index(result, |data| {
                    written = Some(data);
                    if case == "short-write" {
                        return Err("disk full".into());
                    }
                    Ok(())
                }),
                |e| diagnostic = Some(e.to_string()),
            );
            assert_eq!(code, u8::from(!error.is_empty()), "{case}");
            assert_eq!(diagnostic.as_deref().unwrap_or(""), error, "{case}");
            assert_eq!(args[0].1.get(), usize::from(case != "usage"), "{case}");
            assert_eq!(args[1].1.get(), reads, "{case}");
            match case {
                "short-write" | "reuse" => assert_eq!(written.as_deref().unwrap(), &bytes),
                "assemble" => assert_eq!(written.unwrap(), serde_json::to_vec(&index).unwrap()),
                _ => assert!(written.is_none(), "{case}"),
            }
        }
    }

    #[test]
    fn group_validation_keeps_historical_addresses_and_checks_imports_last() {
        let plan = json!({"schema":SCHEMA,"source":"s","version":"v","mathlib":"m","kind":"compiler","compiler_dag":{"coherent":true},
        "targets":{"A":{"key":"a","shard":"01"},"B":{"key":"b","shard":"02"}}});
        let mut index = plan.clone();
        index["targets"]["A"]["shard"] = json!("split");
        index["targets"]["B"]["shard"] = json!("split");
        index["compiler_imports_verified"] = json!(true);
        let typed = format!(
            "{:x}",
            Sha256::digest(br#"[["lean-module-shards-v1","compiler"],"m",[["A","a"],["B","b"]]]"#)
        );
        let legacy = format!(
            "{:x}",
            Sha256::digest(br#"["lean-module-shards-v1","m",[["A","a"],["B","b"]]]"#)
        );
        index["shards"] = json!({"split":{"members":["A","B"],"fingerprint":typed}});
        check_plan(&plan, &index).unwrap();
        for flag in [json!(1), json!(1.0), json!(true)] {
            index["compiler_imports_verified"] = flag;
            check_plan(&plan, &index).unwrap();
        }
        for flag in [json!("1"), json!(2), json!(false), Value::Null] {
            index["compiler_imports_verified"] = flag;
            assert_eq!(
                check_plan(&plan, &index).unwrap_err().to_string(),
                "existing immutable compiler index has no verified import selection"
            );
        }
        for case in [
            "no-map",
            "empty",
            "extra",
            "names",
            "fingerprint",
            "new-key",
        ] {
            let mut bad = index.clone();
            let mut original = plan.clone();
            match case {
                "no-map" => bad["shards"] = Value::Null,
                "empty" => bad["shards"] = json!({}),
                "extra" => bad["shards"]["x"] = json!({}),
                "names" => bad["shards"]["split"]["members"] = json!(["B", "A"]),
                "fingerprint" => bad["shards"]["split"]["fingerprint"] = json!(legacy),
                "new-key" => {
                    original["targets"]["B"]["key"] = json!("changed");
                    bad["targets"]["B"]["key"] = json!("changed");
                }
                _ => unreachable!(),
            }
            assert_eq!(
                check_plan(&original, &bad).unwrap_err().to_string(),
                "staged module shards differ from indexed targets",
                "{case}"
            );
        }
        let mut historical = plan;
        historical["compiler_dag"]["coherent"] = json!(false);
        check_plan(&historical, &index).unwrap();
        historical["historical_index"] = json!(true);
        index.as_object_mut().unwrap().remove("kind");
        assert_eq!(
            check_plan(&historical, &index).unwrap_err().to_string(),
            "staged module shards differ from indexed targets"
        );
        index["shards"]["split"]["fingerprint"] = json!(legacy);
        check_plan(&historical, &index).unwrap();
    }

    #[test]
    fn planned_targets_allow_only_the_physical_shard_to_change() {
        let original = json!({"kind":"compiler","schema":SCHEMA,"source":"s","version":"v","mathlib":"m","targets":{
            "A":{"shard":"x","key":"first","deps":[]},
            "B":{"shard":"y","key":2,"deps":["A"]},
            "C":{"shard":"x","key":"third","deps":[]}}});
        let mut split = original.clone();
        split["targets"]["A"]["shard"] = json!("z");
        split["targets"]["B"]["shard"] = json!("z");
        let groups = collect_targets(&original, &split).unwrap();
        assert_eq!(
            json!(groups),
            json!({"x":[["C","third"]],"z":[["A","first"],["B",2]]})
        );
        let mut historical = original.clone();
        historical["historical_index"] = json!(true);
        let mut old = split.clone();
        old.as_object_mut().unwrap().remove("kind");
        assert_eq!(collect_targets(&historical, &old).unwrap(), groups);

        let headers = "staged module index differs from publication plan";
        let version = "staged publication input version differs from plan";
        for (case, expected) in [
            ("index", "invalid indexed targets"),
            ("plan", "invalid planned targets"),
            ("kind", "staged module publication kind differs from plan"),
            ("compiler", version),
            ("combined", version),
            ("null", headers),
            ("source", headers),
            ("subset", headers),
            ("object", "invalid indexed target"),
            ("missing-group", "missing or invalid shard"),
            ("bad-plan", "missing or invalid shard"),
            (
                "deps",
                "staged module inputs differ from publication plan: B",
            ),
            (
                "key",
                "staged module inputs differ from publication plan: A",
            ),
            ("null-key", "missing target key"),
        ] {
            let (mut p, mut i) = (original.clone(), split.clone());
            match case {
                "index" => {
                    i["targets"] = Value::Null;
                    p["targets"] = Value::Null;
                }
                "plan" => {
                    p["targets"] = Value::Null;
                    i["kind"] = Value::Null;
                }
                "kind" => {
                    i["kind"] = Value::Null;
                    i["compiler_version"] = json!("bad");
                }
                "compiler" => {
                    i["compiler_version"] = json!("bad");
                    i["mathlib"] = Value::Null;
                }
                "combined" => i["combined_report_version"] = json!(42),
                "null" => {
                    p["schema"] = Value::Null;
                    i["schema"] = Value::Null;
                }
                "source" => i["source"] = json!("other"),
                "subset" => {
                    i["targets"].as_object_mut().unwrap().remove("A");
                }
                "object" => {
                    i["targets"]["A"] = json!([]);
                    p["targets"]["A"] = Value::Null;
                }
                "missing-group" => i["targets"]["A"]["shard"] = Value::Null,
                "bad-plan" => p["targets"]["A"]["shard"] = json!(9),
                "deps" => i["targets"]["B"]["deps"] = json!([]),
                "key" => {
                    i["targets"]["A"]["key"] = json!("changed");
                    i["targets"]["B"] = Value::Null;
                }
                "null-key" => {
                    p["targets"]["A"]["key"] = Value::Null;
                    i["targets"]["A"]["key"] = Value::Null;
                }
                _ => unreachable!(),
            }
            assert_eq!(
                check_plan(&p, &i).unwrap_err().to_string(),
                expected,
                "{case}"
            );
        }
    }

    #[test]
    fn staged_observer_retains_only_stable_catalogs_and_stops_before_mutating_on_error() {
        let mut saved = Stored::<Value>::new();
        let mut transient = Map::new();
        let release = |tag: &str, pre: Value, id: u64| {
            json!({"tag_name":tag,"draft":false,"prerelease":pre,
            "assets":[{"name":"same","id":0},{"name":"same","id":id}]})
        };
        for (tag, flag, id) in [
            ("preview", json!(true), 1),
            ("preview", json!(1), 2),
            ("preview", json!("false"), 3),
            ("preview", json!([false]), 4),
            ("preview", json!({"x":0}), 5),
        ] {
            let files = observe::<Value, _>(&mut saved, &mut transient, tag, |requested| {
                assert_eq!(requested, tag);
                Ok(release(tag, flag, id))
            })
            .unwrap();
            assert_eq!(files.len(), 1);
            assert_eq!(files["same"]["id"], id);
            assert_eq!(transient["same"]["id"], id);
            assert!(saved.is_empty());
        }
        let before = transient.clone();
        for (tag, flag) in [
            ("sealed", json!(false)),
            ("empty", Value::Null),
            ("zero", json!(0)),
            ("str", json!("")),
            ("array", json!([])),
            ("map", json!({})),
        ] {
            let first = observe::<Value, _>(&mut saved, &mut transient, tag, |_| {
                Ok(release(tag, flag, 9))
            })
            .unwrap();
            assert_eq!(first["same"]["id"], 9);
            let again = observe::<Value, _>(&mut saved, &mut transient, tag, |_| {
                panic!("unexpected repeat lookup")
            })
            .unwrap();
            assert_eq!(again["same"]["id"], 9);
            assert_eq!(transient, before);
        }
        assert!(
            observe::<Value, _>(&mut saved, &mut transient, "missing", |_| Ok(Value::Null))
                .unwrap()
                .is_empty()
        );
        assert!(
            observe::<Value, _>(&mut saved, &mut transient, "missing", |_| panic!(
                "repeat missing release"
            ))
            .unwrap()
            .is_empty()
        );
        let prior = saved.clone();
        for (fault, diagnostic) in [
            (None, "release timeout"),
            (
                Some(json!({"tag_name":"other","draft":false})),
                "unexpected module Release: bad",
            ),
            (
                Some(json!({"tag_name":"bad","draft":0})),
                "unexpected module Release: bad",
            ),
            (
                Some(json!({"tag_name":"bad","draft":true})),
                "unexpected module Release: bad",
            ),
            (
                Some(json!({"tag_name":"bad"})),
                "unexpected module Release: bad",
            ),
            (
                Some(json!({"tag_name":"bad","draft":false})),
                "invalid module Release assets",
            ),
            (
                Some(
                    json!({"tag_name":"bad","draft":false,"prerelease":true,"assets":[{"name":"present"},{"name":1}]}),
                ),
                "missing or invalid name",
            ),
        ] {
            let result = observe::<Value, _>(&mut saved, &mut transient, "bad", |_| {
                fault.ok_or_else(|| "release timeout".into())
            });
            assert_eq!(result.unwrap_err().to_string(), diagnostic);
            assert_eq!(saved, prior);
            assert_eq!(transient, before);
        }
        let sealed = observe::<Value, _>(&mut saved, &mut transient, "preview", |tag| {
            Ok(release(tag, json!(false), 11))
        })
        .unwrap();
        assert_eq!(sealed["same"]["id"], 11);
        assert_eq!(transient, before);
        assert_eq!(saved["preview"]["same"]["id"], 11);
    }

    #[test]
    fn optional_module_get_preserves_miss_status_and_file_errors() {
        use std::cell::RefCell;
        let bytes = vec![1, 2];
        for (bound, case, expected, events) in [
            (true, "hit", Ok(Some(bytes.clone())), "sdk meta read"),
            (false, "hit", Ok(Some(bytes.clone())), "process meta read"),
            (true, "unavailable", Ok(None), "sdk"),
            (false, "unavailable", Err("deadline"), "process"),
            (false, "miss", Ok(None), "process"),
            (false, "failed", Err("exit status: 1"), "process diagnostic"),
            (false, "signal", Err("signal: 9"), "process diagnostic"),
            (true, "link", Ok(None), "sdk meta"),
            (false, "link", Ok(None), "process meta"),
            (true, "metadata-error", Err("no file"), "sdk meta"),
            (false, "metadata-error", Err("no file"), "process meta"),
            (true, "read-error", Err("truncated"), "sdk meta read"),
            (false, "read-error", Err("truncated"), "process meta read"),
        ] {
            let log = RefCell::new(vec![]);
            let observed = cache_file(
                bound,
                || {
                    log.borrow_mut().push("sdk");
                    if case == "unavailable" {
                        Err("transport")
                    } else {
                        Ok(())
                    }
                },
                || {
                    log.borrow_mut().push("process");
                    match case {
                        "unavailable" => Err("deadline"),
                        "miss" => Ok((Some(4), "miss")),
                        "failed" => Ok((Some(1), "exit status: 1")),
                        "signal" => Ok((None, "signal: 9")),
                        _ => Ok((Some(0), "success")),
                    }
                },
                |status| {
                    log.borrow_mut().push("diagnostic");
                    status
                },
                || {
                    log.borrow_mut().push("meta");
                    if case == "metadata-error" {
                        Err("no file")
                    } else {
                        Ok(case != "link")
                    }
                },
                || {
                    log.borrow_mut().push("read");
                    if case == "read-error" {
                        Err("truncated")
                    } else {
                        Ok(bytes.clone())
                    }
                },
            );
            assert_eq!(observed, expected, "{bound} {case}");
            assert_eq!(log.into_inner().join(" "), events, "{bound} {case}");
        }
        let capped = capped_index(
            |cap| {
                assert_eq!(cap, 134217729);
                Ok(vec![0; cap as usize])
            },
            || "too large",
        );
        assert_eq!(capped.unwrap_err(), "too large");
        assert_eq!(
            capped_index(|_| Err("read"), || "limit").unwrap_err(),
            "read"
        );
    }

    #[test]
    fn index_cache_can_fall_back_only_before_decoding_verified_bytes() {
        use std::cell::RefCell;
        struct Store {
            case: &'static str,
            log: RefCell<Vec<&'static str>>,
            tag: String,
            sha: String,
        }
        impl IndexSource for Store {
            type Data = Value;
            type Fault = Box<dyn Error>;
            fn size(asset: &Value) -> Option<u64> {
                Observer::size(asset)
            }
            fn enabled(&self) -> bool {
                self.case != "off"
            }
            fn index_key(tag: &str) -> String {
                Observer::index_key(tag)
            }
            fn cached(&self, key: &str, sha: &str) -> Result<Option<Vec<u8>>> {
                assert_eq!(key, format!("lean-module-index-{}", "a".repeat(40)));
                assert_eq!(sha, self.sha);
                self.log.borrow_mut().push("cache");
                Ok(match self.case {
                    "cache-error" => return Err("deadline".into()),
                    "malformed" => Some(b"xx".to_vec()),
                    "hit" | "wrong-length" => Some(b"{}".to_vec()),
                    "short" => Some(b"{".to_vec()),
                    "wrong-sha" => Some(b"[]".to_vec()),
                    _ => None,
                })
            }
            fn download(&self, tag: &str, asset: &Value) -> Result<Vec<u8>> {
                self.log.borrow_mut().push("release");
                assert_eq!(tag, self.tag);
                assert_eq!(asset["id"], 8);
                match self.case {
                    "download-error" => Err("transport".into()),
                    "damaged" => Ok(b"[]".to_vec()),
                    _ => Ok(b"{}".to_vec()),
                }
            }
            fn checksum(bytes: &[u8]) -> String {
                Observer::checksum(bytes)
            }
            fn decode(bytes: &[u8]) -> Result<Value> {
                Observer::decode(bytes)
            }
            fn invalid(reason: &'static str) -> Self::Fault {
                reason.into()
            }
        }
        let mismatch = "Release asset readback differs from metadata";
        for (case, expected, calls) in [
            ("invalid", "invalid index size", ""),
            ("off", "", "release"),
            ("hit", "", "cache"),
            ("evicted", "", "cache release"),
            ("cache-error", "", "cache warn release"),
            ("wrong-sha", "", "cache release"),
            ("short", "", "cache release"),
            ("wrong-length", mismatch, "cache release"),
            ("damaged", mismatch, "cache release"),
            ("download-error", "transport", "cache release"),
            ("malformed", "expected value at line 1 column 1", "cache"),
        ] {
            let mut asset = json!({"size":2,"id":8});
            if case == "invalid" {
                asset["size"] = json!("2");
            }
            if case == "wrong-length" {
                asset["size"] = json!(3);
            }
            let raw = if case == "malformed" { b"xx" } else { b"{}" };
            let io = Store {
                case,
                log: RefCell::new(vec![]),
                tag: format!("lean-modules-{}", "a".repeat(40)),
                sha: format!("{:x}", Sha256::digest(raw)),
            };
            let result = read_asset(&io, &io.tag, &asset, &io.sha, |key, err| {
                assert_eq!(key, format!("lean-module-index-{}", "a".repeat(40)));
                assert_eq!(err.to_string(), "deadline");
                io.log.borrow_mut().push("warn");
            });
            assert_eq!(io.log.into_inner().join(" "), calls, "{case}");
            if expected.is_empty() {
                assert_eq!(result.unwrap(), json!({}), "{case}");
            } else {
                assert_eq!(result.unwrap_err().to_string(), expected, "{case}");
            }
        }
    }

    #[cfg(test)]
    mod shard_tests {
        use super::*;

        #[derive(Default, Clone)]
        struct CatalogProbe {
            trace: std::rc::Rc<std::cell::RefCell<Vec<String>>>,
            index: Value,
            fault: &'static str,
            snapshots: Vec<Value>,
            seen: Vec<String>,
        }
        impl IndexRead for CatalogProbe {
            type Row = Value;
            type Error = Box<dyn Error>;
            type Files = Value;
            fn files<'a>(&'a mut self, tag: &str) -> Result<&'a Value> {
                self.trace.borrow_mut().push("catalog".into());
                let n = self.seen.len();
                self.seen.push(tag.to_owned());
                let snapshot = &self.snapshots[n];
                if snapshot.is_null() {
                    return Err("catalog deadline".into());
                }
                Ok(snapshot)
            }
            fn get<'a>(files: &'a Value, name: &str) -> Option<&'a Value> {
                files.get(name)
            }
            fn read(&self, tag: &str, file: &Value, digest: &str) -> Result<Value> {
                assert_eq!(tag, self.index["version"]);
                assert_eq!(file["id"], 4);
                assert_eq!(digest, "f".repeat(64));
                self.trace.borrow_mut().push("read".into());
                Ok(self.index.clone())
            }
            fn enabled(&self) -> bool {
                !self.index.is_null()
            }
            fn write(&self, name: &str, value: &str) -> Result<()> {
                let (event, failure) = match name {
                    "candidate_sha256" => {
                        assert_eq!(value, "f".repeat(64));
                        ("digest", "candidate-output")
                    }
                    "published_sha256" => {
                        assert_eq!(value, "a".repeat(64));
                        ("published", "published-output")
                    }
                    "staged_complete" => (value, "output"),
                    other => panic!("unexpected output: {other}"),
                };
                self.trace.borrow_mut().push(event.into());
                if self.fault == failure {
                    return Err("append failed".into());
                }
                Ok(())
            }
            fn error(reason: &'static str) -> Self::Error {
                reason.into()
            }
            fn conflict(name: &str) -> Self::Error {
                Observer::conflict(name)
            }
            fn incomplete(_: &str) -> Self::Error {
                panic!("unexpected digest request")
            }
        }

        #[test]
        fn published_digest_requires_complete_traced_recovery_and_an_output() {
            let mut io = CatalogProbe::default();
            let digest = "a".repeat(64);
            let address = Some(digest.as_str());
            assert_eq!(finish_published(&io, 0, true, address).unwrap(), 0);
            io.index = json!({});
            for (code, traced, read) in [
                (0, false, address),
                (0, true, None),
                (1, true, address),
                (3, true, None),
            ] {
                assert_eq!(finish_published(&io, code, traced, read).unwrap(), code);
            }
            assert!(io.trace.borrow().is_empty());
            assert_eq!(finish_published(&io, 0, true, address).unwrap(), 0);
            io.fault = "published-output";
            let error = finish_published(&io, 0, true, address).unwrap_err();
            assert_eq!(error.to_string(), "append failed");
            assert_eq!(io.trace.borrow().as_slice(), ["published", "published"]);
        }

        impl<'a> StagedCommand<'a> for CatalogProbe {
            type Arg = (&'static str, Self, Value);
            fn flag(arg: &Self::Arg, name: &str) -> bool {
                arg.0 == name
            }
            fn open(root: &'a Self::Arg) -> Result<Self> {
                assert_eq!(root.0, "root");
                root.1.trace.borrow_mut().push("open".into());
                if root.1.fault == "start" {
                    return Err("observer unavailable".into());
                }
                Ok(root.1.clone())
            }
            fn load(path: &Self::Arg) -> Result<Value> {
                assert_eq!(path.0, "plan");
                path.1.trace.borrow_mut().push("plan".into());
                if path.1.fault == "plan" {
                    return Err("plan timeout".into());
                }
                Ok(path.2.clone())
            }
        }

        #[test]
        fn command_checks_the_original_plan_before_reporting_completion() {
            let source = "a".repeat(40);
            let tag = format!("lean-modules-{source}");
            let hash = "f".repeat(64);
            let meta = json!({(CANDIDATE):{"id":4,"size":32,"state":"uploaded","digest":hash}});
            let fingerprint = format!(
                "{:x}",
                Sha256::digest(br#"[["lean-module-shards-v1","compiler"],"m",[["A","k"]]]"#)
            );
            let base = json!({"schema":"lean-module-shards-v1","version":tag,"source":source,
                "kind":"compiler","targets":{"A":{"key":"k","shard":"original"}},"mathlib":"m","compiler_dag":{"coherent":true}});
            let mut index = base.clone();
            index["targets"]["A"]["shard"] = json!("split");
            index["compiler_imports_verified"] = json!(true);
            index["shards"] = json!({"split":{"members":["A"],"fingerprint":fingerprint,"version":tag,"asset":"s","bytes":7,"sha256":hash}});
            let shard = json!({"s":{"state":"uploaded","size":7,"digest":format!("sha256:{hash}")}});
            let usage = "usage: check-staged-compiler --repository ROOT --plan PLAN";
            for (case, expected, events) in [
                ("short", usage, ""),
                ("extra", usage, ""),
                ("first-flag", usage, ""),
                ("second-flag", usage, ""),
                ("start", "observer unavailable", "open"),
                ("plan", "plan timeout", "open plan"),
                ("kind", "expected a compiler publication plan", "open plan"),
                ("version", "missing or invalid version", "open plan"),
                ("absent", "", "open plan catalog false"),
                (
                    "candidate-output",
                    "append failed",
                    "open plan catalog catalog read digest",
                ),
                (
                    "plan-mismatch",
                    "staged module inputs differ from publication plan: A",
                    "open plan catalog catalog read digest",
                ),
                (
                    "imports",
                    "existing immutable compiler index has no verified import selection",
                    "open plan catalog catalog read digest",
                ),
                (
                    "conflict",
                    "compiler shard conflicts with the staged index: s",
                    "open plan catalog catalog read digest catalog catalog",
                ),
                (
                    "missing",
                    "",
                    "open plan catalog catalog read digest catalog catalog false",
                ),
                (
                    "output",
                    "append failed",
                    "open plan catalog catalog read digest catalog true",
                ),
                (
                    "complete",
                    "",
                    "open plan catalog catalog read digest catalog true",
                ),
            ] {
                let mut io = CatalogProbe {
                    snapshots: vec![meta.clone(), meta.clone(), shard.clone(), shard.clone()],
                    index: index.clone(),
                    fault: case,
                    ..Default::default()
                };
                let mut plan = base.clone();
                match case {
                    "kind" => {
                        plan["kind"] = json!("report");
                        plan["version"] = Value::Null;
                    }
                    "version" => plan["version"] = Value::Null,
                    "absent" => io.snapshots[0] = json!({}),
                    "plan-mismatch" => plan["targets"]["A"]["key"] = json!("changed"),
                    "imports" => io.index["compiler_imports_verified"] = json!(false),
                    "conflict" => io.snapshots[2] = json!({}),
                    "missing" => {
                        io.snapshots[2] = json!({});
                        io.snapshots[3] = json!({});
                    }
                    _ => {}
                }
                let trace = io.trace.clone();
                let mut args = vec![
                    ("--repository", CatalogProbe::default(), Value::Null),
                    ("root", io.clone(), Value::Null),
                    ("--plan", CatalogProbe::default(), Value::Null),
                    ("plan", io, plan),
                ];
                match case {
                    "short" => args.truncate(3),
                    "extra" => args.push(("extra", CatalogProbe::default(), Value::Null)),
                    "first-flag" => args[0].0 = "--repo",
                    "second-flag" => args[2].0 = "--file",
                    _ => {}
                }
                let mut errors = Vec::new();
                let code = finish(execute::<CatalogProbe>(&args), |e| {
                    errors.push(e.to_string())
                });
                assert_eq!(trace.borrow().join(" "), events, "{case}");
                assert_eq!(code, u8::from(!expected.is_empty()), "{case}");
                if expected.is_empty() {
                    assert!(errors.is_empty(), "{case}");
                } else {
                    assert_eq!(errors, [expected], "{case}");
                }
            }
        }

        #[test]
        fn recheck_only_unconfirmed_names_after_the_full_scan() {
            let a = format!("lean-modules-{}", "a".repeat(40));
            let b = format!("{a}-part-2");
            let c = format!("{a}-part-3");
            let hash = "b".repeat(64);
            let asset = json!({"state":"uploaded","size":7,"digest":format!("sha256:{hash}")});
            let shards = json!({
                "a":{"version":a,"asset":"one","bytes":7,"sha256":hash},
                "b":{"version":b,"asset":"two","bytes":7,"sha256":hash},
                "c":{"version":c,"asset":"three","bytes":7,"sha256":hash}
            });
            let conflict = "compiler shard conflicts with the staged index: one";
            let abc = vec![&a, &b, &c];
            for (case, calls, expected) in [
                ("empty", vec![], "complete"),
                ("all", abc.clone(), "complete"),
                ("invalid-version", vec![&a], "missing or invalid version"),
                ("bad-part", vec![&a], "invalid module cache release tag"),
                ("invalid-name", vec![&a], "missing or invalid asset"),
                ("initial-timeout", vec![&a, &b], "catalog deadline"),
                ("evicted", vec![&a, &b, &c, &a, &c], "incomplete"),
                ("missing", vec![&a, &b, &c, &a], "incomplete"),
                ("second-timeout", vec![&a, &b, &c, &a], "catalog deadline"),
                ("now-matches", vec![&a, &b, &c, &a], conflict),
                ("size", vec![&a, &b, &c, &a], conflict),
                ("state", vec![&a, &b, &c, &a], conflict),
                ("missing-sha", vec![&a, &b, &c, &a], conflict),
                ("bare-digest", vec![&a, &b, &c, &a], conflict),
                ("different-sha", vec![&a, &b, &c, &a], conflict),
                (
                    "second-conflict",
                    vec![&a, &b, &c, &a, &c],
                    "compiler shard conflicts with the staged index: three",
                ),
            ] {
                let mut plan = shards.clone();
                let mut files = vec![
                    json!({"one":asset}),
                    json!({"two":asset}),
                    json!({"three":asset}),
                    json!({"one":asset}),
                    json!({"three":asset}),
                ];
                match case {
                    "empty" => plan = json!({}),
                    "all" => {}
                    "invalid-version" => plan["b"]["version"] = json!(2),
                    "bad-part" => {
                        plan["b"]["version"] = json!(format!("{a}-part-1"));
                        plan["b"]["asset"] = Value::Null;
                    }
                    "invalid-name" => plan["b"]["asset"] = Value::Null,
                    "initial-timeout" => {
                        files[0] = json!({});
                        files[1] = Value::Null;
                    }
                    "missing" => {
                        files[0] = json!({});
                        files[3] = json!({"else":asset});
                    }
                    "evicted" | "second-conflict" => {
                        files[0]["one"]["size"] = json!(8);
                        files[2] = json!({});
                        files[3] = json!({});
                        if case == "evicted" {
                            files[4] = json!({});
                        }
                    }
                    "second-timeout" => {
                        files[0] = json!({});
                        files[3] = Value::Null;
                    }
                    "now-matches" => {
                        files[0] = json!({});
                        files[2] = json!({});
                    }
                    "size" => files[0]["one"]["size"] = json!("7"),
                    "state" => files[0]["one"]["state"] = json!("starter"),
                    "missing-sha" => plan["a"]["sha256"] = Value::Null,
                    "bare-digest" => files[0]["one"]["digest"] = json!(hash),
                    "different-sha" => {
                        files[0]["one"]["digest"] = json!(format!("sha256:{}", "c".repeat(64)))
                    }
                    _ => unreachable!(),
                }
                let mut io = CatalogProbe {
                    snapshots: files,
                    ..Default::default()
                };
                let result = confirm_shards(&mut io, plan.as_object().unwrap().values());
                assert_eq!(
                    io.seen,
                    calls.into_iter().cloned().collect::<Vec<_>>(),
                    "{case}"
                );
                match expected {
                    "complete" => assert!(result.unwrap(), "{case}"),
                    "incomplete" => assert!(!result.unwrap(), "{case}"),
                    error => assert_eq!(result.unwrap_err().to_string(), error, "{case}"),
                }
            }
        }
    }

    #[test]
    fn selected_index_must_survive_reobservation_before_digest_output() {
        use std::cell::RefCell;
        struct Probe {
            views: [Value; 2],
            calls: RefCell<Vec<String>>,
            index: Value,
            case: &'static str,
        }
        impl IndexRead for Probe {
            type Row = Value;
            type Files = Value;
            type Error = Box<dyn Error>;
            fn files<'a>(&'a mut self, tag: &str) -> Result<&'a Value> {
                let events = self.calls.get_mut();
                let pos = events.len();
                assert_eq!(tag, format!("lean-modules-{}", "a".repeat(40)));
                events.push("catalog".into());
                if self.case == "first-timeout" || self.case == "second-timeout" && pos == 1 {
                    return Err("catalog deadline".into());
                }
                Ok(&self.views[pos])
            }
            fn get<'a>(files: &'a Value, name: &str) -> Option<&'a Value> {
                files.get(name)
            }
            fn read(&self, tag: &str, row: &Value, sha: &str) -> Result<Value> {
                assert_eq!(tag, format!("lean-modules-{}", "a".repeat(40)));
                assert_eq!(sha, "b".repeat(64));
                assert_eq!(row["observation"], 2);
                self.calls.borrow_mut().push(format!("read {}", row["id"]));
                if self.case == "download" {
                    return Err("asset deadline".into());
                }
                Ok(self.index.clone())
            }
            fn enabled(&self) -> bool {
                self.case != "no-output"
            }
            fn write(&self, key: &str, sha: &str) -> Result<()> {
                assert_eq!(key, "candidate_sha256");
                assert_eq!(sha, "b".repeat(64));
                self.calls.borrow_mut().push("write".into());
                if self.case == "output-failure" {
                    return Err("append failed".into());
                }
                Ok(())
            }
            fn error(reason: &'static str) -> Self::Error {
                reason.into()
            }
            fn conflict(name: &str) -> Self::Error {
                panic!("unexpected shard conflict: {name}")
            }
            fn incomplete(name: &str) -> Self::Error {
                format!("incomplete Release asset: {name}").into()
            }
        }
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}");
        let hash = "b".repeat(64);
        let changed = "staged index asset changed during lookup";
        let identity = "module index identity differs from its version";
        for (case, expected, calls) in [
            ("unaddressed", "invalid staged module version", ""),
            ("overflow", "invalid staged module version", ""),
            ("first-timeout", "catalog deadline", "catalog"),
            ("absent", "none", "catalog"),
            ("second-timeout", "catalog deadline", "catalog catalog"),
            ("removed", changed, "catalog catalog"),
            ("changed-id", changed, "catalog catalog"),
            ("changed-size", changed, "catalog catalog"),
            ("changed-state", changed, "catalog catalog"),
            ("changed-digest", changed, "catalog catalog"),
            (
                "malformed",
                "incomplete Release asset: candidate-index.json",
                "catalog catalog",
            ),
            ("download", "asset deadline", "catalog catalog read 3"),
            ("wrong-source", identity, "catalog catalog read 3"),
            ("wrong-version", identity, "catalog catalog read 3"),
            ("wrong-schema", identity, "catalog catalog read 3"),
            ("wrong-kind", identity, "catalog catalog read 3"),
            ("null-kind", identity, "catalog catalog read 3"),
            (
                "output-failure",
                "append failed",
                "catalog catalog read 3 write",
            ),
            ("no-output", "index", "catalog catalog read 3"),
            ("legacy", "index", "catalog catalog read 3 write"),
            ("both", "index", "catalog catalog read 3 write"),
            ("public", "index", "catalog catalog read 4 write"),
        ] {
            let mut first = json!({(CANDIDATE):{"id":3,"state":"uploaded","size":9,"digest":hash},
                (INDEX):{"id":4,"state":"uploaded","size":9,"digest":hash}});
            let mut second = first.clone();
            second[CANDIDATE]["digest"] = json!(format!("sha256:{hash}"));
            second[CANDIDATE]["observation"] = json!(2);
            second[INDEX]["observation"] = json!(2);
            let mut request = tag.clone();
            let mut index = json!({"version":tag,"source":source,"schema":"lean-module-shards-v1","kind":"compiler"});
            match case {
                "unaddressed" => request = "bad".into(),
                "overflow" => request.push_str("-part-2"),
                "absent" => first = json!({}),
                "public" => first[CANDIDATE]["state"] = json!("starter"),
                "removed" => {
                    second.as_object_mut().unwrap().remove(CANDIDATE);
                }
                "changed-id" => second[CANDIDATE]["id"] = json!(4),
                "changed-size" => second[CANDIDATE]["size"] = json!(10),
                "changed-state" => second[CANDIDATE]["state"] = json!("starter"),
                "changed-digest" => second[CANDIDATE]["digest"] = json!("c".repeat(64)),
                "malformed" => second[CANDIDATE]["digest"] = json!("bad"),
                "wrong-source" => index["source"] = json!("c".repeat(40)),
                "wrong-version" => index["version"] = json!("other"),
                "wrong-schema" => index["schema"] = json!("other"),
                "wrong-kind" => index["kind"] = json!("report"),
                "null-kind" => index["kind"] = Value::Null,
                "legacy" => {
                    index.as_object_mut().unwrap().remove("kind");
                }
                _ => {}
            }
            let mut io = Probe {
                views: [first, second],
                calls: RefCell::new(Vec::new()),
                index: index.clone(),
                case,
            };
            let outcome = staged_index(&mut io, &request);
            assert_eq!(io.calls.into_inner().join(" "), calls, "{case}");
            match expected {
                "index" => assert_eq!(outcome.unwrap(), Some(index), "{case}"),
                "none" => assert!(outcome.unwrap().is_none(), "{case}"),
                error => assert_eq!(outcome.unwrap_err().to_string(), error, "{case}"),
            }
        }
    }

    #[test]
    fn staged_tags_allow_only_exact_compiler_sources_and_canonical_parts() {
        let sha = "a1".repeat(20);
        let tag = format!("lean-modules-{sha}");
        for suffix in [
            "",
            "-part-2",
            "-part-10",
            "-part-10000000",
            "-part-9999999999999999999999",
        ] {
            let owner = format!("{tag}{suffix}");
            assert_eq!(source_bytes(owner.as_bytes()), Some(sha.as_bytes()));
            assert!(shard_tag(&owner));
        }
        for suffix in [
            "-part-",
            "-part-1",
            "-part-0",
            "-part-01",
            "-part-a",
            "-part-１２",
            "-part-2x",
            "-report",
            "/",
        ] {
            let owner = format!("{tag}{suffix}");
            assert_eq!(source_bytes(owner.as_bytes()), Some(sha.as_bytes()));
            assert!(!shard_tag(&owner));
        }
        for bad in [
            tag[..52].to_owned(),
            tag.to_uppercase(),
            format!("lean-modules-{}é", "1".repeat(39)),
            format!("lean-modules-{}", "x".repeat(40)),
            format!("lean-modules-{sha}").replacen("lean", "leAn", 1),
        ] {
            assert_eq!(source_bytes(bad.as_bytes()), None);
            assert!(!shard_tag(&bad));
        }
    }

    #[test]
    fn release_digest_accepts_only_an_optional_single_prefix() {
        let sha = "ef23".repeat(16);
        for value in [sha.clone(), format!("sha256:{sha}")] {
            assert_eq!(digest(&json!({"digest":value})), Some(sha.as_str()));
        }
        for value in [
            json!(42),
            Value::Null,
            json!(sha.to_uppercase()),
            json!(format!("sha256:sha256:{sha}")),
            json!(format!("sha512:{sha}")),
            json!(sha[..63]),
            json!(format!("{sha}0")),
        ] {
            assert_eq!(digest(&json!({"digest":value})), None);
        }
        assert_eq!(digest(&json!({})), None);
    }

    #[test]
    fn cache_and_release_require_exact_bounded_index_bytes() {
        assert!(index_matches(1, 1, true));
        assert!(index_matches(MAX_INDEX, MAX_INDEX, true));
        assert!(!index_matches(0, 0, true));
        assert!(!index_matches(MAX_INDEX + 1, MAX_INDEX + 1, true));
        assert!(!index_matches(1, 2, true));
        assert!(!index_matches(2, 1, true));
        assert!(!index_matches(1, 1, false));
        assert!(!same_index_asset(1, 1, 1, 1, false, true));
        assert!(!same_index_asset(1, 1, MAX_INDEX + 1, MAX_INDEX + 1, true, true));
    }
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    // verus-boundary ea643e3c8c16f97cdf48d2b637d5f3e209ec20070c513371366009c8ab369ba7 Open the selected cache file and cap the OS read at the limit supplied by capped_index.
    fn bounded_read(path: &Path) -> Result<Vec<u8>> {
        capped_index(
            |limit| {
                let mut bytes = Vec::new();
                File::open(path)?.take(limit).read_to_end(&mut bytes)?;
                Ok(bytes)
            },
            || "generation index exceeds size limit".into(),
        )
    }

    // verus-boundary abf52addb4d387265bd7e1ac46edbff8635e0c2e436946c4a3335f5090c3f826 Supply the OS filename and regular-file length to read_plan and perform its capped file read, propagating allocation and I/O errors.
    fn bounded_plan(path: &Path) -> Result<Vec<u8>> {
        let file = File::open(path)?;
        let metadata = file.metadata()?;
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        read_plan(
            name,
            metadata.is_file().then_some(metadata.len()),
            |limit| {
                let mut bytes = Vec::new();
                bytes.try_reserve_exact(usize::try_from(limit)?)?;
                file.take(limit).read_to_end(&mut bytes)?;
                Ok(bytes)
            },
            || "invalid staged compiler plan size".into(),
        )
    }

    #[test]
    fn staged_compiler_plan_crosses_the_original_index_limit() {
        let scratch = Scratch::named(&env::temp_dir(), "staged-compiler-plan-boundary").unwrap();
        let path = scratch.0.join("module-plan.json");
        let file = File::create(&path).unwrap();
        file.set_len(MAX_INDEX + 1).unwrap();
        drop(file);
        assert_eq!(bounded_plan(&path).unwrap().len() as u64, MAX_INDEX + 1);
    }

    #[test]
    fn staged_compiler_plan_exact_limit_and_local_lf() {
        let release = "compiler-plan-v2.json";
        let local = "module-plan.json";
        let limit = 1_073_741_824;
        for name in [release, local] {
            for size in [131_762_649, MAX_INDEX + 1, limit] {
                assert!(staged_plan_size(name, Some(size), false));
            }
            assert!(!staged_plan_size(name, Some(limit + 1), false));
            assert!(!staged_plan_size(name, Some(limit + 2), true));
        }
        assert!(staged_plan_size(local, Some(limit + 1), true));
        assert!(!staged_plan_size(release, Some(limit + 1), true));
        for name in [
            "compiler-plan-v1.json", "compiler-plan-v2.json.bak", "candidate-index.json",
            "index.json", "publication-layout.json", "catalog.json",
        ] {
            assert!(staged_plan_size(name, Some(MAX_INDEX), false));
            assert!(!staged_plan_size(name, Some(MAX_INDEX + 1), true));
        }
        for (name, size) in [
            (release, None), (local, None), (local, Some(0)),
            (release, Some(limit + 1)), (local, Some(limit + 2)), (local, Some(u64::MAX)),
        ] {
            assert_eq!(read_plan(name, size, |_| panic!("unexpected read"), || "size"), Err("size"));
        }
        let interrupted = read_plan(local, Some(limit + 1), |cap| {
            assert_eq!(cap, limit + 2);
            Err("interrupted")
        }, || "size");
        assert_eq!(interrupted, Err("interrupted"));
        for changed in [b"{".to_vec(), b"{}\n".to_vec()] {
            assert_eq!(read_plan(local, Some(2), |_| Ok(changed), || "size"), Err("size"));
        }
        assert_eq!(read_plan(local, Some(3), |_| Ok(b"{}\n".to_vec()), || "size").unwrap(), b"{}\n");
    }

    pub(crate) struct Observer<'a> {
        root: &'a Path,
        github: Catalog<'a>,
        catalogs: BTreeMap<String, Map<String, Value>>,
        transient_catalog: Map<String, Value>,
    }

    impl<'a> Observer<'a> {
        // verus-boundary ff5cfbe7732a5d801bbf9dd320378d5704c153ab2f9dc09b412bb3481bfecfe2 Lend the original catalog deadline to the checkout reader without restarting the clock.
        pub(crate) fn deadline(&self) -> std::time::Instant {
            self.github.deadline()
        }

        // verus-boundary 578ccf8504449ddd48cb06eaaf83ab1f42b2db5a8e4dabd2b1c399fa4f591d91 Initialize the native catalog transport for the supplied root, with empty stable and transient maps.
        pub(crate) fn start(root: &'a Path) -> Result<Self> {
            Ok(Self {
                root,
                github: Catalog::start(root)?,
                catalogs: BTreeMap::new(),
                transient_catalog: Map::new(),
            })
        }

        // verus-boundary cac7130516a36c438edbced17ba64058d7fc35535dac7c6b99726dbb27cc673a Lend the two original catalog stores and the GitHub lookup operation to observe.
        pub(crate) fn catalog(&mut self, tag: &str) -> Result<&Map<String, Value>> {
            observe::<Value, _>(
                &mut self.catalogs,
                &mut self.transient_catalog,
                tag,
                |name| self.github.lookup(name),
            )
        }

        // verus-boundary 3a83c43b3cae7e16733eda1b51d94b1d2bbceaf4cf978583e5dbd28bca0d2849 Pass the observed Release metadata to read_asset and print a cache transport warning to standard error.
        pub(crate) fn index(&self, tag: &str, asset: &Value, digest: &str) -> Result<Value> {
            read_asset(self, tag, asset, digest, |key, error| {
                eprintln!("Actions cache get unavailable for {key}: {error}")
            })
        }
    }

    impl IndexSource for Observer<'_> {
        type Data = Value;
        type Fault = Box<dyn Error>;
        // verus-boundary 8664eeb861ae46b8aa58323a2091dcf9cbc47218a0ae45324f0b00dd4160b396 Observe an optional unsigned size in the advertised JSON metadata.
        fn size(asset: &Value) -> Option<u64> {
            asset["size"].as_u64()
        }
        // verus-boundary f568dd4ee09b19008c8e85fb2b579feb95fd65aee8af342cd71871b1aa3b1f47 Read the exact LEAN_MODULE_ACTIONS_CACHE environment switch.
        fn enabled(&self) -> bool {
            env::var_os("LEAN_MODULE_ACTIONS_CACHE").as_deref() == Some("1".as_ref())
        }
        // verus-boundary 217a92fbe4634f58f9b7d98ae0b789caa4224ae1ae9d3871febe55f9a3997c04 Format the original module index key from the Release tag using the standard string prefix operation.
        fn index_key(tag: &str) -> String {
            format!(
                "lean-module-index-{}",
                tag.trim_start_matches("lean-modules-")
            )
        }
        // verus-boundary 414b6e7b72abf06a8d7f8f61adb385174a6be0099a3803edc52d1de37e017b4c Create a scratch file path, bind cache_file to the SDK or original process with its deadline and byte streams, and expose file metadata and bounded reads.
        fn cached(&self, key: &str, digest: &str) -> Result<Option<Vec<u8>>> {
            let stage = Scratch::named(
                &env::temp_dir(),
                &format!("staged-{}", uuid::Uuid::new_v4()),
            )?;
            let path = stage.0.join("index.json");
            cache_file(
                option_env!("LEAN_CACHE_REPOSITORY").is_some(),
                || {
                    crate::module_promotion::checkpoint_sdk::runtime::module_get_until(
                        key,
                        digest,
                        &path,
                        self.github.deadline(),
                    )
                },
                || {
                    let output = crate::operation_budget::output_until(
                        Command::new("node")
                            .current_dir(self.root)
                            .args([
                                ".github/actions/lean-cache-shards/run.mjs",
                                "module-get",
                                key,
                                digest,
                            ])
                            .arg(&path),
                        self.github.deadline(),
                    )?;
                    io::stderr().write_all(&output.stdout)?;
                    io::stderr().write_all(&output.stderr)?;
                    Ok((output.status.code(), output.status))
                },
                |status| status.to_string().into(),
                || Ok(path.symlink_metadata()?.is_file()),
                || bounded_read(&path),
            )
        }
        // verus-boundary 227b06d283a18c62ce4f0f50c8adfb22b0f473e746a04add77d24212bffb6467 Request the selected Release asset from the existing catalog transport.
        fn download(&self, tag: &str, asset: &Value) -> Result<Vec<u8>> {
            self.github.download(tag, asset)
        }
        // verus-boundary 9804d0fbeda0864b540220d9f610d479e882c0cd97a2e1d079bf19b7aa075411 Encode the SHA-256 library result as lowercase hexadecimal.
        fn checksum(bytes: &[u8]) -> String {
            format!("{:x}", Sha256::digest(bytes))
        }
        // verus-boundary d44bb250998b164eb401d509e1494c904d72d54e01f861a1d04a876fd338d108 Pass verified bytes to the original strict JSON decoder.
        fn decode(bytes: &[u8]) -> Result<Value> {
            decode(bytes)
        }
        // verus-boundary 6e18ec1242dae1576deb591fc021a58a456642add82fadfe7fe5fb028bd6f22a Convert the supplied static diagnostic into a boxed error.
        fn invalid(reason: &'static str) -> Self::Fault {
            reason.into()
        }
    }

    impl PlanFields for Value {
        // verus-boundary 326383bb9decf1466ff345f1b3b19eb817a83771a7f6d737319830f4826269b6 Expose serde_json object membership without coercion.
        fn is_object(&self) -> bool {
            Value::is_object(self)
        }
        // verus-boundary 6cfebd5a84b06e3391acd8aa1b264878591a466509e733b03549c26bda87760b Compare the two validated native maps' key iterators in order.
        fn same_names(&self, other: &Self) -> bool {
            self.as_object()
                .unwrap()
                .keys()
                .eq(other.as_object().unwrap().keys())
        }
        // verus-boundary e34c87c90c04e03b62386291033b818748fb4a133ae9cc1593c73f972f80dfb7 Clone the supplied JSON object and set only its shard field to the given string.
        fn with_shard(&self, group: &str) -> Self {
            let mut input = self.as_object().unwrap().clone();
            input.insert("shard".into(), json!(group));
            Value::Object(input)
        }
        // verus-boundary 3f75a9c3b4ad11c0c7fedcb0ebcf08385ae9574dd4cc5a4f2ae7bdb6cd27f1bd Use structural serde_json equality for complete target rows.
        fn same_value(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary fa0868e7b9007949977d22f38de8d11a9bf0ac354fb385956e62cc8b08ff870f Format the missing string field diagnostic with the supplied field name.
        fn missing(key: &str) -> Self::Fault {
            format!("missing or invalid {key}").into()
        }
        // verus-boundary ca1bc9ecc115a507869871becf7056c395e30359c7680cbdd90bc6b829726122 Format the mismatched input diagnostic with the target name.
        fn different(name: &str) -> Self::Fault {
            format!("staged module inputs differ from publication plan: {name}").into()
        }
        // verus-boundary 5c7a4c05e87a505683bb42f6017bcf7030c0fe42d1da250f93c6b430cc025e9c Create the empty ordered map of borrowed group members.
        fn empty_groups<'a>() -> Groups<'a, Self> {
            BTreeMap::new()
        }
        // verus-boundary e2c60e357a12dfac6c1d59f47cc997924ae20fa09c463b9f5c89b39329f48dd7 Append the borrowed pair to the native per-group vector, creating an empty vector for a new key.
        fn add_member<'a>(m: &mut Groups<'a, Self>, group: &'a str, name: &'a str, key: &'a Self) {
            m.entry(group).or_default().push((name, key));
        }
    }
    impl<'a> PlanEntries<'a> for Value {
        type Cursor = serde_json::map::Iter<'a>;
        // verus-boundary 985ee3e0815a0d2d9365abb2eae6ea41024418f678a237428749cd15a9a5da78 Borrow the validated JSON object's native iterator.
        fn entries(&'a self) -> Self::Cursor {
            self.as_object().unwrap().iter()
        }
        // verus-boundary c59866af58b45b2af13824fff5b02a47878c2b351e6f155ce8c66d39c9e1f9f7 Advance the native iterator by one row and borrow the key as a string slice.
        fn advance(cursor: &mut Self::Cursor) -> Option<(&'a str, &'a Self)> {
            cursor.next().map(|(k, v)| (k.as_str(), v))
        }
    }
    // verus-boundary 7642de9ab512376ff8ccedfc3bd23ee81d4bb081ad6234defa5aa3f1ea6c8ff5 Read the JSON digest string and expose the ASCII slice selected by digest_bytes.
    pub(crate) fn digest(asset: &Value) -> Option<&str> {
        let raw = asset["digest"].as_str()?;
        std::str::from_utf8(digest_bytes(raw.as_bytes())?).ok()
    }

    // verus-boundary b6be57887b52445577902d7294324a80e51bf13aef6e2e0980275b8a4eb53fbb Open the OS GITHUB_OUTPUT file in append mode and write the supplied name and value followed by a newline.
    fn write_output(name: &str, value: &str) -> Result<()> {
        let output = env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?;
        let mut file = OpenOptions::new().create(true).append(true).open(output)?;
        writeln!(file, "{name}={value}")?;
        Ok(())
    }

    impl IndexFields for Value {
        // verus-boundary a5f3fa7d83f499873a04ccb9a7f0bd05be4aeb8662b32a3dac2245b161e18faa Observe the serde_json unsigned asset number or zero on a missing or nonnumeric field.
        fn number_field(&self, name: &str) -> u64 {
            self[name].as_u64().unwrap_or(0)
        }
        // verus-boundary 31c4bd48cf242e181d4be4c40489aa7587be6918b5ec3957aafe9a12a40a3c1c Borrow an optional JSON string without coercing other values.
        fn text_field<'a>(&'a self, name: &str) -> Option<&'a str> {
            self[name].as_str()
        }
        // verus-boundary b76ce3212f5d8f8ac3154ad35c74dee49348f1b4916b548e3474af439f839ead Forward the JSON field to digest with the proved digest_bytes validator.
        fn checksum(&self) -> Option<&str> {
            digest(self)
        }
        // verus-boundary 4013d7837ebb26cefff9a9a544a0ccd4355638723ee036919e95d805976a99c3 Compare the raw serde_json size and bytes fields, preserving JSON null and numeric semantics.
        fn same_size(&self, row: &Self) -> bool {
            self["size"] == row["bytes"]
        }
        // verus-boundary 3a5528c68f14e3f428935d6e9d3896137ec976dd60c3303315ac45e18c4525b9 Clone the observed JSON row across catalog refresh.
        fn copy_row(&self) -> Self {
            self.clone()
        }
    }

    impl IndexRead for Observer<'_> {
        type Row = Value;
        type Files = Map<String, Value>;
        type Error = Box<dyn Error>;
        // verus-boundary 153167035ba986273afd4befc4dcbd8ece9b954d92767f4422b0cf2820ff9bfa Forward one lookup to Observer::catalog, preserving its snapshot and errors.
        fn files<'a>(&'a mut self, tag: &str) -> Result<&'a Self::Files> {
            self.catalog(tag)
        }
        // verus-boundary d6e8d67ee36cea571d199a8573982a206030cf7584ecc6120126408a6e13da6c Borrow the entry for the supplied name in the observed asset map.
        fn get<'a>(files: &'a Self::Files, name: &str) -> Option<&'a Value> {
            files.get(name)
        }
        // verus-boundary 948b9c102f4905357f13c1f25564975c64fbf1ba34e750ae1202560eb3e9e454 Use the existing bounded Observer::index reader on the second asset observation.
        fn read(&self, tag: &str, row: &Value, sha: &str) -> Result<Value> {
            self.index(tag, row, sha)
        }
        // verus-boundary 368e9ff3eca5e9dd747df47a6f3e7c7de908487fba0033a8f9e19017c721d8c5 Read whether the OS output path is defined and nonempty.
        fn enabled(&self) -> bool {
            env::var_os("GITHUB_OUTPUT").is_some_and(|output| !output.is_empty())
        }
        // verus-boundary 2862bd003a6ce9e64ea93a8cf7597ab4fa4bc9060d95f49944c19808250cc00b Forward the exact name and digest to the workflow file append operation.
        fn write(&self, key: &str, sha: &str) -> Result<()> {
            write_output(key, sha)
        }
        // verus-boundary b0942502bdfbb2d1f1b497af92740258e7000838605e49aefa5421b22e2fc266 Convert the supplied static error to a boxed diagnostic.
        fn error(reason: &'static str) -> Self::Error {
            reason.into()
        }
        // verus-boundary 723abad82e926590cef7f39ca1bd462404f1343a1f90f8a926a8576d14725d17 Format the existing conflict diagnostic with the supplied asset name.
        fn conflict(name: &str) -> Self::Error {
            format!("compiler shard conflicts with the staged index: {name}").into()
        }
        // verus-boundary f8ab11ec8837fc71d47214c82392aa7c9d54ad5a4f34d79c7de76a4be55c3636 Format the original missing-digest diagnostic with the selected asset name.
        fn incomplete(name: &str) -> Self::Error {
            format!("incomplete Release asset: {name}").into()
        }
    }

    impl ReleaseRow for Value {
        type Assets = Map<String, Value>;
        type Fault = Box<dyn Error>;
        // verus-boundary adb5aec4e512c35a079aa44aabea9705acda08aadad65041b6afd6c42ec2e89b Expose the native serde_json variant, number zero comparison or collection length without coercing JSON types.
        fn json_shape(&self) -> JsonShape {
            match self {
                Value::Null => JsonShape::Null,
                Value::Bool(b) => JsonShape::Bool(*b),
                Value::Number(n) => JsonShape::Number {
                    zero: n.as_f64() == Some(0.0),
                },
                Value::String(s) => JsonShape::Collection(s.len()),
                Value::Array(rows) => JsonShape::Collection(rows.len()),
                Value::Object(fields) => JsonShape::Collection(fields.len()),
            }
        }
        // verus-boundary 2c34234b8a8474c6f6397c93db9ce635a301386eba86f9b6c81d0073f81172d2 Borrow the indexed JSON value, including serde_json's null for an absent key.
        fn get_field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary a0ccc71150708d3c595cbd9f0334c08154f75fee671814006916fc254a0680b5 Borrow a native JSON array as an optional slice.
        fn array(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary c9b19a18f59c7c206630e73dd56350e9c5e447d33dc7bc1878c24f0fedcbfe76 Create an empty serde_json asset map.
        fn new_assets() -> Self::Assets {
            Map::new()
        }
        // verus-boundary 19934e69418f9c30b0fb8400e8063ce2937516502b4661e3a6169af067384c25 Insert the named asset clone into the native map, replacing a previous entry with the same name.
        fn register(files: &mut Self::Assets, name: &str, row: &Self) {
            files.insert(name.into(), row.clone());
        }
        // verus-boundary 4084509c833e4da9a8da5b10bd9c2adc03b3df795aecab8684184707c3546b84 Borrow an existing tag entry in the stable BTreeMap by string content.
        fn find<'a>(stable: &'a Stored<Self>, tag: &str) -> Option<&'a Self::Assets> {
            stable.get(tag)
        }
        // verus-boundary 1b77585207dbc7e40a29d87d468995e99ba9fc35c22bf0de9060b612a53c1805 Use the native BTreeMap entry API to store and borrow the given previously absent release.
        fn save<'a>(stable: &'a mut Stored<Self>, tag: &str, files: Self::Assets) -> &'a Self::Assets {
            stable.entry(tag.into()).or_insert(files)
        }
        // verus-boundary 4b09e86c617084a0e71ed7f8e961b1c6d481eb473053f6d6020ea3432001bce9 Format the original unexpected Release diagnostic for a rejected tag.
        fn unexpected(tag: &str) -> Self::Fault {
            format!("unexpected module Release: {tag}").into()
        }
        // verus-boundary 80d231d5a41bf18f04e4610702fb4b512826a75ace10f0c1323098285d041d3c Convert a supplied static diagnostic to the native boxed error.
        fn problem(reason: &'static str) -> Self::Fault {
            reason.into()
        }
    }

    impl ShardFields for Value {
        // verus-boundary 6c86ffb8044d2ce5ba9f0a94ad953cff107d873efa4a900ae13ff117cb484124 Compare two indexed serde_json values, including the implicit null for absent fields.
        fn same_field(&self, other: &Self, name: &str) -> bool {
            self[name] == other[name]
        }

        // verus-boundary 979cb6be279b0b9c6a9a8522954c9c53e6645cfb925791e6bbd4d2b9bfe377e5 Observe serde_json field presence, including explicitly stored null.
        fn has_field(&self, name: &str) -> bool {
            self.get(name).is_some()
        }

        // verus-boundary 5d1ead0ecf1c553141b4e5d8c434453b0df1dde5e544a7254af9b7217bdc6f64 Observe the string type of an indexed serde_json field.
        fn string_field(&self, name: &str) -> bool {
            self[name].is_string()
        }
    }

    #[test]
    fn shard_receipt_distinguishes_omitted_assembly_from_null() {
        let mut shard = json!({"members":["A","B"],"fingerprint":"p"});
        let mut row = shard.clone();
        row["assembly"] = json!("unit");
        assert!(matches_plan(&row, &shard, false));
        shard["assembly"] = Value::Null;
        assert!(!matches_plan(&row, &shard, false));
        row.as_object_mut().unwrap().remove("assembly");
        assert!(matches_plan(&row, &shard, false));
        shard["assembly"] = json!("unit");
        assert!(!matches_plan(&row, &shard, false));
        row["assembly"] = json!("unit");
        assert!(matches_plan(&row, &shard, false));
        row["members"] = json!(["B","A"]);
        assert!(!matches_plan(&row, &shard, false));
        row["members"] = shard["members"].clone();
        row["fingerprint"] = json!("other");
        assert!(!matches_plan(&row, &shard, false));
    }

    #[test]
    fn only_report_receipts_require_a_matching_string_key() {
        let mut shard = json!({"members":["A"],"fingerprint":"p","assembly":"unit"});
        let mut row = shard.clone();
        assert!(matches_plan(&row, &shard, false));
        assert!(!matches_plan(&row, &shard, true));
        for (planned, issued, accept) in [
            (json!(9), json!(9), false),
            (json!("9"), json!(9), false),
            (json!("new"), json!("old"), false),
            (json!(""), json!(""), true),
            (json!("same"), json!("same"), true),
        ] {
            shard["key"] = planned;
            row["key"] = issued;
            assert!(matches_plan(&row, &shard, false));
            assert_eq!(matches_plan(&row, &shard, true), accept);
        }
        row["assembly"] = Value::Null;
        assert!(!matches_plan(&row, &shard, true));
    }

    impl Compose for Value {
        // verus-boundary 40705a8e856a606d18f8dd1466cff064040b9e9afd64752d2373f04e65824bfa Borrow an optional JSON entry, retaining explicit null values.
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self> {
            self.get(key)
        }
        // verus-boundary 8784b40d927b6871afe5109254317108cb9e364d7202ed9efa02f469aee4fe4b Wrap the observed asset map in the original shards JSON object.
        fn index(rows: Self::Assets) -> Self {
            json!({"shards":rows})
        }
        // verus-boundary 3e9ceab6ba308d20976d1e09131637059c6acf812156c71a3e923539b481ca87 Copy the supplied native JSON value into the named object field.
        fn set(&mut self, key: &str, v: &Self) {
            self[key] = v.clone();
        }
        // verus-boundary 50476bb266dbf7ee559916200be98d5c71a924c37b1d0292c70d08882aa08aec Construct the numeric JSON marker 1.
        fn one_flag() -> Self {
            json!(1)
        }
        // verus-boundary 1582141a470e4bc7306c48db75b77cc2825cdacfa1cbbe819012db40a72e3030 Format the number of missing shards and the first name in the original diagnostic.
        fn unavailable(count: usize, first: &str) -> Self::Fault {
            format!("{count} planned shards unavailable, including {first}").into()
        }
        // verus-boundary 4537f8bffd8c7a8c95f20035042b2f4123f3e66e8fce0e98e605f7de2cbdb3a9 Request the existing wire encoding and expose the serialized UTF-8 bytes.
        fn encode(&self) -> Result<Vec<u8>> {
            Ok(wire_json(self)?.into_bytes())
        }
    }

    // verus-boundary 8f5813faa500c06a66978059c3b227aed374e8c038e1b76e3450c64c52d18575 Forward both native JSON arguments to assemble_index.
    pub(crate) fn assemble(plan: &Value, partials: &Value) -> Result<Vec<u8>> {
        assemble_index(plan, partials)
    }

    impl IndexFile for OsString {
        type Fault = Box<dyn Error>;
        // verus-boundary 5f092c091ed4f745838e67e1212ab125eea3731037247c32ddddeb78b67ae086 Read bytes from the exact supplied OS path and box file errors.
        fn read(&self) -> Result<Vec<u8>> {
            Ok(std::fs::read(self)?)
        }
    }
    impl ModuleValue for Value {
        // verus-boundary 966108a308926a04c25884a04fab25ee1a82e35b5ce2d099a204219e27162b90 Use the original serde_json decoder for index assembly and reuse inputs.
        fn parse(bytes: &[u8]) -> Result<Self> {
            Ok(serde_json::from_slice(bytes)?)
        }
    }
    // verus-boundary 5de568730926561ff5114b0ac897e939f0effc8008a3fd39d819e3dd051f4277 Supply native paths to module_request, lock stdout for write_index and convert finish's exit code and diagnostic.
    pub fn module_index(args: &[OsString], reuse: bool) -> ExitCode {
        let result = write_index(module_request::<Value, _>(args, reuse), |bytes| {
            Ok(io::stdout().lock().write_all(&bytes)?)
        });
        ExitCode::from(finish(result, |error| eprintln!("{error}")))
    }

    impl GroupFields for Value {
        // verus-boundary 5ac39387cc62e21bd2a4c90bd602f772cce2e49284bc97a9a6fa742783f754c5 Compare the native BTreeMap keys with the validated shard keys in their original order.
        fn same_groups(&self, m: &Groups<Self>) -> bool {
            m.keys()
                .copied()
                .eq(self.as_object().unwrap().keys().map(String::as_str))
        }
        // verus-boundary 053c84fc050dd9a992fe801f35112397ee7b45ba003c6f3cee3441de499ee7d7 Borrow the group vector from the BTreeMap by name.
        fn members<'a, 'b>(m: &'b Groups<'a, Self>, name: &str) -> Option<&'b Group<'a, Self>> {
            m.get(name)
        }
        // verus-boundary 1363cb38a11922b70d3990660d0ee6a02d18b34597da9fe7b9eb89a6ca7bf26d Serialize the ordered projection of member names using serde_json.
        fn names_for(pairs: &Group<Self>) -> Self {
            let names: Vec<_> = pairs.iter().map(|(name, _)| name).collect();
            json!(names)
        }
        // verus-boundary f546d921425323f0a6a357b5b6d4ab2055d4711df07936c9398d59a243bb828e Construct the JSON string for the historical schema domain.
        fn bare_schema() -> Self {
            json!(SCHEMA)
        }
        // verus-boundary e23383300094800b7467ea9e3633447daa9e2b1ca686ec776874d2a29ddcc4bc Construct the schema and kind pair using the given JSON kind.
        fn with_kind(&self) -> Self {
            json!([SCHEMA, self])
        }
        // verus-boundary fdedd04de079f39dbc41d7c07880f30d1482b11eab67fdf494296e81da93616f Pass the supplied domain, environment and ordered member pairs to the existing JSON fingerprint codec.
        fn fingerprint(domain: &Self, mathlib: &Self, pairs: &Group<Self>) -> Result<String> {
            fingerprint(&json!([domain, mathlib, pairs]))
        }
        // verus-boundary 02a83fd40cef58a7f366006352f4442180f0042aef6c69e4c6f0968bc0afa750 Observe the existing serde_json floating-point equality with 1.0.
        fn numeric_one(&self) -> bool {
            self.as_f64() == Some(1.0)
        }
    }
    // verus-boundary 1811c8b26dd4c1c12dcd11e634f5525c00ddc67c33d00372d34e8356adff207a Forward the concrete plan and index JSON values to validate_index for all checks.
    pub(crate) fn check_plan(plan: &Value, index: &Value) -> Result<()> {
        validate_index(plan, index)
    }

    impl Wire for Value {
        type Fault = Box<dyn Error>;
        // verus-boundary 9f20288dd8f6cf70f904ffcbd50c4e93091ced7355b5883db0c56cf63f1de406 Use serde_json's compact string representation before ASCII escaping.
        fn serialize(&self) -> Result<String> {
            Ok(serde_json::to_string(self)?)
        }
        // verus-boundary b8e42f8f2982c784693b026508b32b2a3dd947ef26f93604f14c8301c08251ed Allocate an empty native string with capacity equal to the compact input byte length.
        fn reserve(text: &String) -> String {
            String::with_capacity(text.len())
        }
        // verus-boundary 01faef1458b63637ca4a28f25391ae024fa0f74876217e0e5dab8d36f73d6759 Encode one Rust scalar into the standard one- or two-word UTF-16 representation.
        fn units(c: char) -> ([u16; 2], usize) {
            let mut buf = [0; 2];
            let n = c.encode_utf16(&mut buf).len();
            (buf, n)
        }
        // verus-boundary 2f8979575c958133312a9f78fb138a09b275fc8a684121f1887d2f96528f8dfa Format one escaped UTF-16 word using the native four-digit lowercase formatter.
        fn write_word(dest: &mut String, w: u16) -> Result<()> {
            use std::fmt::Write;
            write!(dest, "\\u{w:04x}")?;
            Ok(())
        }
    }
    impl<'a> Chars<'a> for Value {
        type Iter = std::str::Chars<'a>;
        // verus-boundary 9b1ed9d3e1235ab64dde636da624617c2d23b91467e679b731044629f7746ff9 Borrow a native scalar iterator for the compact string.
        fn chars(s: &'a str) -> Self::Iter {
            s.chars()
        }
        // verus-boundary 82ed4cc0d604fe516b685f1c65a75a2093f0ba07900429866c8fd1458c7588c2 Consume exactly one scalar from the standard string iterator.
        fn pull(it: &mut Self::Iter) -> Option<char> {
            it.next()
        }
    }

    // verus-boundary 9991b85ad662b9c9d740b14fe69ed506cac440cb259b50be7b07f75730fe655d Forward each native JSON value to encode_wire.
    pub(crate) fn wire_json(value: &Value) -> Result<String> {
        encode_wire(value)
    }

    // verus-boundary 53a1c13edbf43f399624ec5da5952a76d490863f83c3d7ed6e49688cdeb5c811 Compute the lowercase SHA-256 library digest of the original wire_json result, propagating codec errors.
    pub(crate) fn fingerprint(value: &Value) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(wire_json(value)?)))
    }

    struct StandardCodec;
    impl ReportCodec for StandardCodec {
        type Path = OsString;
        type Status = std::process::ExitStatus;
        type Fault = Box<dyn Error>;
        // verus-boundary 2a8e997fbcff0a1f8f50f6873e93d4d6e51ef80fcc2a8aa15d61a4cc2219851f Use the supplied OS command, arguments and environment removal and expose its original status and streams.
        fn invoke(
            &self,
            exe: &str,
            flags: &[&str],
            program: &str,
            path: &OsString,
            remove: &str,
        ) -> Result<CodecOutput<Self::Status>> {
            let reply = Command::new(exe)
                .args(flags)
                .arg(program)
                .arg(path)
                .env_remove(remove)
                .output()?;
            Ok(CodecOutput {
                success: reply.status.success(),
                stdout: reply.stdout,
                status: reply.status,
                stderr: reply.stderr,
            })
        }
        // verus-boundary 93ab6afbcd6c0aeff09c2ed605dde619b1d5d9a29e2fbf29abce997173b82b2b Convert the supplied usage string to the boxed command error.
        fn usage(reason: &'static str) -> Self::Fault {
            reason.into()
        }
        // verus-boundary eb35978b567e635aaae5b832e852965dd249871787b901416d4a2d5b7f79e067 Format the process status and lossy, right-trimmed stderr using the original diagnostic.
        fn failure(status: &Self::Status, stderr: &[u8]) -> Self::Fault {
            format!(
                "JSON codec returned no usable bytes ({}): {}",
                status,
                String::from_utf8_lossy(stderr).trim_end()
            )
            .into()
        }
        // verus-boundary 34eb74a9b56a7e1832f63ef2faba2f1bfea27d176bbfca0a9db6f11d061340de Write the standard SHA-256 library digest and newline to locked stdout, propagating write failure.
        fn write_sha(&self, canonical: &[u8]) -> Result<()> {
            writeln!(
                io::stdout().lock(),
                "sha256={:x}",
                Sha256::digest(canonical)
            )?;
            Ok(())
        }
    }
    // verus-boundary c2042d9ed37d32c95301d4518f83b1786bf054569476d2bbcfc9be7dcfe0f993 Bind write_report_index_digest to the original report codec and convert finish's status and prefixed standard error to the CLI.
    pub fn report_index_digest(args: &[OsString]) -> ExitCode {
        ExitCode::from(finish(
            write_report_index_digest(&StandardCodec, args),
            |error| eprintln!("report index digest: {error}"),
        ))
    }

    impl<'a> ShardRows<'a> for Value {
        type Iter = serde_json::map::Values<'a>;
        // verus-boundary 39e3804ac7a300b52e65b43600fea384bfd0f95521d2644d993c380320becf36 Take one borrowed entry from the native serde_json values iterator in map order.
        fn next(it: &mut Self::Iter) -> Option<&'a Self> {
            it.next()
        }
    }

    impl<'a> PlanRows<'a> for Value {
        type Fault = Box<dyn Error>;
        // verus-boundary 9c93ff0caade8f693f2c3ede8e9245c5f30c61ec618d7a01bc969c37ff13e147 Forward to the existing check_plan validator and borrow the verified serde_json shard values in their native order.
        fn checked_rows(&'a self, plan: &Self) -> Result<Self::Iter> {
            check_plan(plan, self)?;
            Ok(self["shards"].as_object().unwrap().values())
        }
    }

    impl<'a> StagedCommand<'a> for Observer<'a> {
        type Arg = OsString;
        // verus-boundary de3ee7eb40c3e958951913a7ff808bed9b0f0a8b0f697207daa69e19b1bbc4d3 Compare an OS argument with the literal supplied by execute without lossy conversion.
        fn flag(arg: &OsString, name: &str) -> bool {
            arg == name
        }
        // verus-boundary 0f37adb2ba76acd789e18067894c563bfc51657b484d898fd9750cc892336995 Convert the borrowed repository argument to a path and forward it to Observer::start.
        fn open(root: &'a OsString) -> Result<Self> {
            Self::start(Path::new(root))
        }
        // verus-boundary ea16677730be30792ab514ec7fa4cfbc6b65e40c28fcffa49033484de3850346 Decode the bounded plan and bind the compiler publication to the configured workspace.
        fn load(path: &OsString) -> Result<Value> {
            let plan = decode(&bounded_plan(Path::new(path))?)?;
            if plan["kind"] == "compiler" {
                if let Some(version) = plan["version"].as_str() {
                    crate::publication_policy::check_compiler_workspace_address(version)?;
                }
            }
            Ok(plan)
        }
    }

    // verus-boundary 035811caf6545faeb94269e40a6c7b92703c735f8909c5f7d7db1fc7ceae30cf Supply the OS argument slice to execute and convert finish's status and diagnostic to ExitCode and standard error.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(finish(execute::<Observer>(args), |error| {
            eprintln!("{error}")
        }))
    }
}
