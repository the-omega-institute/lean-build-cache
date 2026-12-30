//! Cold verification checkpoint admission. The packaged Lake observer supplies
//! the historical layout, archive codec, and locked filesystem operations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 995c08ca4943bf2903e30ef7a6bb0786763dac94e90ef4a0abbd37410756de6c Embed the unchanged packaged checkpoint observer using include_str!.
fn observer() -> &'static str {
    include_str!("checkpoint.py")
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    protected && integration && scenario && writes && (push || dispatch)
)))]
pub fn authorize(
    protected: bool,
    integration: bool,
    scenario: bool,
    writes: bool,
    push: bool,
    dispatch: bool,
) -> bool {
    protected && integration && scenario && writes && (push || dispatch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
)))]
pub fn predecessor(
    positive: bool,
    owner: bool,
    binding: bool,
    nonempty: bool,
    same_run: bool,
    earlier: bool,
    dispatch: bool,
) -> bool {
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    authorized && index_matches && requested == verified && (restoring || requested > 0)
)))]
pub fn commit(
    authorized: bool,
    index_matches: bool,
    requested: usize,
    verified: usize,
    restoring: bool,
) -> bool {
    authorized && index_matches && requested == verified && (restoring || requested > 0)
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
use crate::publication_policy::{equal_bytes, lowercase_hex};

#[cfg(verus_keep_ghost)]
verus! {
spec fn ref_byte(c: u8) -> bool {
    48 <= c <= 57 || 65 <= c <= 90 || 97 <= c <= 122
        || c == 46 || c == 95 || c == 47 || c == 45
}

spec fn ref_pattern(b: Seq<u8>, prefix: Seq<u8>, suffix: Seq<u8>) -> bool {
    prefix.len() + suffix.len() < b.len()
        && b.take(prefix.len() as int) == prefix
        && b.skip(b.len() - suffix.len()) == suffix
        && forall|i:int| prefix.len() <= i < b.len() - suffix.len() ==> ref_byte(#[trigger] b[i])
}

spec fn positive(b: Seq<u8>) -> bool {
    b.len() > 0 && b[0] != 48 && forall|i:int| 0 <= i < b.len() ==> 48 <= #[trigger] b[i] <= 57
}

spec fn trimmed(b: Seq<u8>, start: int) -> bool {
    0 <= start <= b.len() && (start == b.len() || b[start] != 48)
        && forall|i:int| 0 <= i < start ==> #[trigger] b[i] == 48
}

spec fn first_nonzero(b: Seq<u8>) -> int {
    choose|start:int| #[trigger] trimmed(b, start)
}

proof fn unique_offset(b: Seq<u8>, i: int)
    requires trimmed(b, i),
    ensures first_nonzero(b) == i,
{
    assert(exists|start:int| #[trigger] trimmed(b, start));
    let j = first_nonzero(b);
    assert(trimmed(b, j));
    if i < j { assert(b[i] == 48); }
    if j < i { assert(b[j] == 48); }
}

spec fn precedes(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() < b.len() || (a.len() == b.len() &&
        exists|i:int| 0 <= i < a.len() && (#[trigger] a[i]) < b[i]
            && forall|j:int| 0 <= j < i ==> (#[trigger] a[j]) == b[j])
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ref_pattern(value.spec_bytes(), prefix.spec_bytes(), suffix.spec_bytes()),
))]
fn branch_suffix(value: &str, prefix: &str, suffix: &str) -> bool {
    let bytes = value.as_bytes();
    let mut i = prefix.len();
    if i >= bytes.len() || bytes.len() - i <= suffix.len() {
        return false;
    }
    let end = bytes.len() - suffix.len();
    if !equal_bytes(&bytes[0..i], prefix.as_bytes())
        || !equal_bytes(&bytes[end..bytes.len()], suffix.as_bytes())
    {
        return false;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == value.spec_bytes(),
            prefix.len() < end, prefix.len() <= i <= end,
            end == bytes.len() - suffix.len(),
            bytes@.take(prefix.len() as int) == prefix.spec_bytes(),
            bytes@.skip(end as int) == suffix.spec_bytes(),
            forall|j:int| prefix.len() <= j < i ==> ref_byte(#[trigger] bytes@[j]),
        decreases end - i,
    ))]
    while i < end {
        let c = bytes[i];
        if !(b'0' <= c && c <= b'9' || b'A' <= c && c <= b'Z' || b'a' <= c && c <= b'z'
            || c == b'.' || c == b'_' || c == b'/' || c == b'-')
        {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!ref_pattern(bytes@, prefix.spec_bytes(), suffix.spec_bytes())); }
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (value.spec_bytes().len() == len && forall|i:int| 0 <= i < len ==>
        (48 <= #[trigger] value.spec_bytes()[i] <= 57 || 97 <= value.spec_bytes()[i] <= 102)),
))]
fn hex(value: &str, len: usize) -> bool {
    lowercase_hex(value.as_bytes(), len)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == positive(value.spec_bytes())))]
fn decimal(value: &str) -> bool {
    let bytes = value.as_bytes();
    if bytes.is_empty() || bytes[0] == b'0' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes@ == value.spec_bytes(), i <= bytes.len(), bytes.len() > 0, bytes[0] != 48,
            forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] < b'0' || bytes[i] > b'9' {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!positive(bytes@)); }
            return false;
        }
        i += 1;
    }
    true
}

// Keep the original byte-length comparison. Neither identifier has a machine-word limit.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == precedes(a@, b@)))]
fn shorter_or_less(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return a.len() < b.len();
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len() == b.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] a@[j]) == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                if a@[i as int] < b@[i as int] {
                    assert(precedes(a@, b@)) by {
                        assert(forall|j:int| 0 <= j < i ==> (#[trigger] a@[j]) == b@[j]);
                    }
                } else {
                    assert forall|k:int| 0 <= k < a.len() && (#[trigger] a@[k]) < b@[k]
                        implies !(forall|j:int| 0 <= j < k ==> (#[trigger] a@[j]) == b@[j]) by {
                        assert(k > i);
                    }
                }
            }
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == precedes(previous.spec_bytes(), current.spec_bytes().skip(first_nonzero(current.spec_bytes()))),
))]
fn earlier(previous: &str, current: &str) -> bool {
    let bytes = current.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant bytes@ == current.spec_bytes(), i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] bytes@[j] == 48,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() && bytes[i] == b'0' {
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { unique_offset(bytes@, i as int); }
    shorter_or_less(previous.as_bytes(), &bytes[i..bytes.len()])
}

#[cfg(verus_keep_ghost)]
verus! {
type Text = Seq<char>;
trait Environment: Sized {
    spec fn input(&self, key: Text) -> (Self, Option<String>);
    fn variable(&mut self, key: &str) -> (v: Option<String>)
        ensures (*final(self), v) == old(self).input(key@);
}

spec fn read<I: Environment>(io: I, key: Text) -> (I, Text) {
    let (next, value) = io.input(key);
    (next, match value { Some(v) => v@, None => Seq::empty() })
}

spec fn manual_view<I: Environment>(io: I, branch: Text) -> (I, bool) {
    let (a, reference) = read(io, "STRATALINT_CACHE_SOURCE_REF"@);
    let (b, source) = read(a, "STRATALINT_CACHE_SOURCE_COMMIT"@);
    let (c, event) = read(b, "GITHUB_EVENT_NAME"@);
    if event != "workflow_dispatch"@ { (c, false) }
    else {
        let (d, valid) = read(c, "STRATALINT_CACHE_SOURCE_VALIDATED"@);
        if valid != "true"@ || !(reference == "refs/heads/"@ + branch ||
            ref_pattern(vstd::utf8::encode_utf8(reference), "refs/heads/integration-".spec_bytes(),
                "".spec_bytes())) { (d, false) }
        else {
            let (e, current) = read(d, "GITHUB_REF"@);
            let bytes = vstd::utf8::encode_utf8(source);
            let valid_sha = bytes.len() == 40 && (forall|i:int| 0 <= i < 40 ==>
                (48 <= #[trigger] bytes[i] <= 57 || 97 <= bytes[i] <= 102))
                && source != "0000000000000000000000000000000000000000"@;
            if reference != current || !valid_sha { (e, false) }
            else {
                let (f, checkout) = read(e, "STRATALINT_CACHE_CHECKED_OUT_SHA"@);
                (f, checkout == source)
            }
        }
    }
}

spec fn admission<I: Environment>(io: I, branch: Text) -> (I, Text, Text, bool, bool) {
    let (a, reference) = read(io, "GITHUB_REF"@);
    let (b, scenario) = read(a, "STRATALINT_SHARD_VERIFICATION"@);
    let (c, manual) = manual_view(b, branch);
    let (d, dispatch) = if manual {
        let (x, workflow) = read(c, "GITHUB_WORKFLOW_REF"@);
        let (y, repo) = read(x, "GITHUB_REPOSITORY"@);
        (y, workflow == repo + "/.github/workflows/ci-publication-verify.yml@"@ + reference)
    } else { (c, false) };
    let (e, protected) = read(d, "GITHUB_REF_PROTECTED"@);
    let (f, writes) = read(e, "STRATALINT_CACHE_WRITES"@);
    let (g, event) = read(f, "GITHUB_EVENT_NAME"@);
    let integration = ref_pattern(vstd::utf8::encode_utf8(reference),
        "refs/heads/integration-ci-".spec_bytes(), "-tests".spec_bytes());
    (g, reference, scenario, manual, protected == "true"@ && integration
        && (scenario == "release-none"@ || scenario == "release-partial"@)
        && writes == "true"@ && (event == "push"@ || dispatch))
}
}

#[cfg(not(verus_keep_ghost))]
trait Environment {
    fn variable(&mut self, key: &str) -> Option<String>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(value => ensures
    (*final(io), value@) == read(*old(io), key@),
))]
fn env<I: Environment>(io: &mut I, key: &str) -> String {
    match io.variable(key) {
        Some(value) => value,
        None => String::new(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    (*final(io), ok) == manual_view(*old(io), branch@),
))]
fn manual<I: Environment>(io: &mut I, branch: &str) -> bool {
    let reference = env(io, "STRATALINT_CACHE_SOURCE_REF");
    let source = env(io, "STRATALINT_CACHE_SOURCE_COMMIT");
    if env(io, "GITHUB_EVENT_NAME").as_str() != "workflow_dispatch"
        || env(io, "STRATALINT_CACHE_SOURCE_VALIDATED").as_str() != "true"
    {
        return false;
    }
    let mut installed = String::new();
    installed.push_str("refs/heads/");
    installed.push_str(branch);
    (reference.as_str() == installed.as_str() || branch_suffix(&reference, "refs/heads/integration-", ""))
        && reference.as_str() == env(io, "GITHUB_REF").as_str()
        && hex(&source, 40)
        && source.as_str() != "0000000000000000000000000000000000000000"
        && source.as_str() == env(io, "STRATALINT_CACHE_CHECKED_OUT_SHA").as_str()
}

// The event and reference can change between observations. Keep the initial
// reference for the workflow and owner checks, and re-read the event for push.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out.0@, out.1@, out.2, out.3) == admission(*old(io), branch@),
))]
fn authorize_run<I: Environment>(io: &mut I, branch: &str) -> (String, String, bool, bool) {
    let reference = env(io, "GITHUB_REF");
    let scenario = env(io, "STRATALINT_SHARD_VERIFICATION");
    let manual = manual(io, branch);
    let dispatch = if manual {
        let observed = env(io, "GITHUB_WORKFLOW_REF");
        let mut expected = env(io, "GITHUB_REPOSITORY");
        expected.push_str("/.github/workflows/ci-publication-verify.yml@");
        expected.push_str(&reference);
        observed.as_str() == expected.as_str()
    } else {
        false
    };
    let allowed = authorize(
        env(io, "GITHUB_REF_PROTECTED").as_str() == "true",
        branch_suffix(&reference, "refs/heads/integration-ci-", "-tests"),
        scenario.as_str() == "release-none" || scenario.as_str() == "release-partial",
        env(io, "STRATALINT_CACHE_WRITES").as_str() == "true",
        env(io, "GITHUB_EVENT_NAME").as_str() == "push",
        dispatch,
    );
    (reference, scenario, manual, allowed)
}

type Entries = std::collections::BTreeMap<String, String>;
type Rows<'a> = std::collections::btree_map::Iter<'a, String, String>;
const BAD_DIGEST: &str = "invalid checkpoint digest";

#[cfg(verus_keep_ghost)]
verus! {
type Pairs = Seq<(String, String)>;
trait Records {
    type Value;
    type Error;
    spec fn message(text: Text) -> Self::Error;
    spec fn property(value: Self::Value, key: Text) -> Self::Value;
    spec fn string(value: Self::Value) -> Option<Text>;
    spec fn decoded(value: Self::Value) -> Result<Entries, Self::Error>;
    spec fn ordered(map: &Entries) -> Pairs;
    spec fn pending(rows: &Rows) -> Pairs;
    spec fn without(map: Entries, key: Text) -> Entries;

    fn error(text: &'static str) -> (e: Self::Error) ensures e == Self::message(text@);
    fn field<'a>(value: &'a Self::Value, key: &str) -> (v: &'a Self::Value)
        ensures *v == Self::property(*value, key@);
    fn text(value: &Self::Value) -> (v: Option<&str>)
        ensures (match v { Some(s) => Some(s@), None => None }) == Self::string(*value);
    fn same(x: &Self::Value, y: &Self::Value) -> (ok: bool) ensures ok == (*x == *y);
    fn decode(value: &Self::Value) -> (r: Result<Entries, Self::Error>)
        ensures r == Self::decoded(*value);
    fn rows(map: &Entries) -> (it: Rows<'_>)
        ensures Self::pending(&it) == Self::ordered(map);
    fn next<'a>(it: &mut Rows<'a>) -> (r: Option<(&'a String, &'a String)>)
        ensures match r {
            None => Self::pending(old(it)).len() == 0,
            Some((key, value)) => Self::pending(old(it)).len() > 0
                && (*key, *value) == Self::pending(old(it))[0]
                && Self::pending(final(it)) == Self::pending(old(it)).drop_first(),
        };
    fn remove(map: &mut Entries, key: &str)
        ensures *final(map) == Self::without(*old(map), key@),
            Self::ordered(final(map)) == Self::ordered(old(map)).filter(
                |p: (String, String)| p.0@ != key@);
}

spec fn valid_rows(rows: Pairs) -> bool
    decreases rows.len()
{
    if rows.len() == 0 { true } else {
        let bytes = vstd::utf8::encode_utf8(rows[0].1@);
        bytes.len() == 64 && (forall|i:int| 0 <= i < 64 ==>
            48 <= #[trigger] bytes[i] <= 57 || 97 <= bytes[i] <= 102)
            && valid_rows(rows.drop_first())
    }
}

spec fn selection<R: Records>(v: R::Value, restoring: bool) -> Result<Entries, R::Error> {
    match R::decoded(R::property(v, "entries"@)) {
        Err(e) => Err(e),
        Ok(map) => if !valid_rows(R::ordered(&map)) { Err(R::message(BAD_DIGEST@)) }
            else if restoring { Ok(R::without(map, "report"@)) } else { Ok(map) },
    }
}

spec fn original<R: Records>(record: R::Value, binding: R::Value, owner: R::Value) -> bool {
    R::string(R::property(record, "state"@)) == Some("resume"@)
        && R::property(record, "binding"@) == binding && R::property(record, "owner"@) == owner
}
}

#[cfg(not(verus_keep_ghost))]
trait Records {
    type Value;
    type Error;
    fn error(text: &'static str) -> Self::Error;
    fn field<'a>(value: &'a Self::Value, key: &str) -> &'a Self::Value;
    fn text(value: &Self::Value) -> Option<&str>;
    fn same(x: &Self::Value, y: &Self::Value) -> bool;
    fn decode(value: &Self::Value) -> Result<Entries, Self::Error>;
    fn rows(map: &Entries) -> Rows<'_>;
    fn next<'a>(it: &mut Rows<'a>) -> Option<(&'a String, &'a String)>;
    fn remove(map: &mut Entries, key: &str);
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == valid_rows(R::ordered(map))))]
fn valid_entries<R: Records>(map: &Entries) -> bool {
    let mut it = R::rows(map);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant valid_rows(R::pending(&it)) == valid_rows(R::ordered(map)),
        decreases R::pending(&it).len(),
    ))]
    loop {
        let Some((_, digest)) = R::next(&mut it) else {
            return true;
        };
        if !hex(digest.as_str(), 64) {
            return false;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == selection::<R>(*record, restoring)))]
fn entries<R: Records>(record: &R::Value, restoring: bool) -> Result<Entries, R::Error> {
    let mut selected = R::decode(R::field(record, "entries"))?;
    if !valid_entries::<R>(&selected) {
        return Err(R::error(BAD_DIGEST));
    }
    if restoring {
        R::remove(&mut selected, "report");
    }
    Ok(selected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == original::<R>(*record, *binding, *owner)))]
fn matches<R: Records>(record: &R::Value, binding: &R::Value, owner: &R::Value) -> bool {
    let Some(state) = R::text(R::field(record, "state")) else {
        return false;
    };
    state == "resume"
        && R::same(R::field(record, "binding"), binding)
        && R::same(R::field(record, "owner"), owner)
}

const SOURCE: &str = "checkpoint source observation mismatch";
const DIFFERENT: &str = "cold Release checkpoint has a different run or attempt";
const MISSING_RUN: &str = "missing previous run";
const MISSING_ATTEMPT: &str = "missing previous attempt";

#[cfg(verus_keep_ghost)]
verus! {
trait History: Records {
    spec fn nil(v: Self::Value) -> bool;
    spec fn yes(v: Self::Value) -> bool;
    spec fn verification(scenario: Text, run: Text) -> Self::Value;
    spec fn put(v: Self::Value, key: Text, value: Self::Value) -> Self::Value;
    spec fn quoted(value: Text) -> Self::Value;

    fn is_null(v: &Self::Value) -> (ok: bool) ensures ok == Self::nil(*v);
    fn is_true(v: &Self::Value) -> (ok: bool) ensures ok == Self::yes(*v);
    fn verify_object(scenario: &str, run: &str) -> (v: Self::Value)
        ensures v == Self::verification(scenario@, run@);
    fn duplicate(v: &Self::Value) -> (x: Self::Value) ensures x == *v;
    fn replace(v: &mut Self::Value, key: &str, value: &str)
        ensures *final(v) == Self::put(*old(v), key@, Self::quoted(value@));
    fn replace_in(v: &mut Self::Value, key: &str, nested: &str, value: &str)
        ensures *final(v) == Self::put(*old(v), key@,
            Self::put(Self::property(*old(v), key@), nested@, Self::quoted(value@)));
    fn size(map: &Entries) -> (n: usize) ensures n == Self::ordered(map).len();
}

spec fn current<R: History>(identity: R::Value, owner: R::Value,
    reference: Text, scenario: Text, run: Text, attempt: Text) -> bool
{
    R::property(identity, "verification"@) == R::verification(scenario, run)
        && R::string(R::property(owner, "run"@)) == Some(run)
        && R::string(R::property(owner, "attempt"@)) == Some(attempt)
        && R::string(R::property(owner, "ref"@)) == Some(reference)
        && R::property(owner, "commit"@) == R::property(identity, "source_commit"@)
}

spec fn accepted_prior<R: History>(previous: R::Value, identity: R::Value, owner: R::Value,
    run: Text, attempt: Text, prev_run: Text, prev_attempt: Text, manual: bool)
    -> Result<(), R::Error>
{
    let prior_binding = R::put(identity, "verification"@,
        R::put(R::property(identity, "verification"@), "run"@, R::quoted(prev_run)));
    let prior_owner = R::put(R::put(owner, "run"@, R::quoted(prev_run)),
        "attempt"@, R::quoted(prev_attempt));
    let digits = vstd::utf8::encode_utf8(prev_attempt);
    let now = vstd::utf8::encode_utf8(attempt);
    let older = precedes(digits, now.skip(first_nonzero(now)));
    match selection::<R>(previous, false) {
        Err(e) => Err(e),
        Ok(map) => if positive(vstd::utf8::encode_utf8(prev_run)) && positive(digits)
            && original::<R>(previous, prior_binding, prior_owner)
            && R::ordered(&map).len() > 0
            && ((run == prev_run && older) || (run != prev_run && manual)) {
            Ok(())
        } else { Err(R::message(DIFFERENT@)) },
    }
}

spec fn lineage<R: History>(request: R::Value, reference: Text, scenario: Text, run: Text,
    attempt: Text, manual: bool, restoring: bool) -> Result<(), R::Error>
{
    let identity = R::property(request, "binding"@);
    let owner = R::property(request, "owner"@);
    let prior = R::property(request, "previous"@);
    if !current::<R>(identity, owner, reference, scenario, run, attempt) {
        Err(R::message(SOURCE@))
    } else if R::nil(prior) {
        if restoring || R::yes(R::property(request, "has_previous"@)) {
            Err(R::message(DIFFERENT@))
        } else { Ok(()) }
    } else {
        match R::string(R::property(request, "previous_run"@)) {
            None => Err(R::message(MISSING_RUN@)),
            Some(pr) => match R::string(R::property(request, "previous_attempt"@)) {
                None => Err(R::message(MISSING_ATTEMPT@)),
                Some(pa) => accepted_prior::<R>(prior, identity, owner, run, attempt, pr, pa, manual),
            },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait History: Records {
    fn is_null(v: &Self::Value) -> bool;
    fn is_true(v: &Self::Value) -> bool;
    fn verify_object(scenario: &str, run: &str) -> Self::Value;
    fn duplicate(v: &Self::Value) -> Self::Value;
    fn replace(v: &mut Self::Value, key: &str, value: &str);
    fn replace_in(v: &mut Self::Value, key: &str, nested: &str, value: &str);
    fn size(map: &Entries) -> usize;
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (R::string(R::property(*v, key@)) == Some(expected@)),
))]
fn has_text<R: Records>(v: &R::Value, key: &str, expected: &str) -> bool {
    match R::text(R::field(v, key)) {
        None => false,
        Some(s) => s == expected,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == accepted_prior::<R>(*prior, *identity, *owner, run@, attempt@, prev_run@, prev_attempt@, manual),
))]
fn previous<R: History>(
    prior: &R::Value, identity: &R::Value, owner: &R::Value, run: &str, attempt: &str,
    prev_run: &str, prev_attempt: &str, manual: bool,
) -> Result<(), R::Error> {
    let mut prior_binding = R::duplicate(identity);
    R::replace_in(&mut prior_binding, "verification", "run", prev_run);
    let mut prior_owner = R::duplicate(owner);
    R::replace(&mut prior_owner, "run", prev_run);
    R::replace(&mut prior_owner, "attempt", prev_attempt);
    // Even if the identity differs, the original digest error takes precedence.
    if !predecessor(
        decimal(prev_run) && decimal(prev_attempt),
        R::same(R::field(prior, "owner"), &prior_owner),
        has_text::<R>(prior, "state", "resume")
            && R::same(R::field(prior, "binding"), &prior_binding),
        R::size(&entries::<R>(prior, false)?) > 0,
        prev_run == run,
        earlier(prev_attempt, attempt),
        manual,
    ) {
        return Err(R::error(DIFFERENT));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == lineage::<R>(*request, reference@, scenario@, run@, attempt@, manual, restoring),
))]
fn check_history<R: History>(
    request: &R::Value, reference: &str, scenario: &str, run: &str, attempt: &str,
    manual: bool, restoring: bool,
) -> Result<(), R::Error> {
    let identity = R::field(request, "binding");
    let owner = R::field(request, "owner");
    if !R::same(R::field(identity, "verification"), &R::verify_object(scenario, run))
        || !has_text::<R>(owner, "run", run)
        || !has_text::<R>(owner, "attempt", attempt)
        || !has_text::<R>(owner, "ref", reference)
        || !R::same(R::field(owner, "commit"), R::field(identity, "source_commit"))
    {
        return Err(R::error(SOURCE));
    }
    let prior = R::field(request, "previous");
    if !R::is_null(prior) {
        let Some(prev_run) = R::text(R::field(request, "previous_run")) else {
            return Err(R::error(MISSING_RUN));
        };
        let Some(prev_attempt) = R::text(R::field(request, "previous_attempt")) else {
            return Err(R::error(MISSING_ATTEMPT));
        };
        previous::<R>(prior, identity, owner, run, attempt, prev_run, prev_attempt, manual)?;
    } else if restoring || R::is_true(R::field(request, "has_previous")) {
        return Err(R::error(DIFFERENT));
    }
    Ok(())
}

const RESTORE_MISSING: &str = "cold Release checkpoint artifact is missing verified shard material";
const PACK_MISSING: &str = "cold Release checkpoint contains no verified shard material";

#[cfg(verus_keep_ghost)]
verus! {
trait Material: History {
    spec fn lookup(map: &Entries, key: Text) -> Option<Text>;
    fn get<'a>(map: &'a Entries, key: &str) -> (d: Option<&'a str>)
        ensures d.deep_view() == Self::lookup(map, key@);
    fn equal(x: &Entries, y: &Entries) -> (b: bool)
        ensures b == (Self::ordered(x) == Self::ordered(y));
}

spec fn exact_rows<R: Material>(xs: Pairs, verified: &Entries) -> nat
    decreases xs.len()
{
    if xs.len() == 0 { 0 }
    else {
        let (key, digest) = xs[0];
        (if R::lookup(verified, key@) == Some(digest@) { 1nat } else { 0nat })
            + exact_rows::<R>(xs.drop_first(), verified)
    }
}

spec fn checked<R: Material>(request: R::Value, staged: R::Value, selected: &Entries,
    allowed: bool, restoring: bool) -> Result<Entries, R::Error>
{
    let record = if restoring { R::property(request, "previous"@) }
        else { R::property(staged, "record"@) };
    match selection::<R>(record, restoring) {
        Err(e) => Err(e),
        Ok(expected) => match R::decoded(R::property(staged, "verified"@)) {
            Err(e) => Err(e),
            Ok(verified) => {
                let matching = if restoring { R::ordered(&expected) == R::ordered(selected) }
                    else { original::<R>(record, R::property(request, "binding"@),
                        R::property(request, "owner"@)) };
                let n = R::ordered(&expected).len();
                if allowed && matching && R::ordered(&verified).len() == n
                    && exact_rows::<R>(R::ordered(&expected), &verified) == n
                    && (restoring || n > 0) { Ok(expected) }
                else { Err(R::message(if restoring { RESTORE_MISSING@ } else { PACK_MISSING@ })) }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Material: History {
    fn get<'a>(map: &'a Entries, key: &str) -> Option<&'a str>;
    fn equal(x: &Entries, y: &Entries) -> bool;
}

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n == exact_rows::<R>(R::ordered(expected), verified),
))]
fn exact_count<R: Material>(expected: &Entries, verified: &Entries) -> usize {
    let mut it = R::rows(expected);
    let mut n = 0;
    #[cfg(verus_keep_ghost)]
    let bound = R::size(expected);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n + R::pending(&it).len() <= bound,
            n + exact_rows::<R>(R::pending(&it), verified) == exact_rows::<R>(R::ordered(expected), verified),
        decreases R::pending(&it).len(),
    ))]
    loop {
        let Some((key, digest)) = R::next(&mut it) else {
            return n;
        };
        if let Some(actual) = R::get(verified, key.as_str()) {
            if actual == digest.as_str() {
                n += 1;
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == checked::<R>(*request, *staged, selected, allowed, restoring),
))]
fn checked_material<R: Material>(
    request: &R::Value, staged: &R::Value, selected: &Entries, allowed: bool, restoring: bool,
) -> Result<Entries, R::Error> {
    let record = if restoring { R::field(request, "previous") } else { R::field(staged, "record") };
    let expected = entries::<R>(record, restoring)?;
    let verified = R::decode(R::field(staged, "verified"))?;
    let count = exact_count::<R>(&expected, &verified);
    let matching = if restoring {
        R::equal(&expected, selected)
    } else {
        matches::<R>(record, R::field(request, "binding"), R::field(request, "owner"))
    };
    if !commit(
        allowed,
        matching && R::size(&verified) == R::size(&expected),
        R::size(&expected),
        count,
        restoring,
    ) {
        return Err(R::error(if restoring { RESTORE_MISSING } else { PACK_MISSING }));
    }
    Ok(expected)
}

const DENIED: &str = "checkpoint artifacts require a protected cold Release verification run";
const NOT_COMMITTED: &str = "checkpoint commit failed";

#[cfg(verus_keep_ghost)]
verus! {
trait Protocol: Material {
    spec fn blank() -> Entries;
    spec fn instruction(cmd: Text, entries: Option<Pairs>) -> Self::Value;
    fn empty() -> (m: Entries)
        ensures m == Self::blank(), Self::ordered(&m).len() == 0;
    fn stage(cmd: &str, selected: &Entries) -> (v: Self::Value)
        ensures v == Self::instruction(cmd@, Some(Self::ordered(selected)));
    fn command(cmd: &str) -> (v: Self::Value)
        ensures v == Self::instruction(cmd@, None);
    fn distinct(map: &Entries) -> (n: usize)
        ensures n == Self::ordered(map).map(|_: int, p: (String, String)| p.1@).to_set().len();
}

trait Channel<R: Protocol>: Sized {
    spec fn read(self) -> (Self, Result<R::Value, R::Error>);
    spec fn write(self, v: R::Value) -> (Self, Result<(), R::Error>);
    fn receive(&mut self) -> (r: Result<R::Value, R::Error>)
        ensures (*final(self), r) == old(self).read();
    fn send(&mut self, v: &R::Value) -> (r: Result<(), R::Error>)
        ensures (*final(self), r) == old(self).write(*v);
}

spec fn finish<R: Protocol, H: Channel<R>>(h: H, m: &Entries) -> (H, Result<usize, R::Error>) {
    let (sent, result) = h.write(R::instruction("commit"@, None));
    match result {
        Err(e) => (sent, Err(e)),
        Ok(()) => {
            let (end, reply) = sent.read();
            match reply {
                Err(e) => (end, Err(e)),
                Ok(done) => if R::yes(R::property(done, "committed"@)) {
                    let count = R::ordered(m).map(|_: int, p: (String, String)| p.1@).to_set().len();
                    (end, Ok(count as usize))
                } else { (end, Err(R::message(NOT_COMMITTED@))) },
            }
        },
    }
}

spec fn exchange<R: Protocol, H: Channel<R>>(h: H, req: R::Value, m: &Entries,
    allowed: bool, restoring: bool) -> (H, Result<usize, R::Error>)
{
    let (sent, result) = h.write(R::instruction("stage"@, Some(R::ordered(m))));
    match result {
        Err(e) => (sent, Err(e)),
        Ok(()) => {
            let (next, reply) = sent.read();
            match reply {
                Err(e) => (next, Err(e)),
                Ok(staged) => match checked::<R>(req, staged, m, allowed, restoring) {
                    Err(e) => (next, Err(e)),
                    Ok(expected) => finish::<R, H>(next, &expected),
                },
            }
        },
    }
}

spec fn dialogue<R: Protocol, I: Environment, H: Channel<R>>(io: I, h: H,
    branch: Text, restoring: bool) -> (I, H, Result<usize, R::Error>)
{
    let (a, reference, scenario, manual, allowed) = admission(io, branch);
    if !allowed { (a, h, Err(R::message(DENIED@))) } else {
        let (next, observed) = h.read();
        match observed {
            Err(e) => (a, next, Err(e)),
            Ok(req) => {
                let (b, run) = read(a, "GITHUB_RUN_ID"@);
                let (c, attempt) = read(b, "GITHUB_RUN_ATTEMPT"@);
                match lineage::<R>(req, reference, scenario, run, attempt, manual, restoring) {
                    Err(e) => (c, next, Err(e)),
                    Ok(()) => {
                        let plan = if restoring { selection::<R>(R::property(req, "previous"@), true) }
                            else { Ok(R::blank()) };
                        match plan {
                            Err(e) => (c, next, Err(e)),
                            Ok(m) => {
                                let (end, result) = exchange::<R, H>(next, req, &m, allowed, restoring);
                                (c, end, result)
                            }
                        }
                    },
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Protocol: Material {
    fn empty() -> Entries;
    fn stage(cmd: &str, selected: &Entries) -> Self::Value;
    fn command(cmd: &str) -> Self::Value;
    fn distinct(map: &Entries) -> usize;
}

#[cfg(not(verus_keep_ghost))]
trait Channel<R: Protocol> {
    fn receive(&mut self) -> Result<R::Value, R::Error>;
    fn send(&mut self, v: &R::Value) -> Result<(), R::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(h), out) == finish::<R, H>(*old(h), expected),
))]
fn confirm<R: Protocol, H: Channel<R>>(h: &mut H, expected: &Entries) -> Result<usize, R::Error> {
    h.send(&R::command("commit"))?;
    let done = h.receive()?;
    if !R::is_true(R::field(&done, "committed")) {
        return Err(R::error(NOT_COMMITTED));
    }
    Ok(R::distinct(expected))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(h), out) == exchange::<R, H>(*old(h), *request, selected, allowed, restoring),
))]
fn stage<R: Protocol, H: Channel<R>>(
    h: &mut H, request: &R::Value, selected: &Entries, allowed: bool, restoring: bool,
) -> Result<usize, R::Error> {
    h.send(&R::stage("stage", selected))?;
    let staged = h.receive()?;
    let expected = checked_material::<R>(request, &staged, selected, allowed, restoring)?;
    confirm::<R, H>(h, &expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), *final(h), out) == dialogue::<R, I, H>(*old(io), *old(h), branch@, restoring),
))]
fn sequence<R: Protocol, I: Environment, H: Channel<R>>(
    io: &mut I, h: &mut H, branch: &str, restoring: bool,
) -> Result<usize, R::Error> {
    let (reference, scenario, manual, allowed) = authorize_run(io, branch);
    if !allowed {
        return Err(R::error(DENIED));
    }
    let request = h.receive()?;
    let run = env(io, "GITHUB_RUN_ID");
    let attempt = env(io, "GITHUB_RUN_ATTEMPT");
    check_history::<R>(&request, &reference, &scenario, &run, &attempt, manual, restoring)?;
    let selected = if restoring {
        entries::<R>(R::field(&request, "previous"), true)?
    } else {
        R::empty()
    };
    stage::<R, H>(h, &request, &selected, allowed, restoring)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{Channel, Entries, Environment, History, Material, Protocol, Records, Rows, observer, sequence};
    use crate::observer_io::{receive, send};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, ExitCode, Stdio};
    use std::fs::OpenOptions;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct Native;

    impl Environment for Native {
        // verus-boundary d543a4e0a0f540ef534d095bd7749c05d2df6666f63dd89b687ab7700397880e Read a Unicode process variable through std::env and map absent or non-Unicode data to None.
        fn variable(&mut self, key: &str) -> Option<String> {
            std::env::var(key).ok()
        }
    }

    impl Records for Native {
        type Value = Value;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 00a2cc667d9709f3fc8c52a435c3b37f41b11408a7be7034eceb4b81d8216737 Convert a static protocol diagnosis to the native boxed error.
        fn error(text: &'static str) -> Self::Error {
            text.into()
        }

        // verus-boundary 3e1bca6f25f5b204326c6dc5e4072f2621f32690deef86b42231af650f050e76 Index a serde_json value by key with native missing-field semantics.
        fn field<'a>(value: &'a Value, key: &str) -> &'a Value {
            &value[key]
        }

        // verus-boundary f744ad4a9dbe848ecd7eed6d6491bccaddeddc90b09f1a45d20a688460f283a6 Borrow a string only for a native JSON string.
        fn text(value: &Value) -> Option<&str> {
            value.as_str()
        }

        // verus-boundary ee3549a68400596909efbaad4d0dff6714fb0d6d8261862abd83b68596533b62 Compare two serde_json values for structural equality.
        fn same(x: &Value, y: &Value) -> bool {
            x == y
        }

        // verus-boundary 51d41b2ff1d7c8f73bc514c2c277cd5f9a427e32ca286b165876c903ec033378 Deserialize the supplied native JSON field into the ordered string map, preserving serde errors.
        fn decode(value: &Value) -> Result<Entries> {
            Ok(serde_json::from_value(value.clone())?)
        }

        // verus-boundary 3520d38031bf14ee46cd144f8cc79be506a77e57319df4961d5119f51bbaa73b Borrow the ordered native map iterator.
        fn rows(map: &Entries) -> Rows<'_> {
            map.iter()
        }

        // verus-boundary 15e8c8aaba2854f84b9794810e6e885aa8ff68a2e8c5b57b331bdea1dfb4e528 Read its next borrowed key and value or exhaustion.
        fn next<'a>(it: &mut Rows<'a>) -> Option<(&'a String, &'a String)> {
            it.next()
        }

        // verus-boundary bb73996a0a3be41fe99fb4b55da30c16541fcef741783d94f42bca6768ef0ddf Remove exactly the named native map key if present.
        fn remove(map: &mut Entries, key: &str) {
            map.remove(key);
        }
    }

    impl History for Native {
        // verus-boundary 733866e4763a538378d8fe958b5b6bd0a1e206885571dece70de2e5d04fd52e4 Read the JSON null discriminator.
        fn is_null(v: &Value) -> bool {
            v.is_null()
        }
        // verus-boundary 22744bc398bbfed09619183822a90da6dd208e383aabe5ecbef582799bd79a6c Compare a serde_json value with boolean true.
        fn is_true(v: &Value) -> bool {
            v == true
        }
        // verus-boundary 1e6114df2472d37feb55bbfcc558ad9b25e78711473ecf30bc93453b91fbe192 Serialize the observed scenario and run in the original JSON object.
        fn verify_object(scenario: &str, run: &str) -> Value {
            json!({"scenario": scenario, "run": run})
        }
        // verus-boundary 6e38c40d1175f52a066406d91a751839df55f8f30fa1fcb76cb4e462df475af1 Clone the entire native JSON record.
        fn duplicate(v: &Value) -> Value {
            v.clone()
        }
        // verus-boundary 7d1359223ef06a3e7533bb533d6a50af00fd963bb989cecd7aa422b4846f636f Assign one native JSON string field using the supplied key.
        fn replace(v: &mut Value, key: &str, value: &str) {
            v[key] = json!(value);
        }
        // verus-boundary 52ac34e26dca2561b6844c52979ef3d87d0863e7c1e2cdfcf8b5d65677b95e21 Assign one nested native JSON string using the two supplied keys.
        fn replace_in(v: &mut Value, key: &str, nested: &str, value: &str) {
            v[key][nested] = json!(value);
        }
        // verus-boundary 94827e7af9724ebcc4de336cc74763e4358d84a0a5f1cb8449e47a1021038844 Read the length of the native ordered map.
        fn size(map: &Entries) -> usize {
            map.len()
        }
    }

    impl Material for Native {
        // verus-boundary 45780cace348fdb346ac75bcb9ecc120505c0e21c38a7bee8febb3dc2d80f99c Borrow a native ordered map value by string key.
        fn get<'a>(map: &'a Entries, key: &str) -> Option<&'a str> {
            map.get(key).map(String::as_str)
        }
        // verus-boundary 1be2d9a180e3e705ab6f06cb47ee4ff03ec49c9151a979fa6b25aa0e14516a9f Compare native string maps for exact content equality.
        fn equal(x: &Entries, y: &Entries) -> bool {
            x == y
        }
    }

    impl Protocol for Native {
        // verus-boundary 95516df5703dcc3a05236501e27a03ce44120f878feed30d1dd65a5a328883bd Construct the native empty ordered map.
        fn empty() -> Entries {
            Entries::new()
        }
        // verus-boundary 0a7fcd7020fae2fde8ef17123b109fb4b940cf9993491126c6994985058c841f Serialize the supplied instruction and entries into the original JSON object.
        fn stage(cmd: &str, selected: &Entries) -> Value {
            json!({"command":cmd, "entries":selected})
        }
        // verus-boundary e76410c9c762d59f137381e926f316c053cf45b9e5bf2f2bc82028b519394338 Serialize the command string as a single native JSON property.
        fn command(cmd: &str) -> Value {
            json!({"command":cmd})
        }
        // verus-boundary 7766625d1d54562c70756de58a78d489c6d6d3e42a5bb7810f1eafe429b3d17e Read the cardinality of the native set of distinct borrowed values.
        fn distinct(map: &Entries) -> usize {
            map.values().collect::<BTreeSet<_>>().len()
        }
    }

    struct Streams<R, W>(R, W);

    impl<R: BufRead, W: Write> Channel<Native> for Streams<R, W> {
        // verus-boundary 739451a7812cde105ad27ffe52efc4452fcf232b498f15f41eb99b94db2c7982 Use observer_io for one JSON observation including its existing log handling.
        fn receive(&mut self) -> Result<Value> {
            receive(&mut self.0)
        }
        // verus-boundary c1fae7d39049797702a0dc82d7a95f35a033637585612fe78d121a706f6f5800 Write and flush one JSON message through observer_io.
        fn send(&mut self, v: &Value) -> Result<()> {
            send(&mut self.1, v)
        }
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let result = (|| -> Result<usize> {
            let restoring = args.first().is_some_and(|arg| arg == "checkpoint-restore");
            let binary = std::env::current_exe()?;
            let mut child = Command::new("python3")
                .args(["-I", "-B", "-c", observer()])
                .arg(binary)
                .args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let mut reader = BufReader::new(child.stdout.take().unwrap());
            let mut writer = child.stdin.take().unwrap();
            let result = sequence::<Native, _, _>(
                &mut Native, &mut Streams(&mut reader, &mut writer), crate::publication_policy::BRANCH, restoring,
            );
            // Closing the command stream tells the observer to unwind its locks
            // and private extraction stage following any rejected observation.
            drop(writer);
            drop(reader);
            let status = child.wait()?;
            let count = result?;
            if !status.success() {
                return Err("checkpoint observer failed".into());
            }
            let output = format!("available={count}\n");
            if let Some(path) = std::env::var_os("GITHUB_OUTPUT").filter(|path| !path.is_empty()) {
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)?
                    .write_all(output.as_bytes())?;
            }
            print!("{output}");
            Ok(count)
        })();
        match result {
            Ok(_) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use super::super::{authorize_run, branch_suffix, check_history, checked_material, decimal, earlier, entries, hex, manual, matches};

        #[test]
        fn reference_uses_one_nonempty_ascii_segment_between_fixed_parts() {
            for n in 0..=127u8 {
                let c = char::from(n);
                let expected = c.is_ascii_alphanumeric() || "._/-".contains(c);
                assert_eq!(branch_suffix(&format!("head-{c}"), "head-", ""), expected);
                assert_eq!(branch_suffix(&format!("head-{c}-tests"), "head-", "-tests"), expected);
            }
            assert!(branch_suffix("ci-a./Z-9_-tests", "ci-", "-tests"));
            for bad in ["ci-tests", "ci--tests", "ci-α-tests", "Ci-x-tests", "ci-x-test", "ci"] {
                assert!(!branch_suffix(bad, "ci-", "-tests"), "{bad}");
            }
            assert!(!branch_suffix("ci-", "ci-", ""));
        }

        #[test]
        fn digest_width_and_decimal_ids_keep_distinct_grammars() {
            for width in [40, 64] {
                let value = "01abcdef".repeat(width / 8);
                assert!(hex(&value, width));
                assert!(!hex(&value.to_uppercase(), width));
                assert!(!hex(&value, width + 1));
                assert!(!hex(&value, width - 1));
            }
            assert!(decimal(&"9".repeat(4096)));
            for bad in ["", "0", "01", "-1", "+1", "2a", "9 ", "３", "5\n"] {
                assert!(!decimal(bad), "{bad}");
            }
        }

        #[test]
        fn attempt_order_strips_only_current_leading_zeros_and_never_overflows() {
            let long = "9".repeat(4096);
            assert!(earlier(&long, &format!("0001{long}")));
            assert!(!earlier(&long, &format!("0{long}")));
            for previous in ["", "0", "1", "2", "9", "10", "02", "19", "20", "201", "β"] {
                for current in ["", "0", "0000", "0001", "0002", "10", "019", "20", "201", "α"] {
                    let trimmed = current.trim_start_matches('0');
                    let expected = (previous.len(), previous) < (trimmed.len(), trimmed);
                    assert_eq!(earlier(previous, current), expected, "{previous} vs {current}");
                }
            }
        }

        struct Inputs<'a>(std::vec::IntoIter<(&'static str, &'a str)>);

        impl Environment for Inputs<'_> {
            fn variable(&mut self, key: &str) -> Option<String> {
                let (name, v) = self.0.next().expect("unexpected read");
                assert_eq!(key, name);
                (!v.is_empty()).then(|| v.to_owned())
            }
        }

        const REF: &str = "refs/heads/integration-ci-a.b/C_9-tests";
        const SHA: &str = "a123456789b123456789c123456789d123456789";
        const DISPATCH: &str = "workflow_dispatch";

        #[test]
        fn manual_source_binds_current_ref_before_reading_the_nonzero_checkout() {
            for (reference, source, current, checked, expected) in [
                ("refs/heads/custom", SHA, "refs/heads/custom", Some(SHA), true),
                ("refs/heads/dev", SHA, "", None, false),
                ("refs/heads/integration-", SHA, "", None, false),
                ("refs/heads/integration-β", SHA, "", None, false),
                (REF, SHA, "refs/heads/custom", None, false),
                (REF, "", REF, None, false),
                (REF, "0000000000000000000000000000000000000000", REF, None, false),
                (REF, "A123456789b123456789c123456789d123456789", REF, None, false),
                (REF, SHA, REF, Some("other"), false),
                (REF, SHA, REF, Some(SHA), true),
            ] {
                let mut reads = vec![
                    ("STRATALINT_CACHE_SOURCE_REF", reference),
                    ("STRATALINT_CACHE_SOURCE_COMMIT", source),
                    ("GITHUB_EVENT_NAME", DISPATCH),
                    ("STRATALINT_CACHE_SOURCE_VALIDATED", "true"),
                ];
                if !current.is_empty() {
                    reads.push(("GITHUB_REF", current));
                }
                if let Some(value) = checked {
                    reads.push(("STRATALINT_CACHE_CHECKED_OUT_SHA", value));
                }
                let mut inputs = Inputs(reads.into_iter());
                assert_eq!(manual(&mut inputs, "custom"), expected, "{reference} {source}");
                assert_eq!(inputs.0.len(), 0);
            }
        }

        #[test]
        fn protected_push_checks_scenario_and_ref_and_uses_the_second_event() {
            for (reference, scenario, protected, writes, event, allowed) in [
                (REF, "release-none", "true", "true", "push", true),
                (REF, "release-partial", "true", "true", "push", true),
                (REF, "release-full", "true", "true", "push", false),
                ("refs/heads/integration-ci--tests", "release-none", "true", "true", "push", false),
                ("refs/heads/integration-ci-a-test", "release-none", "true", "true", "push", false),
                (REF, "release-none", "", "true", "push", false),
                (REF, "release-none", "true", "1", "push", false),
                (REF, "release-none", "true", "true", DISPATCH, false),
            ] {
                let mut io = Inputs(vec![
                    ("GITHUB_REF", reference),
                    ("STRATALINT_SHARD_VERIFICATION", scenario),
                    ("STRATALINT_CACHE_SOURCE_REF", ""),
                    ("STRATALINT_CACHE_SOURCE_COMMIT", ""),
                    ("GITHUB_EVENT_NAME", "schedule"),
                    ("GITHUB_REF_PROTECTED", protected),
                    ("STRATALINT_CACHE_WRITES", writes),
                    ("GITHUB_EVENT_NAME", event),
                ].into_iter());
                assert_eq!(authorize_run(&mut io, "custom"), (reference.into(), scenario.into(), false, allowed));
                assert_eq!(io.0.len(), 0);
            }
        }

        #[test]
        fn dispatch_checks_workflow_against_the_first_ref_after_source_validation() {
            let workflow = format!("a/b/.github/workflows/ci-publication-verify.yml@{REF}");
            for (valid, repo, expected) in [("true", "a/b", true), ("true", "a/c", false), ("no", "", false)] {
                let mut reads = vec![
                    ("GITHUB_REF", REF),
                    ("STRATALINT_SHARD_VERIFICATION", "release-none"),
                    ("STRATALINT_CACHE_SOURCE_REF", "refs/heads/custom"),
                    ("STRATALINT_CACHE_SOURCE_COMMIT", SHA),
                    ("GITHUB_EVENT_NAME", DISPATCH),
                    ("STRATALINT_CACHE_SOURCE_VALIDATED", valid),
                ];
                if valid == "true" {
                    reads.extend([
                        ("GITHUB_REF", "refs/heads/custom"),
                        ("STRATALINT_CACHE_CHECKED_OUT_SHA", SHA),
                        ("GITHUB_WORKFLOW_REF", workflow.as_str()),
                        ("GITHUB_REPOSITORY", repo),
                    ]);
                }
                reads.extend([
                    ("GITHUB_REF_PROTECTED", "true"),
                    ("STRATALINT_CACHE_WRITES", "true"),
                    ("GITHUB_EVENT_NAME", DISPATCH),
                ]);
                let mut io = Inputs(reads.into_iter());
                assert_eq!(authorize_run(&mut io, "custom"), (REF.into(), "release-none".into(), valid == "true", expected));
                assert_eq!(io.0.len(), 0);
            }
        }

        #[test]
        fn restore_checks_report_digest_before_removing_only_that_key() -> Result<()> {
            let valid = "abcde321".repeat(8);
            let mut record = json!({"entries":{"report":valid,"report-x":valid,"a":valid}});
            let all = entries::<Native>(&record, false)?;
            let restored = entries::<Native>(&record, true)?;
            assert_eq!(all.len(), 3);
            assert_eq!(all["report"], valid);
            assert_eq!(restored, Entries::from([("a".into(), valid.clone()), ("report-x".into(), valid.clone())]));
            for bad in ["0".repeat(63), "0".repeat(65), valid.to_uppercase(), "g".repeat(64)] {
                record["entries"]["report"] = json!(bad);
                for restore in [true, false] {
                    assert_eq!(entries::<Native>(&record, restore).unwrap_err().to_string(), "invalid checkpoint digest");
                }
            }
            Ok(())
        }

        #[test]
        fn entries_decode_the_whole_map_and_keep_empty_restores() -> Result<()> {
            let report = json!({"entries":{"report":"0".repeat(64)}});
            assert!(entries::<Native>(&report, true)?.is_empty());
            assert!(entries::<Native>(&json!({"entries":{}}), false)?.is_empty());
            for record in [json!(null), json!({"entries":[]}), json!({"entries":{"a":"?", "b":3}})] {
                let e = entries::<Native>(&record, true).unwrap_err();
                assert!(e.is::<serde_json::Error>());
            }
            Ok(())
        }

        #[test]
        fn resume_requires_both_unmodified_binding_and_owner_values() {
            let binding = json!({"source_commit":"a","verification":{"run":"3"}});
            let owner = json!({"run":"3","attempt":"1"});
            let record = json!({"state":"resume","binding":binding,"owner":owner,"extra":1});
            assert!(matches::<Native>(&record, &binding, &owner));
            for field in ["state", "binding", "owner"] {
                let mut changed = record.clone();
                changed[field] = json!(null);
                assert!(!matches::<Native>(&changed, &binding, &owner));
            }
            assert!(!matches::<Native>(&json!({"state":"RESUME"}), &Value::Null, &Value::Null));
            assert!(matches::<Native>(&json!({"state":"resume"}), &Value::Null, &Value::Null));
        }

        fn request(run: &str, attempt: &str) -> Value {
            let owner = json!({"run":"17","attempt":"0003","ref":REF,"commit":SHA,"other":5});
            let binding = json!({"source_commit":SHA,"verification":{"run":"17","scenario":"release-none"},"x":1});
            let mut prior = json!({"owner":owner,"binding":binding,"state":"resume","entries":{"a":"1".repeat(64)}});
            prior["owner"]["run"] = json!(run);
            prior["owner"]["attempt"] = json!(attempt);
            prior["binding"]["verification"]["run"] = json!(run);
            json!({"owner":owner,"binding":binding,"previous":prior,"previous_run":run,"previous_attempt":attempt})
        }

        fn check(req: &Value, manual: bool, restoring: bool) -> std::result::Result<(), String> {
            check_history::<Native>(req, REF, "release-none", "17", "0003", manual, restoring)
                .map_err(|e| e.to_string())
        }

        #[test]
        fn history_requires_earlier_same_run_or_validated_manual_cross_run() {
            for (run, attempt, manual, ok) in [
                ("17", "2", false, true), ("17", "3", true, false), ("17", "4", false, false),
                ("17", "02", false, false), ("17", "0", true, false), ("017", "1", true, false),
                ("18", "9", false, false), ("18", "9", true, true), ("0", "1", true, false),
            ] {
                let req = request(run, attempt);
                for restore in [true, false] {
                    assert_eq!(check(&req, manual, restore).is_ok(), ok, "{run} {attempt} {manual}");
                }
            }
            let mut req = request("17", "1");
            req["previous"] = Value::Null;
            assert!(check(&req, false, false).is_ok());
            assert!(check(&req, true, true).is_err());
            req["has_previous"] = json!(true);
            assert!(check(&req, false, false).is_err());
            req["has_previous"] = json!("true");
            assert!(check(&req, false, false).is_ok());
        }

        #[test]
        fn history_keeps_current_source_errors_before_missing_prior_fields_and_bad_digests() {
            let mut req = request("17", "2");
            req["previous_attempt"] = Value::Null;
            req["previous_run"] = Value::Null;
            req["previous"]["owner"] = Value::Null;
            req["previous"]["entries"]["a"] = json!("?");
            for path in ["/binding/verification/scenario", "/binding/verification/run",
                "/owner/run", "/owner/attempt", "/owner/ref", "/owner/commit", "/binding/source_commit"] {
                let mut bad = req.clone();
                *bad.pointer_mut(path).unwrap() = json!("other");
                assert_eq!(check(&bad, false, true).unwrap_err(), "checkpoint source observation mismatch");
            }
            assert_eq!(check(&req, false, true).unwrap_err(), "missing previous run");
            req["previous_run"] = json!("17");
            assert_eq!(check(&req, false, true).unwrap_err(), "missing previous attempt");
            req["previous_attempt"] = json!("2");
            assert_eq!(check(&req, false, true).unwrap_err(), "invalid checkpoint digest");
        }

        #[test]
        fn previous_rewrites_only_run_and_attempt_and_requires_nonempty_entries() {
            let req = request("7", "1");
            assert!(check(&req, true, true).is_ok());
            for path in ["/binding/x", "/binding/source_commit", "/binding/verification/run",
                "/owner/run", "/owner/attempt", "/owner/other", "/state", "/entries"] {
                let mut bad = req.clone();
                *bad["previous"].pointer_mut(path).unwrap() = json!({});
                assert_eq!(check(&bad, true, true).unwrap_err(),
                    "cold Release checkpoint has a different run or attempt", "{path}");
            }
        }

        #[test]
        fn restore_requires_each_selected_key_and_digest_even_when_digests_repeat() -> Result<()> {
            let mut req = request("17", "1");
            let d = "0".repeat(64);
            req["previous"]["entries"] = json!({"a":d,"b":d,"report":"f".repeat(64)});
            let selected = entries::<Native>(&req["previous"], true)?;
            let staged = json!({"verified":selected,"record":null});
            let checked = checked_material::<Native>(&req, &staged, &selected, true, true)?;
            assert_eq!(checked, selected);
            assert_eq!(checked.len(), 2);
            for wrong in [json!({"a":d}), json!({"a":d,"b":"X"}), json!({"a":d,"c":d}),
                json!({"a":d,"b":d,"report":d})] {
                let response = json!({"verified":wrong});
                let error = checked_material::<Native>(&req, &response, &selected, true, true).unwrap_err();
                assert_eq!(error.to_string(), "cold Release checkpoint artifact is missing verified shard material");
            }
            assert!(checked_material::<Native>(&req, &staged, &Entries::new(), true, true).is_err());
            Ok(())
        }

        #[test]
        fn pack_binds_current_record_and_requires_nonempty_material_but_restore_allows_empty() -> Result<()> {
            let mut req = request("17", "2");
            req["previous"]["entries"] = json!({"report":"1".repeat(64)});
            let selected = Entries::new();
            let empty = json!({"verified":{}});
            assert!(checked_material::<Native>(&req, &empty, &selected, true, true)?.is_empty());
            let mut staged = json!({"record":{"owner":req["owner"],"state":"resume",
                "binding":req["binding"],"entries":{}},"verified":{}});
            let check = |s:&Value, allow| checked_material::<Native>(&req, s, &selected, allow, false);
            assert_eq!(check(&staged, true).unwrap_err().to_string(),
                "cold Release checkpoint contains no verified shard material");
            staged["record"]["entries"]["report"] = json!("0".repeat(64));
            staged["verified"] = staged["record"]["entries"].clone();
            assert_eq!(check(&staged, true)?["report"], "0".repeat(64));
            assert!(check(&staged, false).is_err());
            staged["record"]["owner"]["attempt"] = json!("2");
            assert!(check(&staged, true).is_err());
            Ok(())
        }

        #[test]
        fn record_digest_fails_before_verified_decode_and_identity() {
            let req = request("17", "1");
            let mut staged = json!({"record":{"entries":{"a":""}},"verified":false});
            let check = |s:&Value| checked_material::<Native>(&req, s, &Entries::new(), true, false);
            assert_eq!(check(&staged).unwrap_err().to_string(), "invalid checkpoint digest");
            staged["record"]["entries"]["a"] = json!("a".repeat(64));
            assert!(check(&staged).unwrap_err().is::<serde_json::Error>());
        }

        fn push_inputs(allow: bool, request: bool) -> Inputs<'static> {
            let mut reads = vec![
                ("GITHUB_REF", REF),
                ("STRATALINT_SHARD_VERIFICATION", "release-none"),
                ("STRATALINT_CACHE_SOURCE_REF", ""),
                ("STRATALINT_CACHE_SOURCE_COMMIT", ""),
                ("GITHUB_EVENT_NAME", "push"),
                ("GITHUB_REF_PROTECTED", if allow { "true" } else { "" }),
                ("STRATALINT_CACHE_WRITES", "true"),
                ("GITHUB_EVENT_NAME", "push"),
            ];
            if request {
                reads.extend([("GITHUB_RUN_ID", "17"), ("GITHUB_RUN_ATTEMPT", "0003")]);
            }
            Inputs(reads.into_iter())
        }

        fn wire(req: &Value, staged: &Value, ack: &Value) -> Vec<u8> {
            format!("{req}\n{staged}\n{ack}\n").into_bytes()
        }

        #[test]
        fn dialogue_restores_all_logical_keys_before_counting_distinct_digests() -> Result<()> {
            let mut req = request("17", "1");
            let d = "f".repeat(64);
            let selected = json!({"a":d,"b":d,"c":"2".repeat(64)});
            req["previous"]["entries"] = selected.clone();
            req["previous"]["entries"]["report"] = json!("7".repeat(64));
            let staged = json!({"verified":selected});
            let input = wire(&req, &staged, &json!({"committed":true}));
            let mut h = Streams(input.as_slice(), Vec::new());
            let mut io = push_inputs(true, true);
            let count = sequence::<Native, _, _>(&mut io, &mut h, "custom", true)?;
            assert_eq!(count, 2);
            assert!(h.0.is_empty());
            assert_eq!(io.0.len(), 0);
            assert_eq!(h.1, format!("{{\"command\":\"stage\",\"entries\":{selected}}}\n{{\"command\":\"commit\"}}\n").as_bytes());
            Ok(())
        }

        #[test]
        fn dialogue_packs_empty_selection_and_requires_a_boolean_ack_after_commit() {
            let mut req = request("17", "1");
            req["previous"] = Value::Null;
            let entries = json!({"x":"f".repeat(64)});
            let staged = json!({"verified":entries,"record":{
                "state":"resume","binding":req["binding"],"owner":req["owner"],"entries":entries}});
            for ack in [json!(true), json!(false), json!("true"), Value::Null] {
                let input = wire(&req, &staged, &json!({"committed":ack}));
                let mut h = Streams(input.as_slice(), Vec::new());
                let count = sequence::<Native, _, _>(&mut push_inputs(true, true), &mut h, "custom", false);
                if ack == true {
                    assert_eq!(count.unwrap(), 1);
                } else {
                    assert_eq!(count.unwrap_err().to_string(), "checkpoint commit failed");
                }
                assert_eq!(h.1, b"{\"command\":\"stage\",\"entries\":{}}\n{\"command\":\"commit\"}\n");
            }
        }

        struct StopAt(usize, usize, Vec<Value>);
        impl Channel<Native> for StopAt {
            fn receive(&mut self) -> Result<Value> {
                self.0 += 1;
                if self.0 == self.1 {
                    return Err("read".into());
                }
                assert!(self.0 < self.1);
                Ok(self.2.remove(0))
            }
            fn send(&mut self, v: &Value) -> Result<()> {
                self.0 += 1;
                assert_eq!(v["command"], if self.0 == 2 { "stage" } else { "commit" });
                if self.0 == self.1 {
                    return Err("write".into());
                }
                assert!(self.0 < self.1);
                Ok(())
            }
        }

        #[test]
        fn dialogue_stops_before_any_unauthorized_io_and_at_each_failed_exchange() {
            let mut none = StopAt(0, 0, vec![]);
            let denied = sequence::<Native, _, _>(&mut push_inputs(false, false), &mut none, "custom", true);
            assert_eq!(denied.unwrap_err().to_string(), "checkpoint artifacts require a protected cold Release verification run");
            assert_eq!(none.0, 0);
            let req = request("17", "1");
            let staged = json!({"verified":req["previous"]["entries"]});
            for i in 1..=5 {
                let mut io = push_inputs(true, i != 1);
                let mut h = StopAt(0, i, vec![req.clone(), staged.clone()]);
                let failure = sequence::<Native, _, _>(&mut io, &mut h, "custom", true).unwrap_err();
                assert_eq!(failure.to_string(), if i % 2 == 0 { "write" } else { "read" });
                assert_eq!(h.0, i);
                assert_eq!(io.0.len(), 0);
            }
            let mut h = StopAt(0, 6, vec![req, json!({"verified":{}})]);
            assert!(sequence::<Native, _, _>(&mut push_inputs(true, true), &mut h, "custom", true).is_err());
            assert_eq!(h.0, 3);
        }
    }
}
