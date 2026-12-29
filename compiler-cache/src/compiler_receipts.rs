//! Bind the physical compiler layout to concrete outputs of the dependency graph.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size > 0 && valid_hex(id@) && valid_hex(digest@))
))]
fn address(id: &[u8], digest: &[u8], size: u64) -> bool {
    size > 0 && lowercase_hex(id, 64) && lowercase_hex(digest, 64)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (matches_plan && addressed && version_len > 0)
))]
fn valid_result(matches_plan: bool, addressed: bool, version_len: usize) -> bool {
    matches_plan && addressed && version_len > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (assigned > 0 && distinct == assigned && returned == assigned && matched)
))]
fn exact_batch(assigned: usize, distinct: usize, returned: usize, matched: bool) -> bool {
    assigned > 0 && distinct == assigned && returned == assigned && matched
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected@ == actual@ && complete && members>0)
))]
fn usable_origin(expected: &[u8], actual: &[u8], complete: bool, members: usize) -> bool {
    complete && members > 0 && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(chosen => ensures
    physical.is_some() ==> chosen == physical,
    physical.is_none() ==> chosen == cached
))]
fn prefer_physical<T>(physical: Option<T>, cached: Option<T>) -> Option<T> {
    match physical {
        Some(output) => Some(output),
        None => cached,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (known && !duplicate && selected==required)
))]
fn ready(known: bool, duplicate: bool, selected: usize, required: usize) -> bool {
    known && !duplicate && selected == required
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (regular && named && size>0 && size<=134217728)
))]
pub(crate) fn manifest_allowed(regular: bool, named: bool, size: u64) -> bool {
    regular && named && size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == (remaining < prior)))]
fn contributes(prior: usize, remaining: usize) -> bool {
    remaining < prior
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (first<=part && (part as int) < (first as int)+8)
))]
fn reserved(first: u64, part: u64) -> bool {
    first <= part && part - first < 8
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (same && bound && remaining < before)
))]
fn accepts_part(same: bool, bound: bool, before: usize, remaining: usize) -> bool {
    same && bound && contributes(before, remaining)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && identity && available==required)
))]
fn admit_task(unique: bool, identity: bool, available: usize, required: usize) -> bool {
    unique && identity && available == required
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (index < count)
))]
fn valid_index(index: usize, count: usize) -> bool {
    index < count
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires identity.requires(()), available.requires(()),
    ensures
        out == Ok::<bool, E>(true) ==> !complete && available.ensures((), Ok(true))
            && exists|id: String| #[trigger] identity.ensures((), Ok(id)) && id@ == key@,
        complete ==> out == Ok::<bool, E>(false),
        out matches Err(e) ==> identity.ensures((), Err(e)) || available.ensures((), Err(e)),
))]
fn pending<E, I, A>(complete: bool, key: &str, identity: I, available: A) -> Result<bool, E>
where
    I: FnOnce() -> Result<String, E>,
    A: FnOnce() -> Result<bool, E>,
{
    Ok(!complete && identity()?.as_str() == key && available()?)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires forall|key: &str| #[trigger] contains.requires((key,)),
    ensures
        ok ==> forall|i: int| 0 <= i < keys.len() ==>
            #[trigger] contains.ensures((keys@[i],), true),
        !ok ==> exists|i: int| 0 <= i < keys.len()
            && #[trigger] contains.ensures((keys@[i],), false),
))]
fn contains_all<F: Fn(&str) -> bool>(keys: &[&str], contains: F) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= keys.len(),
            forall|key: &str| #[trigger] contains.requires((key,)),
            forall|j: int| 0 <= j < i ==> #[trigger] contains.ensures((keys@[j],), true),
        decreases keys.len() - i,
    ))]
    while i < keys.len() {
        if !contains(keys[i]) {
            return false;
        }
        i += 1;
    }
    true
}

// Keep the five original comparisons short-circuiting and in wire order.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires equal.requires(()),
    ensures match expected_null {
        Some(false) => equal.ensures((),ok),
        _ => !ok,
    },
))]
fn planned_value(expected_null: Option<bool>, equal: impl FnOnce() -> bool) -> bool {
    matches!(expected_null, Some(false)) && equal()
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires forall|name: &str| #[trigger] matches.requires((name,)),
    ensures ok ==> matches.ensures(("key",), true)
        && matches.ensures(("asset",), true)
        && matches.ensures(("fingerprint",), true)
        && matches.ensures(("members",), true)
        && matches.ensures(("artifact_kind",), true),
    !ok ==> matches.ensures(("key",), false)
        || matches.ensures(("asset",), false)
        || matches.ensures(("fingerprint",), false)
        || matches.ensures(("members",), false)
        || matches.ensures(("artifact_kind",), false),
))]
fn planned_fields<F: Fn(&str) -> bool>(matches: F) -> bool {
    matches("key")
        && matches("asset")
        && matches("fingerprint")
        && matches("members")
        && matches("artifact_kind")
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires units.requires(()), shards.requires(()),
        forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures
        out is Ok ==> assigned > 0 && (
            (phase@ == "units"@ && units.ensures((), Ok((assigned, assigned, true))))
            || (phase@ == "shards"@ && shards.ensures((), Ok((assigned, assigned, 1usize, true))))),
        out matches Err(e) ==>
            (phase@ == "units"@ && units.ensures((), Err(e)))
            || (phase@ == "shards"@ && shards.ensures((), Err(e)))
            || error.ensures(("unknown compiler phase",), e)
            || error.ensures(("compiler result differs from assigned batch",), e),
))]
fn assigned_batch<E, U, S, F>(
    phase: &str,
    assigned: usize,
    units: U,
    shards: S,
    error: F,
) -> Result<(), E>
where
    U: FnOnce() -> Result<(usize, usize, bool), E>,
    S: FnOnce() -> Result<(usize, usize, usize, bool), E>,
    F: FnOnce(&'static str) -> E,
{
    let valid = if phase == "units" {
        let (distinct, returned, matched) = units()?;
        exact_batch(assigned, distinct, returned, matched)
    } else if phase == "shards" {
        let (distinct, returned, fields, ordered) = shards()?;
        exact_batch(assigned, distinct, returned, fields == 1 && ordered)
    } else {
        return Err(error("unknown compiler phase"));
    };
    if !valid {
        return Err(error("compiler result differs from assigned batch"));
    }
    Ok(())
}

// For v2 receipts the tag is consulted only outside Actions Cache. In
// particular, missing part metadata never changes a cache hit into a failure.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires part.requires(()), forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures
        out is Ok ==> actual@ == key@ && (version@ == "actions-cache"@
            || exists|pair: (u64,u64)| #[trigger] part.ensures((), Ok(pair))
                && pair.0 <= pair.1 < pair.0 as int + 8),
        actual@ == key@ && version@ == "actions-cache"@ ==> out is Ok,
        out matches Err(e) ==> if actual@ != key@ {
            error.ensures(("compiler receipt differs from planned inputs",),e)
        } else {
            version@ != "actions-cache"@ &&
                (part.ensures((),Err(e)) ||
                    (error.ensures(("compiler receipt outside reserved range",),e)
                        && exists|pair:(u64,u64)| #[trigger] part.ensures((),Ok(pair))
                            && !(pair.0 <= pair.1 < pair.0 as int + 8)))
        },
))]
fn receipt_source<E, P, F>(
    actual: &str,
    key: &str,
    version: &str,
    part: P,
    error: F,
) -> Result<(), E>
where
    P: FnOnce() -> Result<(u64, u64), E>,
    F: FnOnce(&'static str) -> E,
{
    if actual != key {
        return Err(error("compiler receipt differs from planned inputs"));
    }
    if version != "actions-cache" {
        let (first, n) = part()?;
        if !reserved(first, n) {
            return Err(error("compiler receipt outside reserved range"));
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (version@ == "actions-cache"@ && id@.len() == 64 &&
        forall|i: int| 0 <= i < 64 ==>
            (('0' as u8) <= (#[trigger] id@[i]) <= ('9' as u8)
             || ('a' as u8) <= id@[i] <= ('f' as u8))),
))]
fn worker_address(version: &str, id: &[u8]) -> bool {
    version == "actions-cache" && lowercase_hex(id, 64)
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::prophetic]
    spec fn parent_matches<T, E, C: Fn(&T) -> Result<String, E>>(
        rows: Seq<(T, &str)>, checkpoint: C, i: int,
    ) -> bool {
        exists|id: String| #[trigger] checkpoint.ensures((&rows[i].0,), Ok(id))
            && id@ == rows[i].1@
    }

    #[verifier::prophetic]
    spec fn parent_failure<T, E, C: Fn(&T) -> Result<String, E>, F: FnOnce() -> E>(
        rows: Seq<(T, &str)>, checkpoint: C, mismatch: F, i: int, result: Result<(), E>,
    ) -> bool {
        result matches Err(e) && 0 <= i < rows.len()
        && (forall|j: int| 0 <= j < i ==> #[trigger] parent_matches::<T,E,C>(rows,checkpoint,j))
        && (checkpoint.ensures((&rows[i].0,), Err(e))
            || (mismatch.ensures((), e)
                && exists|id: String| #[trigger] checkpoint.ensures((&rows[i].0,), Ok(id))
                    && id@ != rows[i].1@))
    }
}

// Run only after all rows are available. Every v3 receipt must bind the
// recomputed parent checkpoint, regardless of the incoming JSON key order.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|item: &T| #[trigger] checkpoint.requires((item,)),
        mismatch.requires(()),
    ensures
        out is Ok ==> forall|i: int| 0 <= i < rows.len() ==>
            #[trigger] parent_matches::<T,E,C>(rows@,checkpoint,i),
        out is Err ==> exists|i: int| #[trigger] parent_failure(rows@,checkpoint,mismatch,i,out),
))]
fn bind_parents<T, E, C, F>(rows: &[(T, &str)], checkpoint: C, mismatch: F) -> Result<(), E>
where
    C: Fn(&T) -> Result<String, E>,
    F: FnOnce() -> E,
{
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
            forall|item: &T| #[trigger] checkpoint.requires((item,)),
            mismatch.requires(()),
            forall|j: int| 0 <= j < i ==>
                #[trigger] parent_matches::<T,E,C>(rows@,checkpoint,j),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let computed = match checkpoint(&rows[i].0) {
            Ok(id) => id,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(parent_failure(rows@,checkpoint,mismatch,i as int,Err(e)));
                }
                return Err(e);
            }
        };
        if rows[i].1 != computed.as_str() {
            let e = mismatch();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(checkpoint.ensures((&rows@[i as int].0,), Ok(computed)));
                assert(parent_failure(rows@,checkpoint,mismatch,i as int,Err(e)));
            }
            return Err(e);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(checkpoint.ensures((&rows@[i as int].0,), Ok(computed)));
            assert(parent_matches::<T,E,C>(rows@, checkpoint, i as int));
        }
        i += 1;
    }
    Ok(())
}

// The original zlib bitset is little endian within each byte. Sort and
// deduplicate the selected borrowed names only after checking the entire mask.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn marked(input: Seq<u8>, j: int) -> bool {
        input[j / 8] & (1u8 << ((j % 8) as usize)) != 0u8
    }

    spec fn selected_prefix<'a>(input: Seq<u8>, names: Seq<&'a str>, count: nat) -> Seq<&'a str>
        decreases count
    {
        if count == 0 { Seq::empty() }
        else {
            let j = count - 1;
            let prior = selected_prefix(input, names, j as nat);
            if marked(input, j) { prior.push(names[j]) } else { prior }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit as int == (count as int + 7) / 8,
    limit < u64::MAX,
))]
fn scope_limit(count: usize) -> u64 {
    (count / 8) as u64 + if count % 8 == 0 { 0 } else { 1 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out matches Ok(selected) ==> selected@ == selected_prefix(bytes@, names@, bytes@.len() * 8),
    (out is Ok) == (bytes@.len() <= (names@.len() + 7) / 8
        && forall|j: int| names@.len() <= j < bytes@.len() * 8 ==> !(#[trigger] marked(bytes@, j))),
))]
fn scope_members<'a>(bytes: &[u8], names: &[&'a str]) -> Result<Vec<&'a str>, &'static str> {
    if bytes.len() as u64 > scope_limit(names.len()) {
        return Err("compiler restore scope exceeds module count");
    }
    let mut selected = Vec::new();
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), bytes@.len() <= (names@.len()+7)/8,
            names@.len() <= usize::MAX,
            selected@ == selected_prefix(bytes@, names@, i as nat * 8),
            forall|j: int| names@.len() <= j < i * 8 ==> !(#[trigger] marked(bytes@, j)),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let mut bit = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i < bytes.len(), bytes@.len() <= (names@.len()+7)/8, bit <= 8,
                names@.len() <= usize::MAX,
                selected@ == selected_prefix(bytes@, names@, i as nat * 8 + bit as nat),
                forall|j: int| names@.len() <= j < i * 8 + bit ==> !(#[trigger] marked(bytes@, j)),
            decreases 8 - bit,
        ))]
        while bit < 8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert((8*i + bit) / 8 == i);
                assert((8*i + bit) % 8 == bit);
                assert(usize::MAX == u32::MAX || usize::MAX == u64::MAX);
                assert(usize::MAX % 8 == 7);
                assert(i <= usize::MAX / 8);
                assert(8 * i + bit <= usize::MAX);
            }
            if bytes[i] & (1u8 << bit) != 0 {
                let index = 8 * i + bit;
                if !valid_index(index, names.len()) {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(marked(bytes@,index as int)); }
                    return Err("compiler restore bit outside module table");
                }
                selected.push(names[index]);
            }
            bit += 1;
        }
        i += 1;
    }
    Ok(selected)
}

type Inventory = std::collections::BTreeMap<String, String>;

// Keep the existing serde_json::Value and native ordered maps and sets.
// The proof relies on these field projections and std collection operations.
#[cfg(verus_keep_ghost)]
verus! {
    trait ReceiptFields: Sized {
        fn member_count(rows: &Members) -> (n: usize)
            ensures n == rows@.len();
        fn remove_member(rows: &mut Members, name: &str)
            ensures final(rows)@ == old(rows)@.remove(name);
        spec fn fields(&self) -> (Option<&str>, Option<&str>, u64);
        fn cache_fields(&self) -> (r: (Option<&str>, Option<&str>, u64))
            ensures r == self.fields();
        fn insert_first(rows: &mut Inventory, id: &str, digest: &str)
            ensures contents(final(rows)@) == keep_first(contents(old(rows)@), id@, digest@);
    }

    spec fn contents(m: Map<String,String>) -> Map<Seq<char>,Seq<char>> {
        Map::new(
            m.dom().map(|s: String| s@),
            |k: Seq<char>| m[choose|s: String| #[trigger] m.contains_key(s) && s@ == k]@,
        )
    }

    spec fn keep_first(prior: Map<Seq<char>,Seq<char>>, id: Seq<char>, digest: Seq<char>)
        -> Map<Seq<char>,Seq<char>>
    {
        if prior.contains_key(id) { prior } else { prior.insert(id,digest) }
    }

    spec fn valid_hex(bytes: Seq<u8>) -> bool {
        bytes.len() == 64 && forall|i: int| 0 <= i < 64 ==>
            (48 <= (#[trigger] bytes[i]) <= 57 || 97 <= bytes[i] <= 102)
    }

    spec fn before<T: ReceiptFields>(items: Seq<T>, count: nat) -> Map<Seq<char>,Seq<char>>
        decreases count
    {
        if count == 0 { Map::empty() } else {
            let prior = before(items, (count-1) as nat);
            match items[count-1].fields() {
                (Some(id), Some(digest), _) => keep_first(prior, id@, digest@),
                _ => prior,
            }
        }
    }

    spec fn addressable<T: ReceiptFields>(item: T) -> bool {
        match item.fields() {
            (Some(id), Some(digest), size) => size > 0
                && valid_hex(id.spec_bytes()) && valid_hex(digest.spec_bytes()),
            _ => false,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
trait ReceiptFields: Sized {
    fn member_count(rows: &Members) -> usize;
    fn remove_member(rows: &mut Members, name: &str);
    fn cache_fields(&self) -> (Option<&str>, Option<&str>, u64);
    fn insert_first(rows: &mut Inventory, id: &str, digest: &str);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out is Ok) == (forall|j: int| 0 <= j < items.len() ==> addressable(#[trigger] items@[j])),
    out matches Ok(rows) ==> contents(rows@) == before(items@, items@.len()),
))]
fn read_inventory<T: ReceiptFields>(items: &[T]) -> Result<Inventory, &'static str> {
    let mut rows = Inventory::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(rows@ == Map::<String, String>::empty());
        assert(contents(rows@) == Map::<Seq<char>,Seq<char>>::empty());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(), contents(rows@) == before(items@, i as nat),
            forall|j: int| 0 <= j < i ==> addressable(#[trigger] items@[j]),
        decreases items.len() - i,
    ))]
    while i < items.len() {
        let (id, digest, size) = items[i].cache_fields();
        let Some(id) = id else {
            return Err("invalid compiler id");
        };
        let Some(digest) = digest else {
            return Err("invalid compiler sha256");
        };
        if !address(id.as_bytes(), digest.as_bytes(), size) {
            return Err("invalid compiler cache address");
        }
        T::insert_first(&mut rows, id, digest);
        i += 1;
    }
    Ok(rows)
}

// Preserve the parser's own empty and overflow errors. The leading-zero
// and ASCII checks run before std's parser as in the original release reader.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((s@.len() == 0 || s@[0] != 48) &&
        forall|i: int| 0 <= i < s.len() ==> 48 <= (#[trigger] s@[i]) <= 57),
))]
fn part_digits(s: &[u8]) -> bool {
    if !s.is_empty() && s[0] == b'0' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(), s@.len() == 0 || s@[0] != 48,
            forall|j: int| 0 <= j < i ==> 48 <= (#[trigger] s@[j]) <= 57,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        if s[i] < b'0' || s[i] > b'9' {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|suffix: &str| #[trigger] parse.requires((suffix,)),
        invalid.requires(()),
    ensures out matches Ok(n) ==> n >= 2 && suffix is Some &&
        parse.ensures((suffix->Some_0,), Ok(n)) &&
        (suffix->Some_0.spec_bytes().len() == 0 || suffix->Some_0.spec_bytes()[0] != 48) &&
        (forall|i: int| 0 <= i < suffix->Some_0.spec_bytes().len()
            ==> 48 <= (#[trigger] suffix->Some_0.spec_bytes()[i]) <= 57),
))]
fn part_number<E, P, F>(suffix: Option<&str>, parse: P, invalid: F) -> Result<u64, E>
where
    P: FnOnce(&str) -> Result<u64, E>,
    F: FnOnce() -> E,
{
    let Some(s) = suffix else {
        return Err(invalid());
    };
    if !part_digits(s.as_bytes()) {
        return Err(invalid());
    }
    let n = parse(s)?;
    if n < 2 {
        return Err(invalid());
    }
    Ok(n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires parse.requires(()), read.requires(()), invalid.requires(()),
    ensures out matches Ok((sha,size)) ==> size > 0 && valid_hex(sha.spec_bytes())
        && read.ensures((), Ok((sha,size)))
        && (tag@ == base@ || exists|n: u64| #[trigger] parse.ensures((), Ok(n))),
))]
fn physical_metadata<'a, E, P, R, F>(
    tag: &str,
    base: &str,
    parse: P,
    read: R,
    invalid: F,
) -> Result<(&'a str, u64), E>
where
    P: FnOnce() -> Result<u64, E>,
    R: FnOnce() -> Result<(&'a str, u64), E>,
    F: FnOnce() -> E,
{
    if tag != base {
        parse()?;
    }
    let (sha, size) = read()?;
    if !lowercase_hex(sha.as_bytes(), 64) || size == 0 {
        return Err(invalid());
    }
    Ok((sha, size))
}

type Members<'a> = std::collections::BTreeSet<&'a str>;

#[cfg(verus_keep_ghost)]
verus! {
    spec fn remove_prefix<'a>(initial: Set<&'a str>, names: Seq<&str>, n: nat) -> Set<&'a str>
        decreases n
    {
        if n == 0 { initial }
        else { remove_prefix(initial, names, (n-1) as nat).remove(names[n-1]) }
    }

    #[verifier::prophetic]
    spec fn chain<'a, T, E, C: Fn(Members<'a>, &T) -> Result<(Members<'a>, bool, bool), E>>(
        step: C, parts: Seq<T>, sets: Seq<Members<'a>>, n: nat,
    ) -> bool {
        sets.len() == n + 1 && forall|j: int| 0 <= j < n ==>
            step.ensures((sets[j], &parts[j]), Ok((#[trigger] sets[j+1], true, true)))
            && sets[j+1]@.len() < sets[j]@.len()
    }

    #[verifier::prophetic]
    spec fn covered<'a, T, E, C: Fn(Members<'a>, &T) -> Result<(Members<'a>, bool, bool), E>>(
        step: C, parts: Seq<T>, initial: Members<'a>, remaining: Members<'a>, n: nat,
    ) -> bool {
        exists|sets: Seq<Members<'a>>| #[trigger] chain::<T,E,C>(step, parts, sets, n)
            && sets[0] == initial && sets[n as int] == remaining
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(remaining)@ == remove_prefix(old(remaining)@, names@, names@.len()),
))]
fn remove_members<T: ReceiptFields>(remaining: &mut Members<'_>, names: &[&str]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(),
            remaining@ == remove_prefix(old(remaining)@, names@, i as nat),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        T::remove_member(remaining, names[i]);
        i += 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|set: Members<'a>, item: &T| #[trigger] step.requires((set, item)),
        forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures out is Ok ==> 0 < parts.len() <= initial@.len()
        && exists|last: Members<'a>| last@.len() == 0 &&
            #[trigger] covered::<T,E,C>(step, parts@, initial, last, parts@.len()),
))]
fn physical_cover<'a, T: ReceiptFields, E, C, F>(
    parts: &[T],
    initial: Members<'a>,
    step: C,
    error: F,
) -> Result<(), E>
where
    C: Fn(Members<'a>, &T) -> Result<(Members<'a>, bool, bool), E>,
    F: Fn(&'static str) -> E,
{
    if parts.is_empty() {
        return Err(error("empty physical receipt"));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(chain::<T,E,C>(step, parts@, seq![initial], 0));
        assert(covered::<T,E,C>(step, parts@, initial, initial, 0));
    }
    let mut remaining = initial;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= parts.len(), parts.len() > 0,
            remaining@.len() + i <= initial@.len(),
            covered::<T,E,C>(step, parts@, initial, remaining, i as nat),
            forall|set: Members<'a>, item: &T| #[trigger] step.requires((set, item)),
            forall|msg: &str| #[trigger] error.requires((msg,)),
        decreases parts.len() - i,
    ))]
    while i < parts.len() {
        let before = T::member_count(&remaining);
        let (next, same, bound) = step(remaining, &parts[i])?;
        if !accepts_part(same, bound, before, T::member_count(&next)) {
            return Err(error("physical receipt does not match compiler unit"));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let sets = choose|sets: Seq<Members<'a>>|
                #[trigger] chain::<T,E,C>(step, parts@, sets, i as nat) &&
                sets[0] == initial && sets[i as int] == remaining;
            assert(step.ensures((remaining, &parts@[i as int]), Ok((next, true, true))));
            assert(chain::<T,E,C>(step, parts@, sets.push(next), i as nat + 1));
            assert(covered::<T,E,C>(step, parts@, initial, next, i as nat + 1));
        }
        remaining = next;
        i += 1;
    }
    if T::member_count(&remaining) != 0 {
        return Err(error("incomplete physical compiler receipt"));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out is Ok) == valid_hex(digest.spec_bytes()),
    out matches Ok(sha) ==> sha == digest,
    out is Err ==> out == Err::<&str,&str>("invalid compiler seed digest"),
))]
fn seed_digest(digest: &str) -> Result<&str, &'static str> {
    if !lowercase_hex(digest.as_bytes(), 64) {
        return Err("invalid compiler seed digest");
    }
    Ok(digest)
}

// A physical archive always starts with the original bounded member manifest.
// Its compressed input and its tar header are independent of v2 plan sizing.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires read.requires(()), forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures out matches Ok(bytes) ==> regular && named && 0 < size <= 134217728
        && read.ensures((), Ok(bytes)) && bytes@.len() == size,
        !(regular && named && 0 < size <= 134217728) ==> out is Err,
))]
fn manifest_entry<E, R, F>(
    regular: bool,
    named: bool,
    size: u64,
    read: R,
    error: F,
) -> Result<Vec<u8>, E>
where
    R: FnOnce() -> Result<Vec<u8>, E>,
    F: Fn(&'static str) -> E,
{
    if !manifest_allowed(regular, named, size) {
        return Err(error("invalid physical compiler member manifest"));
    }
    let bytes = read()?;
    if bytes.len() as u64 != size {
        return Err(error("incomplete physical compiler member manifest"));
    }
    Ok(bytes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out is Ok) == object,
    out matches Ok(value) ==> value == assembly,
    !object ==> out == Err::<T,&str>("missing compiler assembly"),
))]
fn compiler_assembly<T>(assembly: T, object: bool) -> Result<T, &'static str> {
    if !object {
        return Err("missing compiler assembly");
    }
    Ok(assembly)
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::prophetic]
    spec fn ordered_names<P: Fn(&str, &str) -> bool>(names: Seq<&str>, precedes: P) -> bool {
        names.len() > 0 && forall|j:int| 0 < j < names.len() ==>
            #[trigger] precedes.ensures((names[j-1], names[j]), true)
    }

    #[verifier::prophetic]
    spec fn descriptor_accepted<'a,T,E,M,P,B>(members: M, precedes: P, build: B, value: T) -> bool
    where M: FnOnce() -> Result<Vec<&'a str>, E>,
        P: Fn(&str,&str) -> bool,
        B: FnOnce(Vec<&'a str>) -> Result<(T,usize), E>,
    {
        exists|names: Vec<&str>, width: usize| #[trigger] build.ensures((names,), Ok((value,width)))
            && width <= 512 && members.ensures((), Ok(names)) && ordered_names(names@, precedes)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires members.requires(()),
        forall|a: &str, b: &str| #[trigger] precedes.requires((a,b)),
        forall|keys: Vec<&str>| #[trigger] build.requires((keys,)),
        forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures out matches Ok(value) ==> valid_group &&
        descriptor_accepted::<T,E,M,P,B>(members, precedes, build, value),
))]
fn physical_descriptor<'a, T, E, M, P, B, F>(
    valid_group: bool,
    members: M,
    precedes: P,
    build: B,
    error: F,
) -> Result<T, E>
where
    M: FnOnce() -> Result<Vec<&'a str>, E>,
    P: Fn(&str, &str) -> bool,
    B: FnOnce(Vec<&'a str>) -> Result<(T, usize), E>,
    F: Fn(&'static str) -> E,
{
    if !valid_group {
        return Err(error("invalid physical group name"));
    }
    let names = members()?;
    if names.is_empty() {
        return Err(error("invalid physical compiler members"));
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i <= names.len(), valid_group, members.ensures((), Ok(names)),
            forall|a: &str, b: &str| #[trigger] precedes.requires((a,b)),
            forall|keys: Vec<&str>| #[trigger] build.requires((keys,)),
            forall|msg: &str| #[trigger] error.requires((msg,)),
            forall|j:int| 0 < j < i ==> #[trigger] precedes.ensures((names@[j-1], names@[j]), true),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if !precedes(names[i - 1], names[i]) {
            return Err(error("invalid physical compiler members"));
        }
        i += 1;
    }
    let (value, width) = build(names)?;
    if width > 512 {
        return Err(error("compiler key too long"));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(build.ensures((names,), Ok((value,width))));
        assert(ordered_names(names@, precedes));
        assert(descriptor_accepted::<T,E,M,P,B>(members, precedes, build, value));
    }
    Ok(value)
}

// Both loops use the original sequence: member order for the target map,
// sorted dependency order for checkpoint triples. No input may be skipped.
#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::prophetic]
    spec fn folded<'a, T, E, F: Fn(T, &'a str) -> Result<T,E>>(
        step: F, names: Seq<&'a str>, states: Seq<T>, count: nat,
    ) -> bool {
        states.len() == count + 1 && forall|j:int| 0 <= j < count ==>
            step.ensures((states[j], names[j]), Ok(#[trigger] states[j+1]))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|prior:T, name: &str| #[trigger] step.requires((prior,name)),
    ensures out matches Ok(value) ==> exists|states:Seq<T>|
        #[trigger] folded::<T,E,F>(step, names@, states, names@.len()) &&
        states[0] == initial && states[names.len() as int] == value,
        out matches Err(e) ==> exists|states:Seq<T>, j:nat| j < names.len() &&
            #[trigger] folded::<T,E,F>(step, names@, states, j) && states[0] == initial &&
            step.ensures((states[j as int],names@[j as int]), Err(e)),
))]
fn collect_inputs<'a, T, E, F>(names: &[&'a str], initial: T, step: F) -> Result<T, E>
where
    F: Fn(T, &'a str) -> Result<T, E>,
{
    #[cfg(verus_keep_ghost)]
    proof! { assert(folded::<T,E,F>(step, names@, seq![initial], 0)); }
    let mut rows = initial;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(),
            forall|prior:T, name: &str| #[trigger] step.requires((prior,name)),
            exists|states:Seq<T>| #[trigger] folded::<T,E,F>(step, names@, states, i as nat) &&
                states[0] == initial && states[i as int] == rows,
        decreases names.len() - i,
    ))]
    while i < names.len() {
        let next = step(rows, names[i])?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let states = choose|s:Seq<T>| #[trigger] folded::<T,E,F>(step, names@, s, i as nat) &&
                s[0] == initial && s[i as int] == rows;
            assert(step.ensures((rows, names@[i as int]), Ok(next)));
            assert(folded::<T,E,F>(step, names@, states.push(next), i as nat + 1));
        }
        rows = next;
        i += 1;
    }
    Ok(rows)
}

// Unit identity uses context.is_null(); pending output uses key presence.
// Explicit null therefore has a v2 identity but still gets a cache_id.
#[cfg_attr(verus_keep_ghost, verus_spec(wire =>
    requires v2.requires(()), v3.requires(()),
    ensures context_null ==> v2.ensures((), wire), !context_null ==> v3.ensures((), wire),
))]
fn identity_wire<T>(context_null: bool, v2: impl FnOnce() -> T, v3: impl FnOnce() -> T) -> T {
    if context_null { v2() } else { v3() }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires make.requires(()), invalid.requires(()),
        forall|row:T| #[trigger] bind.requires((row,)),
    ensures !eligible ==> out is Err,
        out matches Ok(row) ==> eligible && (if context_present {
            exists|base:T| #[trigger] bind.ensures((base,), Ok(row)) && make.ensures((), Ok(base))
        } else { make.ensures((), Ok(row)) }),
))]
fn pending_output<T, E, M, B, F>(
    eligible: bool,
    context_present: bool,
    make: M,
    bind: B,
    invalid: F,
) -> Result<T, E>
where
    M: FnOnce() -> Result<T, E>,
    B: FnOnce(T) -> Result<T, E>,
    F: FnOnce() -> E,
{
    if !eligible {
        return Err(invalid());
    }
    let row = make()?;
    if context_present {
        let updated = bind(row)?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(bind.ensures((row,), Ok(updated))); }
        Ok(updated)
    } else {
        Ok(row)
    }
}

// Read the same borrowed serde iterator for worker results, dependency
// receipts and restored owners. No second map or sorted key list is built.
#[cfg(verus_keep_ghost)]
verus! {
    trait ReceiptStream: Sized {
        type Item;
        spec fn remaining(&self) -> Seq<Self::Item>;
        fn take_row(&mut self) -> (out: Option<Self::Item>)
            ensures match out {
                None => old(self).remaining().len() == 0,
                Some(item) => old(self).remaining().len() > 0
                    && old(self).remaining()[0] == item
                    && final(self).remaining() == old(self).remaining().drop_first(),
            };
    }

    #[verifier::prophetic]
    spec fn receipt_steps<K,T,E,F: Fn(T,K) -> Result<T,E>>(
        items: Seq<K>, state: T, step: F, result: Result<T,E>,
    ) -> bool
        decreases items.len()
    {
        if items.len() == 0 { result == Ok(state) }
        else {
            exists|r:Result<T,E>| #[trigger] step.ensures((state,items[0]),r) &&
                match r {
                    Err(e) => result == Err(e),
                    Ok(next) => receipt_steps(items.drop_first(),next,step,result),
                }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
trait ReceiptStream: Sized {
    type Item;
    fn take_row(&mut self) -> Option<Self::Item>;
}

// A failure is reachable only after successful visits to its entire prefix.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|state:T, item:I::Item| #[trigger] step.requires((state,item)),
    ensures receipt_steps(items.remaining(),initial,step,out),
))]
fn receipt_rows<I: ReceiptStream, T, E, F>(items: I, initial: T, step: F) -> Result<T, E>
where
    F: Fn(T, I::Item) -> Result<T, E>,
{
    let mut it = items;
    let mut state = initial;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            forall|state:T, item:I::Item| #[trigger] step.requires((state,item)),
            forall|r:Result<T,E>| #[trigger] receipt_steps(it.remaining(),state,step,r)
                ==> receipt_steps(items.remaining(),initial,step,r),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<I::Item>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(item) = it.take_row() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(receipt_steps(prior@,state,step,Ok(state))); }
            return Ok(state);
        };
        let result = step(state, item);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(step.ensures((state,prior@[0]),result));
            match &result {
                Err(e) => { assert(receipt_steps(prior@,state,step,Err(*e))); },
                Ok(next) => {
                    assert forall|r:Result<T,E>| #[trigger] receipt_steps(it.remaining(),*next,step,r)
                        implies receipt_steps(items.remaining(),initial,step,r) by {
                        assert(receipt_steps(prior@,state,step,r));
                    }
                },
            }
        }
        state = result?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out == match units {
        None => Err("invalid compiler units"),
        Some(u) => match entries {
            None => Err("missing compiler receipts"),
            Some(e) => Ok((u,e)),
        },
    },
))]
fn receipt_maps<'a, T>(
    units: Option<&'a T>,
    entries: Option<&'a T>,
) -> Result<(&'a T, &'a T), &'static str> {
    Ok((
        units.ok_or("invalid compiler units")?,
        entries.ok_or("missing compiler receipts")?,
    ))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out == match unit { Some(value) => Ok(value), None => Err("unknown compiler receipt") },
))]
fn receipt_unit<T>(unit: Option<T>) -> Result<T, &'static str> {
    unit.ok_or("unknown compiler receipt")
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == if matches_plan && valid_hex(key.spec_bytes()) && valid_hex(sha.spec_bytes())
        && size > 0 && version.spec_bytes().len() > 0 {
        Ok((sha,size,version))
    } else { Err("compiler receipt differs from planned inputs") },
))]
fn result_address<'a>(
    matches_plan: bool,
    key: &str,
    sha: &'a str,
    size: u64,
    version: &'a str,
) -> Result<(&'a str, u64, &'a str), &'static str> {
    if !valid_result(
        matches_plan,
        address(key.as_bytes(), sha.as_bytes(), size),
        version.as_bytes().len(),
    ) {
        return Err("compiler receipt differs from planned inputs");
    }
    Ok((sha, size, version))
}

// Only context-bearing rows have a worker cache address. Validate the physical
// descriptor against the row including that address, before a parent can use it.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires read_id.requires(()), invalid.requires(()),
        forall|r:T,id:&str| #[trigger] cache.requires((r,id)),
        forall|r:T,p:&T| #[trigger] attach.requires((r,p)),
    ensures
        !context ==> out == Ok(row),
        context ==> exists|decoded:Result<&str,E>| #[trigger] read_id.ensures((),decoded)
            && match decoded {
                Err(e) => out == Err(e),
                Ok(id) => if version@ != "actions-cache"@ || !valid_hex(id.spec_bytes()) {
                    out matches Err(e) && invalid.ensures((),e)
                } else {
                    exists|addressed:T| #[trigger] cache.ensures((row,id),addressed)
                        && match parts {
                            None => out == Ok(addressed),
                            Some(p) => attach.ensures((addressed,p),out),
                        }
                },
            },
))]
fn worker_receipt<'a, T, E, I, C, P, F>(
    row: T,
    context: bool,
    version: &str,
    parts: Option<&'a T>,
    read_id: I,
    cache: C,
    attach: P,
    invalid: F,
) -> Result<T, E>
where
    I: FnOnce() -> Result<&'a str, E>,
    C: FnOnce(T, &'a str) -> T,
    P: FnOnce(T, &'a T) -> Result<T, E>,
    F: FnOnce() -> E,
{
    if !context {
        return Ok(row);
    }
    let decoded = read_id();
    #[cfg(verus_keep_ghost)]
    proof! { assert(read_id.ensures((),decoded)); }
    let id = decoded?;
    if !worker_address(version, id.as_bytes()) {
        return Err(invalid());
    }
    let addressed = cache(row, id);
    #[cfg(verus_keep_ghost)]
    proof! { assert(cache.ensures((row,id),addressed)); }
    match parts {
        Some(p) => attach(addressed, p),
        None => Ok(addressed),
    }
}

// Finish the whole local pass before binding parents. The binding receives
// the exact same rows that are returned and all the collected checkpoint IDs.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|s:(T,C),item:I::Item| #[trigger] visit.requires((s,item)),
        forall|rows:&T,ids:&C| #[trigger] bind.requires((rows,ids)),
    ensures
        out matches Ok((rows,ids)) ==> receipt_steps(items.remaining(),initial,visit,out)
            && bind.ensures((&rows,&ids),Ok(())),
        out matches Err(e) ==> receipt_steps(items.remaining(),initial,visit,Err(e))
            || exists|rows:T,ids:C|
                receipt_steps(items.remaining(),initial,visit,Ok((rows,ids)))
                && #[trigger] bind.ensures((&rows,&ids),Err(e)),
))]
fn completed_receipts<I: ReceiptStream, T, C, E, F, B>(
    items: I,
    initial: (T, C),
    visit: F,
    bind: B,
) -> Result<(T, C), E>
where
    F: Fn((T, C), I::Item) -> Result<(T, C), E>,
    B: FnOnce(&T, &C) -> Result<(), E>,
{
    let (rows, ids) = receipt_rows(items, initial, visit)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(receipt_steps(items.remaining(),initial,visit,Ok((rows,ids)))); }
    bind(&rows, &ids)?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(bind.ensures((&rows,&ids),Ok(()))); }
    Ok((rows, ids))
}

// Only an empty assignment may skip the names table. Dependencies are
// inspected in order; a repeated name is counted each time, as on the wire.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires read.requires(()),
    ensures empty ==> (out matches Ok(xs) && xs.len() == 0),
        !empty ==> read.ensures((),out),
))]
fn restore_names<T, E, F: FnOnce() -> Result<Vec<T>, E>>(
    empty: bool,
    read: F,
) -> Result<Vec<T>, E> {
    if empty { Ok(Vec::new()) } else { read() }
}

#[cfg_attr(verus_keep_ghost, verus_spec(count =>
    requires forall|name:&str| #[trigger] available.requires((name,)),
    ensures count <= deps.len(),
        count == deps.len() ==> forall|j:int| 0 <= j < deps.len() ==>
            #[trigger] available.ensures((deps@[j],),true),
        count < deps.len() ==> exists|j:int| 0 <= j < deps.len() &&
            #[trigger] available.ensures((deps@[j],),false),
))]
fn available_inputs<F: Fn(&str) -> bool>(deps: &[&str], available: F) -> usize {
    let mut count = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant count <= i <= deps.len(),
            forall|name:&str| #[trigger] available.requires((name,)),
            count == i ==> forall|j:int| 0 <= j < i ==> #[trigger] available.ensures((deps@[j],),true),
            count < i ==> exists|j:int| 0 <= j < i && #[trigger] available.ensures((deps@[j],),false),
        decreases deps.len()-i,
    ))]
    while i < deps.len() {
        let found = available(deps[i]);
        #[cfg(verus_keep_ghost)]
        proof! { assert(available.ensures((deps@[i as int],), found)); }
        if found {
            count += 1;
        }
        i += 1;
    }
    count
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires decode.requires(()), reject.requires(()),
    ensures if unique && identity@ == key@ && available == required {
        decode.ensures((),out)
    } else { out matches Err(e) && reject.ensures((),e) },
))]
fn assigned_scope<T, E, D, R>(
    unique: bool,
    identity: &str,
    key: &str,
    available: usize,
    required: usize,
    decode: D,
    reject: R,
) -> Result<T, E>
where
    D: FnOnce() -> Result<T, E>,
    R: FnOnce() -> E,
{
    if !admit_task(unique, identity == key, available, required) {
        return Err(reject());
    }
    decode()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out == if object { Ok(value) } else { Err("invalid compiler fallback map") },
))]
fn fallback_map<T>(value: T, object: bool) -> Result<T, &'static str> {
    if !object {
        return Err("invalid compiler fallback map");
    }
    Ok(value)
}

// A physical shard can contain other units' members. Model a native serde
// update as changing one owner, including when it replaces a seed.
#[cfg(verus_keep_ghost)]
verus! {
    trait OwnerTable {
        type Value;
        spec fn entries(&self) -> Map<Seq<char>, Self::Value>;
        spec fn text(address: Seq<char>) -> Self::Value;
        fn includes(members: &Members, name: &str) -> (yes: bool)
            ensures yes == members.deep_view().contains(name@);
        fn point(&mut self, name: &str, address: &str)
            ensures final(self).entries() == old(self).entries().insert(name@, Self::text(address@));
    }

    spec fn redirects<T: OwnerTable>(
        initial: Map<Seq<char>,T::Value>, members: Set<Seq<char>>,
        names: Seq<&str>, address: Seq<char>, n: nat,
    ) -> Map<Seq<char>,T::Value>
        decreases n
    {
        if n == 0 { initial }
        else {
            let prior = redirects::<T>(initial,members,names,address,(n-1) as nat);
            let name = names[n-1]@;
            if members.contains(name) { prior.insert(name,T::text(address)) } else { prior }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
trait OwnerTable {
    fn includes(members: &Members, name: &str) -> bool;
    fn point(&mut self, name: &str, address: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(owners).entries() == redirects::<T>(old(owners).entries(),
        members.deep_view(), names@, address@, names@.len()),
        final(owners).entries().remove_keys(members.deep_view()) ==
            old(owners).entries().remove_keys(members.deep_view()),
))]
fn redirect_owners<T: OwnerTable>(
    owners: &mut T,
    members: &Members,
    names: &[&str],
    address: &str,
) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i <= names.len(),
            owners.entries() == redirects::<T>(old(owners).entries(),
                members.deep_view(), names@, address@, i as nat),
            owners.entries().remove_keys(members.deep_view()) ==
                old(owners).entries().remove_keys(members.deep_view()),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        let name = names[i];
        if T::includes(members, name) {
            owners.point(name, address);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(owners.entries().remove_keys(members.deep_view()) ==
                    old(owners).entries().remove_keys(members.deep_view()));
            }
        }
        i += 1;
    }
}

// A physical receipt contributes only the still-unclaimed names of its unit.
// Keep claims local until the seed digests and the resulting asset agree.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == match triple {
        None => Err("invalid origin receipt"),
        Some((id,sha,size)) => if valid_hex(id.spec_bytes()) && valid_hex(sha.spec_bytes()) && size > 0 {
            Ok((id,sha,size))
        } else { Err("invalid compiler unit address") },
    },
))]
fn origin_address<'a>(
    triple: Option<(&'a str, &'a str, u64)>,
) -> Result<(&'a str, &'a str, u64), &'static str> {
    let (id, sha, size) = triple.ok_or("invalid origin receipt")?;
    if !address(id.as_bytes(), sha.as_bytes(), size) {
        return Err("invalid compiler unit address");
    }
    Ok((id, sha, size))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires record.requires((state,)),
    ensures if removed { record.ensures((state,),out) } else { out == state },
))]
fn claim_member<T>(state: T, removed: bool, record: impl FnOnce(T) -> T) -> T {
    if removed { record(state) } else { state }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == if seen.len() == 0 { Err("unrelated compiler origin") } else { Ok(seen) },
))]
fn claimed_names(seen: Vec<String>) -> Result<Vec<String>, &'static str> {
    if seen.is_empty() {
        return Err("unrelated compiler origin");
    }
    Ok(seen)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|s:T,claim:I::Item| #[trigger] record.requires((s,claim)),
        mismatch.requires(()),
    ensures if same { receipt_steps(claims.remaining(),table,record,out) }
        else { out matches Err(e) && mismatch.ensures((),e) },
))]
fn record_claims<I: ReceiptStream, T, E, R, M>(
    same: bool,
    claims: I,
    table: T,
    record: R,
    mismatch: M,
) -> Result<T, E>
where
    R: Fn(T, I::Item) -> Result<T, E>,
    M: FnOnce() -> E,
{
    if !same {
        return Err(mismatch());
    }
    receipt_rows(claims, table, record)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Map, Value, json};
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::io::Read;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = Map<String, Value>;
    pub(crate) type Selected = BTreeMap<String, (String, String)>;

    impl OwnerTable for Rows {
        // verus-boundary 9e772bc5bb1182e28018672e959cdeb127193754b60353d6df5683f5e1a4f3d6 Read a single borrowed string from the native set for redirect_owners.
        fn includes(members: &Members, name: &str) -> bool {
            members.contains(name)
        }

        // verus-boundary dfe58735f3c9e4794e5fe39991f34d163363dacff969fff84a51802becb56adb Insert one JSON string under the given key in the native serde owner map.
        fn point(&mut self, name: &str, address: &str) {
            self.insert(name.to_owned(), json!(address));
        }
    }

    impl<'a> ReceiptStream for serde_json::map::Iter<'a> {
        type Item = (&'a String, &'a Value);

        // verus-boundary a76ba2d85a92bc15eb4e69242c79c6fcd35c44a6aab88e8c6f2fde32aa063508 Borrow the next serde map entry in its original iteration order.
        fn take_row(&mut self) -> Option<Self::Item> {
            self.next()
        }
    }

    impl<T> ReceiptStream for std::vec::IntoIter<T> {
        type Item = T;

        // verus-boundary a76ba2d85a92bc15eb4e69242c79c6fcd35c44a6aab88e8c6f2fde32aa063508 Move the next bound claim out of the native vector iterator.
        fn take_row(&mut self) -> Option<Self::Item> {
            self.next()
        }
    }

    impl<'a, T> ReceiptStream for std::slice::Iter<'a, T> {
        type Item = &'a T;

        // verus-boundary a76ba2d85a92bc15eb4e69242c79c6fcd35c44a6aab88e8c6f2fde32aa063508 Borrow the next assignment or physical entry with the native slice iterator.
        fn take_row(&mut self) -> Option<Self::Item> {
            self.next()
        }
    }

    impl<'a, 'b> ReceiptStream for std::collections::btree_set::Iter<'a, &'b str> {
        type Item = &'a &'b str;

        // verus-boundary a76ba2d85a92bc15eb4e69242c79c6fcd35c44a6aab88e8c6f2fde32aa063508 Borrow the next distinct member name from the native ordered set iterator.
        fn take_row(&mut self) -> Option<Self::Item> {
            self.next()
        }
    }

    // verus-boundary fc98dc82f0bb3dc2ce987349354ccc7d1ef79a751a8502bfc02b24ac34233c5b Borrow a named string from a serde JSON receipt or report its decoding error.
    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid compiler {key}").into())
    }
    // verus-boundary e92ca71e8e377d9b46bdc7d6d6d31a136c57bb76c54139b0481c5956db2cb8a3 Decode the serde member array into borrowed string slices, preserving order and decoding errors.
    fn strings(v: &Value) -> Result<Vec<&str>> {
        v.as_array()
            .ok_or("missing compiler members")?
            .iter()
            .map(|s| s.as_str().ok_or_else(|| "invalid compiler member".into()))
            .collect()
    }
    // verus-boundary 86a752aca26a9318ede7fa9acf2e021cd635feef6a0e3a1c073185c0a6a4d885 Borrow the compiler DAG unit map from the serde JSON plan.
    fn units(plan: &Value) -> Result<&Rows> {
        plan["compiler_dag"]["units"]
            .as_object()
            .ok_or_else(|| "invalid compiler units".into())
    }
    impl ReceiptFields for Value {
        // verus-boundary 83adcc793160eac9ffc4ce92db4b4c9789c37e44b8e56b2f63201dffd762a6b0 Expose the native BTreeSet length for the proved physical_cover walk.
        fn member_count(rows: &Members) -> usize {
            rows.len()
        }

        // verus-boundary 2e321b8ca042d6c06fba79860fa56871958f5531db6300bd8737c8eaa3e5884b Apply one borrowed-name removal to the native set, with the ordered walk verified by remove_members.
        fn remove_member(rows: &mut Members, name: &str) {
            rows.remove(name);
        }

        // verus-boundary 5618dc82ba08c9728c4a1605f556894c2f375e8b6dbe8744bbc8f39893baf6d9 Read optional strings and the unsigned byte count from the original serde row.
        fn cache_fields(&self) -> (Option<&str>, Option<&str>, u64) {
            (
                self["id"].as_str(),
                self["sha256"].as_str(),
                self["bytes"].as_u64().unwrap_or(0),
            )
        }

        // verus-boundary 27cb913d652afe8070fb4c807ac40a24689b628dabfe130e6f2f1c29aaa2197a Expose std BTreeMap entry insertion, retaining any existing value for the key.
        fn insert_first(rows: &mut Inventory, id: &str, digest: &str) {
            rows.entry(id.to_string())
                .or_insert_with(|| digest.to_string());
        }
    }

    // verus-boundary e14d01577762f2e87496b1fb3cc2ed3a376cc4229ba05a60ef967029b9326f49 Borrow the serde array and box decoding errors for read_inventory, which checks every row.
    pub fn inventory(entries: &Value) -> Result<Inventory> {
        let items = entries
            .as_array()
            .ok_or("invalid compiler cache inventory")?;
        Ok(read_inventory(items)?)
    }

    // Only a complete set for the same cache ID, digest and archive size
    // represents one compiler output. Combining alternatives is unsound.
    #[derive(Default)]
    pub struct Physical(
        BTreeMap<String, BTreeMap<String, BTreeMap<(String, u64), BTreeSet<String>>>>,
    );
    impl Physical {
        // verus-boundary 3bfbb104dc72fc460298f8de0fb247f8aad26a64857061a199c2a1c742481ef2 Extend the native nested BTreeMap and BTreeSet for the supplied unit, cache ID, digest and length.
        pub(crate) fn record(
            &mut self,
            key: &str,
            id: &str,
            sha: &str,
            size: u64,
            members: impl IntoIterator<Item = String>,
        ) {
            self.0
                .entry(key.to_owned())
                .or_default()
                .entry(id.to_owned())
                .or_default()
                .entry((sha.to_owned(), size))
                .or_default()
                .extend(members);
        }
        fn select<'a>(&'a self, key: &str, id: &str, members: &[&str]) -> Option<&'a String> {
            let (actual, outputs) = self.0.get(key)?.get_key_value(id)?;
            outputs.iter().find_map(|((digest, _), present)| {
                usable_origin(
                    id.as_bytes(),
                    actual.as_bytes(),
                    contains_all(members, |m| present.contains(m)),
                    members.len(),
                )
                .then_some(digest)
            })
        }
    }
    pub fn select(plan: &Value, cache: &Inventory, physical: &Physical) -> Result<Selected> {
        let units = units(plan)?;
        let mut remaining = BTreeMap::new();
        let mut reverse: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        let mut queue = VecDeque::new();
        for (key, unit) in units {
            let deps = strings(&unit["deps"])?;
            let mut unique = BTreeSet::new();
            for dep in &deps {
                if !units.contains_key(*dep) || !unique.insert(*dep) {
                    return Err("invalid compiler dependency".into());
                }
                reverse.entry(*dep).or_default().push(key);
            }
            if deps.is_empty() {
                queue.push_back(key.as_str());
            }
            remaining.insert(key.as_str(), deps.len());
        }
        let mut selected = Selected::new();
        let mut visited = 0;
        while let Some(key) = queue.pop_front() {
            visited += 1;
            let unit = &units[key];
            let mut deps = strings(&unit["deps"])?;
            deps.sort_unstable();
            let parents: Vec<_> = deps
                .iter()
                .filter_map(|d| selected.get(*d).map(|(id, digest)| json!([d, id, digest])))
                .collect();
            if ready(
                units.contains_key(key),
                selected.contains_key(key),
                parents.len(),
                deps.len(),
            ) {
                let id = if unit.get("context").is_some() {
                    fingerprint(&json!(["lean-compiler-checkpoint-v3", key, parents]))?
                } else {
                    key.to_owned()
                };
                let members = strings(&unit["members"])?;
                if let Some(sha) =
                    prefer_physical(physical.select(key, &id, &members), cache.get(&id))
                {
                    selected.insert(key.to_owned(), (id, sha.clone()));
                }
            }
            for child in reverse.get(key).into_iter().flatten() {
                let count = remaining.get_mut(child).ok_or("unknown dependent")?;
                *count -= 1;
                if *count == 0 {
                    queue.push_back(child);
                }
            }
        }
        if visited != units.len() {
            return Err("compiler dependency cycle".into());
        }
        Ok(selected)
    }

    // verus-boundary f97a4df0f60d42d9c28dde73f1a08d5d0a009df69fc96e9364dd8b0624d39f70 Project the seed owner and digest from the serde plan before seed_digest checks its canonical bytes.
    fn seed<'a>(plan: &'a Value, name: &str) -> Result<&'a str> {
        let seeds = &plan["compiler_dag"]["seeds"];
        let key = field(&seeds["owners"], name)?;
        let sha = field(&seeds["rows"][key], "sha256")?;
        Ok(seed_digest(sha)?)
    }
    // verus-boundary 77c988f68f18746ab91de03e3f4909072277b74fb590a0de8e4dda84ac8eb4e8 Serialize the ordered input map and both fingerprints into the serde assembly descriptor.
    fn bind(row: &mut Value, outputs: &BTreeMap<&str, &str>) -> Result<()> {
        let inputs: Vec<_> = outputs.iter().collect();
        let assembly = fingerprint(&json!([field(row, "fingerprint")?, inputs]))?;
        let id = fingerprint(&json!([field(row, "key")?, assembly]))?;
        row["asset"] = json!(format!("compiler-shard-{id}.tar.gz"));
        row["assembly"] = json!(assembly);
        Ok(())
    }
    pub fn assembled(plan: &Value, selected: &Selected) -> Result<Value> {
        assembly_rows(plan, selected, false)
    }
    pub(crate) fn assembly_rows(plan: &Value, selected: &Selected, partial: bool) -> Result<Value> {
        let mut owners = BTreeMap::new();
        for (key, unit) in units(plan)? {
            for name in strings(&unit["members"])? {
                if owners.insert(name, key).is_some() {
                    return Err("duplicate compiler unit member".into());
                }
            }
        }
        let mut rows = Map::new();
        'group: for (group, shard) in plan["shards"]
            .as_object()
            .ok_or("missing compiler shards")?
        {
            if let Some(row) = plan["inherited"].get(group) {
                rows.insert(group.clone(), row.clone());
                continue;
            }
            let mut inputs = BTreeMap::new();
            for name in strings(&shard["members"])? {
                let digest = match owners.get(name) {
                    Some(key) if partial && !selected.contains_key(*key) => continue 'group,
                    Some(key) => selected
                        .get(*key)
                        .ok_or_else(|| format!("missing selected compiler unit {key}"))?
                        .1
                        .as_str(),
                    None => seed(plan, name)?,
                };
                if inputs.insert(name, digest).is_some() {
                    return Err("duplicate assembly member".into());
                }
            }
            let mut row = shard.clone();
            bind(&mut row, &inputs)?;
            rows.insert(group.clone(), row);
        }
        Ok(Value::Object(rows))
    }

    // verus-boundary a4747d7fce4afb311b5623b49d976a81c964d01390b384b1967f99dbb154a6a8 Read the first raw gzip/tar entry under the original stream limits, then decode JSON and supply its first sorted member to compiler_assembly. manifest_entry checks header and byte count.
    pub fn origin(input: impl Read) -> Result<Value> {
        const LIMIT: u64 = 128 * 1024 * 1024;
        let gzip = flate2::read::GzDecoder::new(input.take(LIMIT));
        let mut archive = tar::Archive::new(gzip.take(LIMIT + 512));
        let mut entries = archive.entries()?.raw(true);
        let mut first = entries.next().ok_or("missing compiler manifest")??;
        let header = first.header();
        let size = header.size()?;
        let bytes = manifest_entry(
            header.entry_type().is_file(),
            header.path_bytes().as_ref() == b"shard-members.json",
            size,
            || {
                let mut bytes = Vec::new();
                first.read_to_end(&mut bytes)?;
                Ok(bytes)
            },
            |msg| -> Box<dyn std::error::Error> { msg.into() },
        )?;
        let members: Rows = serde_json::from_slice(&bytes)?;
        let mut names = members.keys().collect::<Vec<_>>();
        names.sort_unstable();
        let first = names.first().ok_or("empty compiler manifest")?;
        let assembly = &members[*first]["compiler_assembly"];
        let mut origin = compiler_assembly(assembly, assembly.is_object())?.clone();
        origin["members"] = json!(names);
        Ok(origin)
    }

    // verus-boundary 4912515ebb9a04bcc4bec1d39cd50c2ae734051faba5aa5e15bbed2af7a6c4c9 Supply the original group predicate, serde members, native string ordering and character count, and fingerprint wire inputs to physical_descriptor.
    pub(crate) fn physical_row(plan: &Value, group: &str, names: &Value) -> Result<Value> {
        let (key, fp) = physical_descriptor(
            crate::shard_plan::runtime::valid_name(group),
            || strings(names),
            |a, b| a < b,
            |members| {
                let keys = members
                    .iter()
                    .map(|name| Ok(json!([name, field(&plan["targets"][*name], "key")?])))
                    .collect::<Result<Vec<_>>>()?;
                let fp = fingerprint(&json!([
                    [plan["schema"], "compiler"],
                    plan["mathlib"],
                    keys
                ]))?;
                let key = format!("{}-{group}.tar.gz", field(plan, "mathlib_version")?);
                let width = key.chars().count();
                Ok(((key, fp), width))
            },
            |msg| msg.into(),
        )?;
        Ok(json!({"key":key,"fingerprint":fp,"members":names,"artifact_kind":"compiler"}))
    }

    impl Physical {
        // verus-boundary 820cd21238f77397ba205bf7cdcf70fe726773dea8f594f018fa3f7557b4f73f Decode the serde origin triples and supply native set removal, digest maps and asset equality to receipt_rows, origin_address, claim_member, claimed_names and record_claims.
        pub fn add(&mut self, plan: &Value, origin: &Value, asset: &str) -> Result<Value> {
            let group = field(origin, "group")?;
            let mut descriptor = physical_row(plan, group, &origin["members"])?;
            let members = strings(&origin["members"])?;
            let remaining: Members = members.into_iter().collect();
            let origins = origin["origins"]
                .as_object()
                .ok_or("missing compiler origins")?;
            let (remaining, outputs, claims) = receipt_rows(
                origins.iter(),
                (remaining, BTreeMap::new(), Vec::new()),
                |(remaining, outputs, mut claims), (key, row)| -> Result<_> {
                    let unit = units(plan)?.get(key).ok_or("unknown compiler unit")?;
                    let (id, sha, size) =
                        origin_address(match row.as_array().map(Vec::as_slice) {
                            Some([Value::String(id), Value::String(sha), length]) => {
                                Some((id.as_str(), sha.as_str(), length.as_u64().unwrap_or(0)))
                            }
                            _ => None,
                        })?;
                    let (remaining, outputs, seen) = collect_inputs(
                        &strings(&unit["members"])?,
                        (remaining, outputs, Vec::new()),
                        |(mut remaining, outputs, seen), name| -> Result<_> {
                            let (outputs, seen) = claim_member(
                                (outputs, seen),
                                remaining.remove(name),
                                |(mut outputs, mut seen)| {
                                    outputs.insert(name, sha);
                                    seen.push(name.to_owned());
                                    (outputs, seen)
                                },
                            );
                            Ok((remaining, outputs, seen))
                        },
                    )?;
                    claims.push((key, id, sha, size, claimed_names(seen)?));
                    Ok((remaining, outputs, claims))
                },
            )?;
            let outputs = receipt_rows(
                remaining.iter(),
                outputs,
                |mut outputs, &name| -> Result<_> {
                    outputs.insert(name, seed(plan, name)?);
                    Ok(outputs)
                },
            )?;
            bind(&mut descriptor, &outputs)?;
            record_claims(
                descriptor["asset"] == asset,
                claims.into_iter(),
                self,
                |table, (key, id, sha, size, seen)| -> Result<_> {
                    table.record(key, id, sha, size, seen);
                    Ok(table)
                },
                || "physical checkpoint differs from selected outputs".into(),
            )?;

            descriptor["group"] = json!(group);
            descriptor["origins"] = origin["origins"].clone();
            Ok(descriptor)
        }
    }

    // verus-boundary 97849348049c4f89e62b027b3b227ea3d7b5c8bec24291f36b9880cdfabcef46 Materialize a serde descriptor with the sorted unit members and original asset filename.
    pub(crate) fn unit_row(key: &str, unit: &Value) -> Result<Value> {
        let asset = format!("compiler-unit-{key}.tar.gz");
        let mut members = strings(&unit["members"])?;
        members.sort_unstable();
        Ok(
            json!({"key":asset,"asset":asset,"members":members,"fingerprint":key,"artifact_kind":"compiler"}),
        )
    }

    // verus-boundary e9fa81dd0730612b9ac3643ed754ace25e328230a945d5130a45e6dcc3088953 Supply std prefix stripping on the release tag and decimal parsing with original parse errors to part_number.
    fn part(plan: &Value, tag: &str) -> Result<u64> {
        let suffix = tag
            .strip_prefix(field(plan, "version")?)
            .and_then(|s| s.strip_prefix("-part-"));
        part_number(
            suffix,
            |s| Ok(s.parse::<u64>()?),
            || "invalid compiler receipt part".into(),
        )
    }

    // verus-boundary d3f2a1bc0e947f697504fe0c502a191a60d6c96cd9723589fc28049eed56bf7a Supply JSON fields, the Physical::add descriptor, its serde equality and origin equality to physical_metadata and physical_cover. Membership removal is verified by remove_members.
    fn validate_physical(plan: &Value, key: &str, row: &Value, parts: &Value) -> Result<()> {
        let members = strings(&row["members"])?.into_iter().collect();
        let address = json!([row["cache_id"], row["sha256"], row["bytes"]]);
        let parts = parts.as_array().ok_or("empty physical receipt")?;
        physical_cover(
            parts,
            members,
            |mut remaining, p| {
                let tag = field(p, "version")?;
                let (sha, size) = physical_metadata(
                    tag,
                    field(plan, "version")?,
                    || part(plan, tag),
                    || Ok((field(p, "sha256")?, p["bytes"].as_u64().unwrap_or(0))),
                    || -> Box<dyn std::error::Error> { "invalid physical receipt address".into() },
                )?;
                let mut expected = Physical::default().add(plan, p, field(p, "asset")?)?;
                expected["version"] = json!(tag);
                expected["sha256"] = json!(sha);
                expected["bytes"] = json!(size);
                remove_members::<Value>(&mut remaining, &strings(&expected["members"])?);
                Ok((
                    remaining,
                    *p == expected,
                    expected["origins"][key] == address,
                ))
            },
            |message| message.into(),
        )
    }

    // verus-boundary 5587d83a24abe51782a878d8726109e01b9557ae486c96f8ab7d031ca0c6510f Supply the serde target keys, native BTreeMap insertion, v2/v3 JSON arrays and fingerprint to collect_inputs and identity_wire.
    fn unit_identity(plan: &Value, unit: &Value) -> Result<String> {
        let names = strings(&unit["members"])?;
        let inputs = collect_inputs(&names, BTreeMap::new(), |mut inputs, name| -> Result<_> {
            inputs.insert(name, field(&plan["targets"][name], "key")?);
            Ok(inputs)
        })?;
        let pairs: Vec<_> = inputs.iter().collect();
        let identity = identity_wire(
            unit["context"].is_null(),
            || json!(["lean-compiler-unit-v2", plan["mathlib"], pairs]),
            || {
                json!([
                    "lean-compiler-unit-v3",
                    plan["mathlib"],
                    pairs,
                    unit["context"]
                ])
            },
        );
        Ok(fingerprint(&identity)?)
    }

    // verus-boundary 59a062c693fe916e3c6ee54537a7b1add0a1665f846623925b06a9b3faf42f10 Sort borrowed dependency names and serialize the original parent triples in the order checked by collect_inputs, then call fingerprint.
    fn checkpoint_id(unit: &Value, key: &str, rows: &Rows) -> Result<String> {
        let mut deps = strings(&unit["deps"])?;
        deps.sort_unstable();
        let parents = collect_inputs(&deps, Vec::new(), |mut parents, dep| -> Result<_> {
            let parent = rows
                .get(dep)
                .ok_or("missing compiler prerequisite receipt")?;
            parents.push(json!([
                dep,
                field(parent, "cache_id")?,
                field(parent, "sha256")?
            ]));
            Ok(parents)
        })?;
        Ok(fingerprint(&json!([
            "lean-compiler-checkpoint-v3",
            key,
            parents
        ]))?)
    }

    // verus-boundary 5656260b10fee9dbdee107a5c10614275b2b337f36d8e250c8bd973bbd4d53cf Project unit, receipts and context presence from JSON for pending and pending_output, supplying the original row and cache_id serializers.
    pub(crate) fn pending_unit(plan: &Value, receipts: &Value, key: &str) -> Result<Value> {
        let checked = checked(plan, receipts)?;
        let entries = checked.as_object().ok_or("invalid compiler receipts")?;
        let unit = units(plan)?.get(key).ok_or("unknown compiler unit")?;
        let eligible = pending(
            entries.contains_key(key),
            key,
            || unit_identity(plan, unit),
            || {
                Ok(contains_all(&strings(&unit["deps"])?, |name| {
                    entries.contains_key(name)
                }))
            },
        )?;
        pending_output(
            eligible,
            unit.get("context").is_some(),
            || unit_row(key, unit),
            |mut row| {
                row["cache_id"] = json!(checkpoint_id(unit, key, entries)?);
                Ok(row)
            },
            || "unit is complete or differs from the assignment".into(),
        )
    }

    // verus-boundary 46ae3921e62c24df41ad26e23b289e6bb4ed2a6bbc5180dd5b098894d2befdd1 Project JSON strings, byte count, nulls and serde field equality for planned_fields, planned_value and result_address.
    fn result_identity<'a>(
        key: &str,
        expected: &Value,
        receipt: &'a Value,
    ) -> Result<(&'a str, u64, &'a str)> {
        let sha = field(receipt, "sha256")?;
        let size = receipt["bytes"].as_u64().unwrap_or(0);
        let version = field(receipt, "version")?;
        let matches_plan = planned_fields(|name| {
            let value = expected.get(name);
            planned_value(value.map(Value::is_null), || receipt.get(name) == value)
        });
        Ok(result_address(matches_plan, key, sha, size, version)?)
    }

    // Individual jobs return only their own outputs. Full restore also binds every parent below.
    // verus-boundary c466b57b03d4341f4ac22a3d0f3639b41436a46e6d9132ab6db11dd8a285220b Supply borrowed serde maps, lookups and result_identity to the receipt_maps and receipt_rows checks.
    pub(crate) fn checked_results(request: &Value) -> Result<(&Rows, &Rows)> {
        let (units, entries) = receipt_maps(
            request["units"].as_object(),
            request["receipts"].as_object(),
        )?;
        receipt_rows(entries.iter(), (units, entries), |maps, (key, receipt)| {
            let unit = receipt_unit(units.get(key))?;
            result_identity(key, unit, receipt)?;
            Ok(maps)
        })
    }

    // verus-boundary 2686dacae9bae8cef41071f57dfc9e1b6e7bb280a865f6a8ae8f41a6c600f753 Decode the serde unit or lane batch and supply map cardinalities, set sizes and sequence equality to assigned_batch.
    fn assigned_results(request: &Value) -> Result<()> {
        let assigned = request["assignment"]
            .as_array()
            .ok_or("invalid assignment")?;
        assigned_batch(
            field(request, "phase")?,
            assigned.len(),
            || {
                let (_, receipts) = checked_results(request)?;
                let keys = strings(&request["assignment"])?;
                let distinct = keys.iter().collect::<BTreeSet<_>>();
                Ok((
                    distinct.len(),
                    receipts.len(),
                    contains_all(&keys, |key| receipts.contains_key(key)),
                ))
            },
            || {
                let result = request["receipts"]
                    .as_object()
                    .ok_or("invalid shard result")?;
                let lanes = result
                    .get("lanes")
                    .and_then(Value::as_array)
                    .ok_or("missing lanes")?;
                let ids = assigned
                    .iter()
                    .map(Value::as_u64)
                    .collect::<Option<BTreeSet<_>>>()
                    .ok_or("invalid lane assignment")?;
                Ok((ids.len(), lanes.len(), result.len(), lanes == assigned))
            },
            |message| message.into(),
        )
    }

    pub fn results_command(path: &std::ffi::OsStr, assigned: bool) -> std::process::ExitCode {
        let run = || -> Result<()> {
            let request: Value = serde_json::from_slice(&std::fs::read(path)?)?;
            if assigned {
                return assigned_results(&request);
            }
            checked_results(&request).map(|_| ())
        };
        match run() {
            Ok(()) => std::process::ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                std::process::ExitCode::FAILURE
            }
        }
    }

    // verus-boundary a8a9eced9231c5f5178239865c17d0f99a557df1a2f0ace2089093846bbd2da7 Project serde unit and part fields and materialize JSON rows and cache IDs for completed_receipts, receipt_source, worker_receipt and bind_parents.
    pub(crate) fn checked(plan: &Value, receipts: &Value) -> Result<Value> {
        let (units, entries) = receipt_maps(
            plan["compiler_dag"]["units"].as_object(),
            receipts.as_object(),
        )?;
        let (rows, _) = completed_receipts(
            entries.iter(),
            (Rows::new(), Vec::new()),
            |(mut rows, mut checkpoints), (key, r)| -> Result<_> {
                let unit = receipt_unit(units.get(key))?;
                let mut row = unit_row(key, unit)?;
                let (sha, size, version) = result_identity(key, &row, r)?;
                receipt_source(
                    &unit_identity(plan, unit)?,
                    key,
                    version,
                    || -> Result<_> {
                        Ok((
                            unit["part"].as_u64().ok_or("missing compiler part")?,
                            part(plan, version)?,
                        ))
                    },
                    |message| message.into(),
                )?;
                row["version"] = json!(version);
                row["sha256"] = json!(sha);
                row["bytes"] = json!(size);
                let row = worker_receipt(
                    row,
                    unit.get("context").is_some(),
                    version,
                    r.get("physical"),
                    || field(r, "cache_id"),
                    |mut row, id| {
                        row["cache_id"] = json!(id);
                        checkpoints.push((key, id));
                        row
                    },
                    |mut row, parts| {
                        validate_physical(plan, key, &row, parts)?;
                        row["physical"] = parts.clone();
                        Ok(row)
                    },
                    || "invalid compiler worker cache address".into(),
                )?;
                rows.insert(key.clone(), row);
                Ok((rows, checkpoints))
            },
            |rows, checkpoints| {
                bind_parents(
                    checkpoints,
                    |&key| checkpoint_id(&units[key], key, rows),
                    || "compiler checkpoint differs from selected prerequisites".into(),
                )
            },
        )?;
        Ok(Value::Object(rows))
    }

    // verus-boundary 5f621c3a967b7e3657db0e0fc4495d15499a1a01c33d8bae98b013b1143296db Decode base64 and bounded zlib input for scope_members and apply native sorting and deduplication to its borrowed strings.
    fn restore_scope<'a>(encoded: &str, names: &[&'a str]) -> Result<Vec<&'a str>> {
        use base64::{Engine, engine::general_purpose::STANDARD};
        let limit = scope_limit(names.len());
        let compressed = STANDARD.decode(encoded)?;
        let mut bytes = Vec::new();
        let mut decoder = flate2::read::ZlibDecoder::new(compressed.as_slice());
        decoder.by_ref().take(limit + 1).read_to_end(&mut bytes)?;
        let mut restored = scope_members(&bytes, names)?;
        restored.sort_unstable();
        restored.dedup();
        Ok(restored)
    }

    // verus-boundary 26010c42180fb661f1a9c72c97f68529cf3f00020e569a3eff3da156989b7e27 Supply serde assignment fields, native set lookups and inserts, and scope decoding to restore_names, receipt_rows, available_inputs and assigned_scope.
    fn restore_steps(
        plan: &Value,
        units: &Rows,
        received: &Rows,
        order: &Value,
    ) -> Result<Vec<Value>> {
        let assignment = strings(order)?;
        let available: BTreeSet<_> = received.keys().map(String::as_str).collect();
        let names = restore_names(assignment.is_empty(), || {
            strings(&plan["compiler_dag"]["names"])
        })?;
        let (_, _, steps) = receipt_rows(
            assignment.iter(),
            (available, BTreeSet::new(), Vec::new()),
            |(mut available, mut seen, mut steps), &key| -> Result<_> {
                let unit = units.get(key).ok_or("unknown assigned compiler unit")?;
                let deps = strings(&unit["deps"])?;
                let count = available_inputs(&deps, |dep| available.contains(dep));
                let scope = assigned_scope(
                    seen.insert(key),
                    &unit_identity(plan, unit)?,
                    key,
                    count,
                    deps.len(),
                    || restore_scope(field(unit, "restore")?, &names),
                    || "invalid compiler assignment or missing prerequisites".into(),
                )?;
                steps.push(json!({"unit":key,"restore":scope}));
                available.insert(key);
                Ok((available, seen, steps))
            },
        )?;
        Ok(steps)
    }

    // verus-boundary 42b8f28c281f0f117d5d4f4c9d2a1391c1d3b8d9e80faaa981ac8b5df80fe162 Supply native iterators, JSON map inserts and formatted shard addresses to receipt_rows and redirect_owners.
    fn restore_owners(
        units: &Rows,
        received: &Rows,
        owners: Rows,
        rows: Rows,
    ) -> Result<(Rows, Rows)> {
        receipt_rows(
            received.iter(),
            (owners, rows),
            |(owners, mut rows), (key, row)| {
                let members: BTreeSet<_> = strings(&units[key]["members"])?.into_iter().collect();
                let owners =
                    receipt_rows(members.iter(), owners, |mut owners, name| -> Result<_> {
                        owners.insert(name.to_string(), json!(key));
                        Ok(owners)
                    })?;
                rows.insert(key.clone(), row.clone());
                let physical = row["physical"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                receipt_rows(
                    physical.iter(),
                    (owners, rows),
                    |(mut owners, mut rows), shard| {
                        let address =
                            format!("{}/{}", field(shard, "version")?, field(shard, "asset")?);
                        redirect_owners(
                            &mut owners,
                            &members,
                            &strings(&shard["members"])?,
                            &address,
                        );
                        rows.insert(address, shard.clone());
                        Ok((owners, rows))
                    },
                )
            },
        )
    }

    // verus-boundary 9d860916caba16075709b1596f041d506525bb1addb3cff0dc98eabe6843e00f Decode seed maps and optional fallbacks, then serialize the checked steps, owners and rows into the original JSON reply.
    pub(crate) fn restore_inputs(plan: &Value, order: &Value, receipts: Value) -> Result<Value> {
        let dag = &plan["compiler_dag"];
        let units = units(plan)?;
        let received = receipts.as_object().ok_or("missing checked receipts")?;
        let steps = restore_steps(plan, units, received, order)?;
        let seeds = &dag["seeds"];
        let owners = seeds["owners"]
            .as_object()
            .ok_or("missing compiler seed owners")?
            .clone();
        let rows = seeds["rows"]
            .as_object()
            .ok_or("missing compiler seed rows")?
            .clone();
        let fallbacks = seeds.get("fallbacks").cloned().unwrap_or_else(|| json!({}));
        let fallbacks = fallback_map(&fallbacks, fallbacks.is_object())?;
        let (owners, rows) = restore_owners(units, received, owners, rows)?;
        Ok(json!({"steps":steps,"rows":rows,"owners":owners,"fallbacks":fallbacks}))
    }

    pub fn check_command(
        path: &std::ffi::OsStr,
        receipts: &std::ffi::OsStr,
        assignment: Option<&std::ffi::OsStr>,
    ) -> std::process::ExitCode {
        use crate::module_promotion::runtime::{checked_compiler_plan, verify_checkout};
        use std::process::ExitCode;
        let run = || -> Result<()> {
            let (source, plan) = checked_compiler_plan(path)?;
            let rows = checked(&plan, &serde_json::from_slice(&std::fs::read(receipts)?)?)?;
            let rows = match assignment {
                Some(path) => {
                    restore_inputs(&plan, &serde_json::from_slice(&std::fs::read(path)?)?, rows)?
                }
                None => rows,
            };
            verify_checkout(&source)?;
            serde_json::to_writer(std::io::stdout().lock(), &rows)?;
            Ok(())
        };
        match run() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    // Recover the complete, ordered ownership list for the selected address.
    // Two compressed alternatives cannot jointly cover one logical unit.
    pub(crate) fn complete_rows(
        plan: &Value,
        selected: &Selected,
        cache: &Value,
        parts: &[Value],
    ) -> Result<Value> {
        let mut sizes = BTreeMap::new();
        for entry in cache.as_array().ok_or("missing unit inventory")? {
            sizes.entry(field(entry, "id")?).or_insert(&entry["bytes"]);
        }
        let mut owners = BTreeMap::<&str, BTreeMap<u64, Vec<&Value>>>::new();
        for row in parts {
            for (key, address) in row["origins"]
                .as_object()
                .ok_or("missing physical origins")?
            {
                let Some((id, sha)) = selected.get(key) else {
                    continue;
                };
                if address[0] == *id && address[1] == *sha {
                    let size = address[2].as_u64().ok_or("invalid origin size")?;
                    owners
                        .entry(key)
                        .or_default()
                        .entry(size)
                        .or_default()
                        .push(row);
                }
            }
        }
        let mut receipts = Rows::new();
        for (key, (id, sha)) in selected {
            let mut row = unit_row(key, &units(plan)?[key])?;
            row["version"] = json!("actions-cache");
            row["cache_id"] = json!(id);
            row["sha256"] = json!(sha);
            if let Some(alternatives) = owners.get_mut(key.as_str()) {
                for (size, candidates) in alternatives {
                    let mut remaining: BTreeSet<_> =
                        strings(&row["members"])?.into_iter().collect();
                    // verus-boundary 8d7c86c626ecc5c99965b0f54f6622daef983ce50ba9712f4352492ecf79bb43 Borrow asset and version string keys from serde for deterministic physical candidate sorting.
                    fn order<'a>(r: &&'a Value) -> (Option<&'a str>, Option<&'a str>) {
                        (r["asset"].as_str(), r["version"].as_str())
                    }
                    candidates.sort_by_key(order);
                    let mut cover = Vec::new();
                    for &part in candidates.iter() {
                        let prior = remaining.len();
                        for member in strings(&part["members"])? {
                            remaining.remove(member);
                        }
                        if contributes(prior, remaining.len()) {
                            cover.push(part)
                        }
                        if remaining.is_empty() {
                            break;
                        }
                    }
                    if remaining.is_empty() {
                        row["physical"] = json!(cover);
                        row["bytes"] = json!(size);
                        break;
                    }
                }
            }
            if row.get("physical").is_none() {
                row["bytes"] =
                    (*sizes.get(id.as_str()).ok_or("missing selected unit size")?).clone();
            }
            receipts.insert(key.to_owned(), row);
        }
        Ok(Value::Object(receipts))
    }

    #[test]
    fn cache_inventory_validates_later_duplicates_and_keeps_the_first_digest() {
        let id = "1".repeat(64);
        let first = json!({"id":id,"sha256":"a".repeat(64),"bytes":8});
        let second = json!({"id":id,"sha256":"b".repeat(64),"bytes":9});
        let cache = inventory(&json!([first, second])).unwrap();
        assert_eq!(cache.len(), 1);
        assert_eq!(cache[&id], first["sha256"]);
        for (name, invalid) in [
            ("id", json!("a".repeat(63))),
            ("sha256", json!("A".repeat(64))),
            ("bytes", json!(0)),
        ] {
            let mut row = second.clone();
            row[name] = invalid;
            assert_eq!(
                inventory(&json!([first, row])).unwrap_err().to_string(),
                "invalid compiler cache address"
            );
        }
        assert_eq!(
            inventory(&json!([first, {}])).unwrap_err().to_string(),
            "invalid compiler id"
        );
        assert_eq!(
            inventory(&json!([{"id":id}])).unwrap_err().to_string(),
            "invalid compiler sha256"
        );
        assert_eq!(
            inventory(&Value::Null).unwrap_err().to_string(),
            "invalid compiler cache inventory"
        );
    }

    #[test]
    fn restore_scope_keeps_the_little_endian_table_bounds() {
        use base64::{Engine, engine::general_purpose::STANDARD};
        use flate2::{Compression, write::ZlibEncoder};
        use std::io::Write;
        let restore = |bytes: &[u8], count: usize| {
            let mut encoder = ZlibEncoder::new(Vec::new(), Compression::fast());
            encoder.write_all(bytes).unwrap();
            let encoded = STANDARD.encode(encoder.finish().unwrap());
            let names = ["Z", "B", "C", "D", "E", "F", "G", "A", "Z"];
            restore_scope(&encoded, &names[..count]).map_err(|e| e.to_string())
        };
        assert_eq!(restore(&[], 0), Ok(vec![]));
        assert_eq!(restore(&[0x80], 8), Ok(vec!["A"]));
        assert_eq!(restore(&[0x83, 1], 9), Ok(vec!["A", "B", "Z"]));
        assert_eq!(
            restore(&[0, 2], 9),
            Err("compiler restore bit outside module table".into())
        );
        assert_eq!(
            restore(&[0, 0], 8),
            Err("compiler restore scope exceeds module count".into())
        );
        assert_eq!(
            restore(&[0], 0),
            Err("compiler restore scope exceeds module count".into())
        );
    }

    #[test]
    fn pending_preserves_context_presence_and_sorted_parent_bytes() {
        use sha2::{Digest, Sha256};
        let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
        let mut plan = json!({"mathlib":"M","targets":{"A":{"key":"a"},"B":{"key":"b"}},
            "compiler_dag":{"units":{}}});
        let mut unit = json!({"members":["B","A"],"deps":[]});
        let v2 = hash(json!([
            "lean-compiler-unit-v2",
            "M",
            [["A", "a"], ["B", "b"]]
        ]));
        let v3 = hash(json!([
            "lean-compiler-unit-v3",
            "M",
            [["A", "a"], ["B", "b"]],
            false
        ]));
        let pending = |plan: &mut Value, unit: &Value, key: &str| {
            plan["compiler_dag"]["units"] = json!({(key):unit});
            pending_unit(plan, &json!({}), key)
        };
        let legacy = pending(&mut plan, &unit, &v2).unwrap();
        assert_eq!(legacy["members"], json!(["A", "B"]));
        assert!(legacy.get("cache_id").is_none());
        unit["context"] = Value::Null;
        let explicit_null = pending(&mut plan, &unit, &v2).unwrap();
        assert_eq!(
            explicit_null["cache_id"],
            hash(json!(["lean-compiler-checkpoint-v3", v2, []]))
        );
        unit["context"] = json!(false);
        assert!(pending(&mut plan, &unit, &v2).is_err());
        let current = pending(&mut plan, &unit, &v3).unwrap();
        assert_eq!(
            current["cache_id"],
            hash(json!(["lean-compiler-checkpoint-v3", v3, []]))
        );
        unit["deps"] = json!(["Z", "Q"]);
        assert!(pending(&mut plan, &unit, &v3).is_err());
        let mut parents =
            json!({"Q":{"cache_id":"id1","sha256":"q"},"Z":{"cache_id":"id2","sha256":"z"}});
        let expected = hash(json!([
            "lean-compiler-checkpoint-v3",
            v3,
            [["Q", "id1", "q"], ["Z", "id2", "z"]]
        ]));
        assert_eq!(
            checkpoint_id(&unit, &v3, parents.as_object().unwrap()).unwrap(),
            expected
        );
        parents["Z"]["sha256"] = json!("x");
        assert_ne!(
            checkpoint_id(&unit, &v3, parents.as_object().unwrap()).unwrap(),
            expected
        );
        parents.as_object_mut().unwrap().remove("Q");
        assert_eq!(
            checkpoint_id(&unit, &v3, parents.as_object().unwrap())
                .unwrap_err()
                .to_string(),
            "missing compiler prerequisite receipt"
        );
    }

    #[test]
    fn physical_manifest_must_be_first_regular_and_bounded() {
        use flate2::{Compression, write::GzEncoder};
        use std::io::Write;
        use tar::{EntryType, Header};

        // A valid gzip stream with a raw first header permits oversized or
        // truncated tar entries without allocating the declared payload.
        let read = |path: &str, kind: EntryType, size: u64, bytes: &[u8]| {
            let mut header = Header::new_gnu();
            header.set_path(path).unwrap();
            header.set_entry_type(kind);
            header.set_size(size);
            header.set_cksum();
            let mut compressed = GzEncoder::new(Vec::new(), Compression::fast());
            compressed.write_all(header.as_bytes()).unwrap();
            compressed.write_all(bytes).unwrap();
            let archive = compressed.finish().unwrap();
            origin(archive.as_slice()).map_err(|e| e.to_string())
        };
        let name = "shard-members.json";
        let raw = br#"{"Z":{},"A":{"compiler_assembly":{"group":"G","origins":{}}}}"#;
        let regular = EntryType::Regular;
        let size = raw.len() as u64;
        let limit = 128 * 1024 * 1024;
        assert_eq!(
            read(name, regular, size, raw).unwrap(),
            json!({"group":"G","members":["A","Z"],"origins":{}})
        );
        for (path, kind, bytes) in [
            ("index.json", regular, size),
            (name, EntryType::Directory, size),
            (name, regular, 0),
            (name, regular, limit + 1),
            ("compiler-plan-v2.json", regular, 1_073_741_824),
        ] {
            assert_eq!(
                read(path, kind, bytes, raw).unwrap_err(),
                "invalid physical compiler member manifest"
            );
        }
        assert!(manifest_allowed(true, true, limit));
        assert!(read(name, regular, size + 1, raw).is_err());
        assert_eq!(
            read(name, regular, 2, b"{}").unwrap_err(),
            "empty compiler manifest"
        );
        let wrong = br#"{"A":{},"B":{"compiler_assembly":{"group":"G"}}}"#;
        assert_eq!(
            read(name, regular, wrong.len() as u64, wrong).unwrap_err(),
            "missing compiler assembly"
        );
    }

    #[test]
    fn physical_rows_keep_member_and_key_boundaries() {
        let mut plan = json!({"schema":"lean-module-shards-v1","mathlib":"M",
            "mathlib_version":"x","targets":{"A":{"key":"y"},"B":{"key":"z"}}});
        for names in [json!([]), json!(["A", "A"]), json!(["B", "A"])] {
            assert_eq!(
                physical_row(&plan, "G", &names).unwrap_err().to_string(),
                "invalid physical compiler members"
            );
        }
        assert_eq!(
            physical_row(&plan, "A..B", &Value::Null)
                .unwrap_err()
                .to_string(),
            "invalid physical group name"
        );
        let members = json!(["A", "B"]);
        let key_limit = 512 - "-G.tar.gz".len();
        plan["mathlib_version"] = json!("é".repeat(key_limit));
        let row = physical_row(&plan, "G", &members).unwrap();
        assert_eq!(field(&row, "key").unwrap().chars().count(), 512);
        plan["mathlib_version"] = json!("é".repeat(key_limit + 1));
        assert_eq!(
            physical_row(&plan, "G", &members).unwrap_err().to_string(),
            "compiler key too long"
        );
        plan["compiler_dag"] =
            json!({"seeds":{"owners":{"A":"seed"},"rows":{"seed":{"sha256":"e".repeat(64)}}}});
        assert_eq!(seed(&plan, "A").unwrap(), "e".repeat(64));
        plan["compiler_dag"]["seeds"]["rows"]["seed"]["sha256"] = json!("E".repeat(64));
        assert_eq!(
            seed(&plan, "A").unwrap_err().to_string(),
            "invalid compiler seed digest"
        );
    }

    #[test]
    fn physical_parts_bind_one_output_and_must_contribute() {
        let key = "a".repeat(64);
        let id = "b".repeat(64);
        let sha = "c".repeat(64);
        let plan = json!({
            "version":"lean-modules-root","schema":"lean-module-shards-v1",
            "mathlib":"mathlib","mathlib_version":"v4",
            "targets":{"A":{"key":"a"},"B":{"key":"b"}},
            "compiler_dag":{"units":{(&key):{"members":["A","B"]}}}
        });
        let row = json!({"cache_id":id,"sha256":sha,"bytes":20,"members":["A","B"]});
        let make = |name: &str, version: &str| {
            let mut p = physical_row(&plan, name, &json!([name])).unwrap();
            bind(&mut p, &BTreeMap::from([(name, sha.as_str())])).unwrap();
            p["group"] = json!(name);
            p["version"] = json!(version);
            p["sha256"] = json!("d".repeat(64));
            p["bytes"] = json!(11);
            p["origins"] = json!({(&key):[id,sha,20]});
            p
        };
        let a = make("A", "lean-modules-root");
        let b = make("B", "lean-modules-root-part-2");
        let check = |parts: Value| validate_physical(&plan, &key, &row, &parts);
        check(json!([a, b])).unwrap();
        check(json!([b, a])).unwrap();
        for parts in [json!([]), json!([a]), json!([a, a, b]), json!([a, b, b])] {
            assert!(check(parts).is_err());
        }
        for version in [
            "other-part-2",
            "lean-modules-root-part-1",
            "lean-modules-root-part-02",
            "lean-modules-root-part-+2",
            "lean-modules-root-part-18446744073709551616",
        ] {
            assert!(check(json!([a, make("B", version)])).is_err());
        }
        for (i, value) in [
            (0, json!("f".repeat(64))),
            (1, json!("e".repeat(64))),
            (2, json!(21)),
        ] {
            let mut changed = b.clone();
            changed["origins"][&key][i] = value;
            assert!(check(json!([a, changed])).is_err());
        }
        let mut bad = b.clone();
        bad["bytes"] = json!(0);
        assert_eq!(
            check(json!([a, bad])).unwrap_err().to_string(),
            "invalid physical receipt address"
        );
        bad["version"] = json!("lean-modules-root-part-0");
        assert_eq!(
            check(json!([a, bad])).unwrap_err().to_string(),
            "invalid compiler receipt part"
        );
        for suffix in ["", "18446744073709551616"] {
            let tag = format!("lean-modules-root-part-{suffix}");
            assert_eq!(
                part(&plan, &tag).unwrap_err().to_string(),
                suffix.parse::<u64>().unwrap_err().to_string()
            );
        }
        let mut extra = b.clone();
        extra["extra"] = json!(true);
        assert_eq!(
            check(json!([a, extra])).unwrap_err().to_string(),
            "physical receipt does not match compiler unit"
        );
    }

    #[test]
    fn physical_add_does_not_record_partial_or_unbound_claims() {
        let id = "b".repeat(64);
        let sha = "c".repeat(64);
        let plan = json!({
            "schema":"lean-module-shards-v1", "mathlib":"m", "mathlib_version":"v",
            "targets":{"A":{"key":"a"},"B":{"key":"b"}},
            "compiler_dag":{"units":{"x":{"members":["A"]},"y":{"members":["A"]}},
                "seeds":{"owners":{"B":"seed"}, "rows":{"seed":{"sha256":"d".repeat(64)}}}}
        });
        let mut origin = json!({"group":"G","members":["A","B"],
            "origins":{"x":[id,sha,1],"y":[id,sha,1]}});
        let mut physical = Physical::default();
        for (claim, message) in [
            (json!([id, sha]), "invalid origin receipt"),
            (json!([id, sha, 0]), "invalid compiler unit address"),
            (json!([id, sha, 1]), "unrelated compiler origin"),
        ] {
            origin["origins"]["y"] = claim;
            assert_eq!(
                physical
                    .add(&plan, &origin, "wrong")
                    .unwrap_err()
                    .to_string(),
                message
            );
            assert!(physical.0.is_empty());
        }
        origin["origins"].as_object_mut().unwrap().remove("y");
        assert_eq!(
            physical
                .add(&plan, &origin, "wrong")
                .unwrap_err()
                .to_string(),
            "physical checkpoint differs from selected outputs"
        );
        assert!(physical.0.is_empty());
        let mut expected = physical_row(&plan, "G", &origin["members"]).unwrap();
        bind(
            &mut expected,
            &BTreeMap::from([("A", sha.as_str()), ("B", "d".repeat(64).as_str())]),
        )
        .unwrap();
        let row = physical
            .add(&plan, &origin, field(&expected, "asset").unwrap())
            .unwrap();
        assert_eq!(row["origins"], origin["origins"]);
        assert_eq!(physical.select("x", &id, &["A"]), Some(&sha));
        assert_eq!(physical.select("x", &id, &["B"]), None);
    }

    #[test]
    fn checked_results_keeps_the_first_wire_error_and_borrows_both_maps() {
        let error = |request: &Value| checked_results(request).unwrap_err().to_string();
        assert_eq!(error(&json!({})), "invalid compiler units");
        assert_eq!(error(&json!({"units":{}})), "missing compiler receipts");
        let first = "1".repeat(64);
        let second = "2".repeat(64);
        let unit = unit_row(&first, &json!({"members":["A"]})).unwrap();
        let mut request = json!({"units":{(&first):unit},"receipts":{}});
        let (units, rows) = checked_results(&request).unwrap();
        assert!(std::ptr::eq(units, request["units"].as_object().unwrap()));
        assert!(std::ptr::eq(rows, request["receipts"].as_object().unwrap()));
        request["receipts"][&second] = Value::Null;
        request["receipts"][&first] = unit;
        assert_eq!(error(&request), "invalid compiler sha256");
        request["receipts"][&first]["sha256"] = json!("f".repeat(64));
        assert_eq!(error(&request), "invalid compiler version");
        request["receipts"][&first]["version"] = json!("actions-cache");
        assert_eq!(
            error(&request),
            "compiler receipt differs from planned inputs"
        );
        request["receipts"][&first]["bytes"] = json!(1);
        assert_eq!(error(&request), "unknown compiler receipt");
        request["units"][&second] = json!({});
        assert_eq!(error(&request), "invalid compiler sha256");
        request["units"][&first]["key"] = Value::Null;
        request["receipts"][&first]["key"] = Value::Null;
        assert_eq!(
            error(&request),
            "compiler receipt differs from planned inputs"
        );
        request["units"][&first]
            .as_object_mut()
            .unwrap()
            .remove("key");
        request["receipts"][&first]
            .as_object_mut()
            .unwrap()
            .remove("key");
        assert_eq!(
            error(&request),
            "compiler receipt differs from planned inputs"
        );
    }

    #[test]
    fn parent_checks_stop_at_the_first_invalid_checkpoint() {
        use std::cell::RefCell;
        let visited = RefCell::new(Vec::new());
        let checkpoint = |i: &usize| {
            visited.borrow_mut().push(*i);
            if *i == 2 {
                Err("missing")
            } else {
                Ok(i.to_string())
            }
        };
        let mut rows = [(0, "0"), (1, "wrong"), (2, "2"), (3, "3")];
        assert_eq!(
            bind_parents(&rows, checkpoint, || "mismatch"),
            Err("mismatch")
        );
        assert_eq!(visited.take(), [0, 1]);
        rows[1].1 = "1";
        assert_eq!(
            bind_parents(&rows, checkpoint, || "mismatch"),
            Err("missing")
        );
        assert_eq!(visited.take(), [0, 1, 2]);
    }

    #[test]
    fn checked_defers_parents_until_all_local_and_physical_fields_are_valid() {
        let unit = json!({"members":["A"],"deps":["missing"],"context":null});
        let mut plan = json!({"mathlib":"m","targets":{"A":{"key":"a"}}});
        let key = unit_identity(&plan, &unit).unwrap();
        plan["compiler_dag"]["units"] = json!({(&key):unit});
        let mut row = unit_row(&key, &unit).unwrap();
        row["sha256"] = json!("1".repeat(64));
        row["bytes"] = json!(1);
        row["version"] = json!("actions-cache");
        row["physical"] = json!([]);
        let err = |r: &Value| checked(&plan, &json!({(&key):r})).unwrap_err().to_string();
        assert_eq!(err(&row), "invalid compiler cache_id");
        row["cache_id"] = json!("bad");
        assert_eq!(err(&row), "invalid compiler worker cache address");
        row["cache_id"] = json!("2".repeat(64));
        assert_eq!(err(&row), "empty physical receipt");
        row.as_object_mut().unwrap().remove("physical");
        let mixed = json!({(&key):row,"z":{}});
        assert_eq!(
            checked(&plan, &mixed).unwrap_err().to_string(),
            "unknown compiler receipt"
        );
        assert_eq!(err(&row), "missing compiler prerequisite receipt");
        row["version"] = json!("unknown");
        assert_eq!(err(&row), "missing compiler part");
    }

    #[test]
    fn restore_preserves_first_error_and_only_redirects_owned_members() {
        let mut plan = json!({"compiler_dag":{"units":{"k":{"members":["A"],"deps":["x"]}}}});
        let err = |p: &Value, order: Value| {
            restore_inputs(p, &order, json!({}))
                .unwrap_err()
                .to_string()
        };
        assert_eq!(err(&plan, json!([])), "missing compiler seed owners");
        assert_eq!(err(&plan, json!(["unknown"])), "missing compiler members");
        plan["compiler_dag"]["names"] = json!([]);
        assert_eq!(
            err(&plan, json!(["unknown"])),
            "unknown assigned compiler unit"
        );
        assert_eq!(err(&plan, json!(["k"])), "invalid compiler key");
        plan["compiler_dag"]["seeds"] = json!({"owners":{"B":"old"},"rows":{},"fallbacks":null});
        assert_eq!(err(&plan, json!([])), "invalid compiler fallback map");
        plan["compiler_dag"]["seeds"]
            .as_object_mut()
            .unwrap()
            .remove("fallbacks");
        let part = json!({"version":"v","asset":"s","members":["A","B"]});
        let received = json!({"k":{"physical":[part]}});
        let restored = restore_inputs(&plan, &json!([]), received.clone()).unwrap();
        assert_eq!(
            restored,
            json!({"steps":[],"owners":{"A":"v/s","B":"old"},
            "rows":{"k":received["k"],"v/s":part},"fallbacks":{}})
        );
    }

    #[test]
    fn assigned_results_bind_the_exact_batch() {
        let key = "a".repeat(64);
        let row = unit_row(&key, &json!({"members":["A"]})).unwrap();
        let mut receipt = row.clone();
        receipt["bytes"] = json!(5);
        receipt["version"] = json!("actions-cache");
        receipt["sha256"] = json!("b".repeat(64));
        let request = json!({
            "phase":"units", "assignment":[key],
            "units":{(&key):row}, "receipts":{(&key):receipt},
        });
        assigned_results(&request).unwrap();
        for assignment in [json!([]), json!([key, key]), json!(["other"])] {
            let mut invalid = request.clone();
            invalid["assignment"] = assignment;
            assert!(assigned_results(&invalid).is_err());
        }
        for name in [
            "key",
            "asset",
            "fingerprint",
            "members",
            "artifact_kind",
            "sha256",
            "bytes",
        ] {
            let mut invalid = request.clone();
            invalid["receipts"][&key][name] = Value::Null;
            assert!(assigned_results(&invalid).is_err(), "{name}");
        }
        let shards = |assignment: Value, receipts: Value| {
            assigned_results(&json!({"phase":"shards","assignment":assignment,"receipts":receipts}))
        };
        shards(json!([2, 1]), json!({"lanes":[2,1]})).unwrap();
        for receipts in [
            json!({"lanes":[1,2]}),
            json!({"lanes":[2,1],"extra":true}),
            json!({"lanes":[2]}),
        ] {
            assert!(shards(json!([2, 1]), receipts).is_err());
        }
        for lanes in [json!([]), json!([2, 2]), json!([-1])] {
            assert!(shards(lanes.clone(), json!({"lanes":lanes})).is_err());
        }
    }

    #[test]
    fn physical_precedence_requires_a_single_complete_output() {
        let plan = json!({"compiler_dag":{"units":{"k":{"members":["A","B"],"deps":[]}}}});
        let cache = Inventory::from([("k".to_string(), "cached".to_string())]);
        let mut physical = Physical::default();
        physical.record("k", "k", "physical", 5, ["A".to_string()]);
        physical.record("k", "k", "other", 5, ["B".to_string()]);
        physical.record("k", "k", "physical", 6, ["B".to_string()]);
        physical.record("k", "other", "physical", 5, ["B".to_string()]);
        assert_eq!(select(&plan, &cache, &physical).unwrap()["k"].1, "cached");
        physical.record("k", "k", "physical", 5, ["B".to_string()]);
        assert_eq!(select(&plan, &cache, &physical).unwrap()["k"].1, "physical");
    }

    #[test]
    fn worker_receipts_and_prerequisites() {
        use sha2::{Digest, Sha256};
        let source = "b".repeat(40);
        let version = format!("lean-modules-{source}");
        let check = |plan: &Value, receipts: &Value, ok: bool| {
            let result = checked(plan, receipts);
            assert_eq!(result.is_ok(), ok, "{result:?}");
            if ok {
                assert_eq!(result.unwrap(), *receipts);
            }
        };
        let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
        let mut plan = json!({"kind":"compiler","version":version,"source":source,"mathlib":"mathlib","mathlib_version":"v4.29.0","schema":"lean-module-shards-v1","targets":{"A":{"key":"a"},"B":{"key":"b"}},"compiler_dag":{"units":{}}});
        let mut receipts = json!({});
        let mut deps = json!([]);
        let mut parents = json!([]);
        let mut keys = vec![];
        for (name, input) in [("A", "a"), ("B", "b")] {
            let key = hash(json!([
                "lean-compiler-unit-v3",
                "mathlib",
                [[name, input]],
                true
            ]));
            let id = hash(json!(["lean-compiler-checkpoint-v3", key, parents]));
            let asset = format!("compiler-unit-{key}.tar.gz");
            plan["compiler_dag"]["units"][&key] =
                json!({"context":true,"members":[name],"deps":deps});
            receipts[&key] = json!({"key":asset,"asset":asset,"fingerprint":key,"members":[name],"artifact_kind":"compiler","cache_id":id,"version":"actions-cache","sha256":"c".repeat(64),"bytes":45});
            deps = json!([key]);
            parents = json!([[key, id, "c".repeat(64)]]);
            keys.push(key);
        }
        check(&plan, &receipts, true);
        let first = &keys[0];
        let second = &keys[1];
        let restore = |plan: &Value, order: Value, received: Value, ok: bool| {
            let result =
                checked(plan, &received).and_then(|rows| restore_inputs(plan, &order, rows));
            assert_eq!(result.is_ok(), ok, "{result:?}");
            result.unwrap_or(Value::Null)
        };
        let mut worker = plan.clone();
        worker["compiler_dag"]["names"] = json!(["A", "B"]);
        worker["compiler_dag"]["seeds"] =
            json!({"rows":{"old":{"asset":"old"}},"owners":{"A":"old"},"fallbacks":{"B":"old"}});
        // zlib-compressed little-endian masks for the empty set and bit zero.
        worker["compiler_dag"]["units"][first]["restore"] = json!("eAEDAAAAAAE=");
        worker["compiler_dag"]["units"][second]["restore"] = json!("eAFjBAAAAgAC");
        let parent = json!({(first):receipts[first]});
        let task = restore(&worker, json!([second]), parent.clone(), true);
        assert_eq!(task["owners"]["A"], *first);
        assert_eq!(task["rows"][first], receipts[first]);
        assert_eq!(task["fallbacks"]["B"], "old");
        assert_eq!(task["steps"], json!([{"unit":second,"restore":["A"]}]));
        let batch = restore(&worker, json!(keys), json!({}), true);
        assert_eq!(batch["steps"][0]["restore"], json!([]));
        assert_eq!(batch["steps"][1]["restore"], json!(["A"]));
        assert_eq!(
            restore(&worker, json!([]), receipts.clone(), true)["steps"],
            json!([])
        );
        for invalid in [
            json!([second]),
            json!([second, first]),
            json!([first, first]),
            json!(["unknown"]),
        ] {
            restore(&worker, invalid, json!({}), false);
        }
        let mut changed = worker.clone();
        changed["targets"]["B"]["key"] = json!("different");
        restore(&changed, json!([second]), parent.clone(), false);
        let mut truncated = worker.clone();
        truncated["compiler_dag"]["units"][second]["restore"] = json!("eAFjBAA=");
        restore(&truncated, json!([second]), parent.clone(), false);
        worker["compiler_dag"]["names"] = json!([]);
        restore(&worker, json!([second]), parent, false);
        let mut missing = receipts.clone();
        missing.as_object_mut().unwrap().remove(first);
        check(&plan, &missing, false);
        for (k, v) in [
            ("bytes", json!(0)),
            ("sha256", json!("4".repeat(64))),
            ("cache_id", json!("e".repeat(64))),
            ("physical", json!([])),
            ("physical", json!([{}])),
            ("members", json!(["B"])),
        ] {
            let mut altered = receipts.clone();
            altered[first][k] = v;
            check(&plan, &altered, false);
        }
        let key = hash(json!(["lean-compiler-unit-v2", "mathlib", [["A", "a"]]]));
        let asset = format!("compiler-unit-{key}.tar.gz");
        plan["compiler_dag"]["units"] = json!({(key.clone()):{"members":["A"],"part":20}});
        for part in [19, 20, 27, 28] {
            let old = json!({(key.clone()):{"key":asset,"asset":asset,"fingerprint":key,"members":["A"],"artifact_kind":"compiler","version":format!("{version}-part-{part}"),"sha256":"1".repeat(64),"bytes":1}});
            check(&plan, &old, (20..28).contains(&part));
        }
    }
}
