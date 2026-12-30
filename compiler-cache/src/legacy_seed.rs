//! Identify a complete legacy Actions seed before consulting its publisher and cache inventory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary aa5b82d1a2ef36504372040d437dd44605732535187588ae4a2904f7ea4cfd8b Embed the original index observer and its call with include_str! and concat!.
fn wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\nwrite_seed_wire(sys.argv[1])\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 13ac4f5c7bd7a321bc83b04bf782e9314139793f3135ac3bed7676a93ad14314 Embed the original checkout observer and its call with include_str! and concat!.
fn identity_wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\njson.dump(observe_checkout(*sys.argv[1:]), sys.stdout, separators=(',', ':'))\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8e6df907944fa76e5a1997eb7c05a4c870b7b91215b4b22179071ef95f74750 Embed the original restore planner and its call with include_str! and concat!.
fn plan_wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\njson.dump(observe_plan(*sys.argv[1:4], sys.argv[4:]), sys.stdout, separators=(',', ':'))\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1b1dee1e244ed250a638460c7762009369109bb9057837e5fbfe74fa56e845af Embed the original installer and planner with include_str! and concat!.
fn install_reader() -> &'static str {
    concat!(
        include_str!("actions_install.py"),
        "\n",
        include_str!("python_json_wire.py"),
        "\nprint(json.dumps(observe_plan(*sys.argv[1:4], sys.argv[4:], install), separators=(',', ':')))\n"
    )
}

/// The complete runtime domain binds the platform, toolchain and schema.
/// The historical address includes every observed field except the added runtime.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (runtime || common), result.1 == !runtime,
))]
pub fn address_membership(runtime: bool, common: bool) -> (bool, bool) {
    (runtime || common, !runtime)
}

/// Complete recovery skips reports. An explicit scope includes only the extras
/// and groups intersecting the Lake import closure. An empty scope selects nothing.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected ==
    ((!scoped && !report) || (scoped && nonempty && (extras || intersects))),
))]
pub fn restore_entry(
    scoped: bool,
    nonempty: bool,
    report: bool,
    extras: bool,
    intersects: bool,
) -> bool {
    (!scoped && !report) || (scoped && nonempty && (extras || intersects))
}

/// A requested all-or-nothing restore may commit only when every selected payload verified.
/// The complete output describes a nonempty, unscoped, fully recovered snapshot.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (requested && (!required || !missing)),
    result.1 == (requested && complete && !scoped && !missing),
))]
pub fn installation(
    requested: bool,
    required: bool,
    missing: bool,
    complete: bool,
    scoped: bool,
) -> (bool, bool) {
    (
        requested && (!required || !missing),
        requested && complete && !scoped && !missing,
    )
}

/// A seed index may name its immutable snapshot only after all required inventories agree.
#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures admitted == (
    complete && owner && entries && fingerprints && sources && coverage
)))]
pub fn complete_seed(
    complete: bool,
    owner: bool,
    entries: bool,
    fingerprints: bool,
    sources: bool,
    coverage: bool,
) -> bool {
    complete && owner && entries && fingerprints && sources && coverage
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (digest_matches && 1 <= shards && shards <= 8),
))]
pub fn seed_group(digest_matches: bool, shards: usize) -> bool {
    digest_matches && shards >= 1 && shards <= 8
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (1 <= modules && modules <= 4),
))]
pub fn seed_shard(modules: usize) -> bool {
    modules >= 1 && modules <= 4
}

#[cfg(test)]
#[test]
fn scoped_and_unscoped_restore_membership() {
    for (scoped, nonempty, extras, report, intersects, expected) in [
        (false, false, false, false, false, true),
        (false, false, false, true, false, false),
        (false, false, true, false, false, true),
        (true, false, true, false, false, false),
        (true, true, true, false, false, true),
        (true, true, false, false, true, true),
        (true, true, false, false, false, false),
        (true, true, false, true, false, false),
    ] {
        assert_eq!(
            restore_entry(scoped, nonempty, report, extras, intersects),
            expected
        );
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
// verus-boundary 0adf69785a356069456d11b23d60130f784b8a9930ab3d2eaa904b91b55bebd9 Embed the original command suite as test data via include_str!.
fn seed_fixtures() -> &'static str {
    include_str!("../tests/legacy_seed.py")
}

#[cfg(test)]
#[test]
fn command_layout_sizes_match_seed_policy() {
    let cases: Vec<(Vec<Vec<String>>, bool)> =
        crate::fixture_json(seed_fixtures(), "SEED_LAYOUT_CASES = ");
    for (layout, expected) in cases {
        assert_eq!(
            seed_group(true, layout.len()) && layout.iter().all(|shard| seed_shard(shard.len())),
            expected
        );
    }
}

#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Owner {
    commit: String,
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "ref"))]
    reference: String,
    run: String,
    attempt: String,
}
const DEV: &str = "refs/heads/dev";
const INTEGRATION: &str = "refs/heads/integration-";
#[cfg(verus_keep_ghost)]
verus! {
spec fn positive(b:Seq<u8>)->bool{b.len()>0 && b[0]!=48 && forall|i:int|0<=i<b.len()==>48<=#[trigger]b[i]<=57}
spec fn allowed(c:u8)->bool{
    48<=c<=57 || 65<=c<=90 || 97<=c<=122 || c==46 || c==95 || c==47 || c==45
}
spec fn reference_view(t:Seq<char>)->bool{
    let b=vstd::utf8::encode_utf8(t);
    let p=INTEGRATION.spec_bytes();
    t==DEV@ || (p.is_prefix_of(b) && p.len()<b.len() &&
        forall |i:int|p.len()<=i<b.len()==>allowed(#[trigger] b[i]))
}
spec fn lower_hex(b:Seq<u8>,n:int)->bool{
    b.len()==n && forall|i:int|0<=i<b.len()==>(48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
spec fn owned(o:&Owner)->bool{
    lower_hex(vstd::utf8::encode_utf8(o.commit@),40) && reference_view(o.reference@)
    && positive(vstd::utf8::encode_utf8(o.run@)) && positive(vstd::utf8::encode_utf8(o.attempt@))
}
spec fn segment(b:Seq<u8>,start:int,end:int)->bool{
    start<end && !(end==start+1 && b[start]==46) && !(end==start+2 && b[start]==46 && b[start+1]==46)
}
// Read one byte at a time. A slash ends the current component, including
// an empty one. At end of input the final component is checked the same way.
spec fn components(b:Seq<u8>,start:int,i:int)->bool decreases b.len()-i{
    if i>=b.len(){segment(b,start,i)}
    else if b[i]==47{segment(b,start,i) && components(b,i+1,i+1)}
    else{components(b,start,i+1)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==positive(value.spec_bytes())))]
fn decimal(value: &str) -> bool {
    let b = value.as_bytes();
    if b.is_empty() || b[0] == b'0' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant b@==value.spec_bytes(),i<=b.len(),forall|j:int|0<=j<i==>48<=#[trigger]b@[j]<=57,
        decreases b.len()-i,
    ))]
    while i < b.len() {
        if b[i] < b'0' || b[i] > b'9' {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!positive(b@));}
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==lower_hex(b@,n as int)))]
fn hexadecimal(b: &[u8], n: usize) -> bool {
    if b.len() != n {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=b.len(),forall |j:int|0<=j<i==>(48<=#[trigger] b@[j]<=57 || 97<=b@[j]<=102),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        let c = b[i];
        if !((c >= b'0' && c <= b'9') || (c >= b'a' && c <= b'f')) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==allowed(c)))]
fn suffix_byte(c: u8) -> bool {
    c >= b'0' && c <= b'9'
        || c >= b'A' && c <= b'Z'
        || c >= b'a' && c <= b'z'
        || c == b'.'
        || c == b'_'
        || c == b'/'
        || c == b'-'
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==reference_view(s@)))]
fn valid_reference(s: &str) -> bool {
    if s == DEV {
        return true;
    }
    let p = INTEGRATION.as_bytes();
    let b = s.as_bytes();
    if b.len() <= p.len() || !b.starts_with(p) {
        return false;
    }
    let mut i = p.len();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant s@!=DEV@,b@==s.spec_bytes(),p@==INTEGRATION.spec_bytes(),p.len()<=i<=b.len(),forall|j:int|p.len()<=j<i==>allowed(#[trigger] b@[j]),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        if !suffix_byte(b[i]) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==owned(owner)))]
fn valid_owner(owner: &Owner) -> bool {
    let reference = valid_reference(owner.reference.as_str());
    hexadecimal(owner.commit.as_str().as_bytes(), 40)
        && reference
        && decimal(owner.run.as_str())
        && decimal(owner.attempt.as_str())
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires start<=end<=b.len(),ensures ok==segment(b@,start as int,end as int)))]
fn valid_segment(b: &[u8], start: usize, end: usize) -> bool {
    start < end
        && !(end - start == 1 && b[start] == b'.')
        && !(end - start == 2 && b[start] == b'.' && b[start + 1] == b'.')
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==components(path.spec_bytes(),0,0)))]
fn valid_path(path: &str) -> bool {
    let b = path.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant b@==path.spec_bytes(),start<=i<=b.len(),components(b@,start as int,i as int)==components(b@,0,0),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        if b[i] == b'/' {
            if !valid_segment(b, start, i) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(!components(path.spec_bytes(),0,0));}
                return false;
            }
            start = i + 1;
        }
        i += 1;
    }
    valid_segment(b, start, i)
}

type Fields<T> = std::collections::BTreeMap<String, T>;
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Binding {
    canonical: String,
    fields: Option<Fields<String>>,
    has_runtime: bool,
}
#[cfg_attr(not(verus_keep_ghost), derive(Serialize))]
struct Addresses {
    prefix: String,
    snapshot_prefix: String,
    legacy_prefix: Option<String>,
}
const BINDING_TYPE: &str = "runtime binding must be an object";
const BINDING_FIELDS: &str = "missing runtime binding field";
const V1: &str = "lean-shard-index-v1-";
const V2: &str = "lean-shard-index-v2-";
const SNAP: &str = "snapshot-";

type Rows<'a, T> = std::collections::btree_map::Iter<'a, String, T>;
#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
spec fn texts(xs:Seq<&str>)->Seq<Text>{xs.map(|_:int,s:&str|s@)}
proof fn add_text(xs:Seq<&str>,s:&str) ensures texts(xs.push(s))==texts(xs).push(s@){vstd::assert_seqs_equal!(texts(xs.push(s)),texts(xs).push(s@));}

trait Wire{
    spec fn ordered<T>(m:&Fields<T>)->Seq<(String,T)>;
    spec fn pending<T>(it:&Rows<T>)->Seq<(String,T)>;
    spec fn hash(t:Text)->Text;
    spec fn object(xs:Seq<Text>)->Text;
    fn rows<'a,T>(m:&'a Fields<T>)->(it:Rows<'a,T>) ensures Self::pending(&it)==Self::ordered(m);
    fn next<'a,T>(it:&mut Rows<'a,T>)->(r:Option<(&'a String,&'a T)>) ensures match r {
        None=>Self::pending(old(it)).len()==0,
        Some((k,v))=>Self::pending(old(it)).len()>0 && (*k,*v)==Self::pending(old(it))[0]
            && Self::pending(final(it))==Self::pending(old(it)).drop_first(),
    };
    fn sha(text:&str)->(h:String) ensures h@==Self::hash(text@);
    fn joined(w:&[&str])->(s:String) ensures s@==Self::object(texts(w@));
    fn prefix(version:&str,h:&str)->(s:String) ensures s@==version@+h@+"-"@;
    fn snapshot(p:&str)->(s:String) ensures s@==p@+SNAP@;
    fn historical(p:&str,h:&str)->(s:String) ensures s@==p@+SNAP@+h@+"-"@;
}
type Keys=(Text,Text,Option<Text>);
type Wires=(Seq<Text>,Seq<Text>);
spec fn common(k:Text)->bool{
    k=="arch"@ || k=="mathlib"@ || k=="os"@ || k=="schema"@
}
spec fn wires(xs:Seq<(String,String)>,d:Seq<Text>,l:Seq<Text>)->Wires
    decreases xs.len()
{
    if xs.len()==0{(d,l)}else{
        let k=xs[0].0@;
        let w=xs[0].1@;
        wires(xs.drop_first(),if k=="runtime"@ || common(k){d.push(w)}else{d},
            if k!="runtime"@{l.push(w)}else{l})
    }
}
spec fn address_keys(a:Addresses)->Keys{(a.prefix@,a.snapshot_prefix@,match a.legacy_prefix{None=>None,Some(p)=>Some(p@)})}
spec fn addresses_view(r:Result<Addresses,&'static str>)->Result<Keys,Text>{
    match r{
        Err(s)=>Err(s@),
        Ok(a)=>Ok(address_keys(a)),
    }
}
spec fn expected<W:Wire>(b:&Binding)->Result<Keys,Text>{
    if !b.has_runtime{
        let p=V1@+W::hash(b.canonical@)+"-"@;
        Ok((p,p+SNAP@,None))
    }else{match b.fields{
        None=>Err(BINDING_TYPE@),
        Some(m)=>{
            let (domain,old)=wires(W::ordered(&m),Seq::empty(),Seq::empty());
            if domain.len()!=5{Err(BINDING_FIELDS@)}else{
                let h=W::hash(W::object(old));
                let p=V2@+W::hash(W::object(domain))+"-"@;
                Ok((p,p+SNAP@+h+"-"@,Some(V1@+h+"-"@)))
            }
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Wire {
    fn rows<'a, T>(m: &'a Fields<T>) -> Rows<'a, T>;
    fn next<'a, T>(it: &mut Rows<'a, T>) -> Option<(&'a String, &'a T)>;
    fn sha(text: &str) -> String;
    fn joined(w: &[&str]) -> String;
    fn prefix(version: &str, h: &str) -> String;
    fn snapshot(p: &str) -> String;
    fn historical(p: &str, h: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(o=>ensures
    (texts(o.0@),texts(o.1@))==wires(W::ordered(m),Seq::empty(),Seq::empty()),
))]
fn fields<W: Wire>(m: &Fields<String>) -> (Vec<&str>, Vec<&str>) {
    let mut domain = Vec::new();
    let mut legacy = Vec::new();
    let mut it = W::rows(m);
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(texts(domain@),Seq::<Text>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant wires(W::pending(&it),texts(domain@),texts(legacy@))==wires(W::ordered(m),Seq::empty(),Seq::empty()),
        decreases W::pending(&it).len(),
    ))]
    loop {
        let Some((key, wire)) = W::next(&mut it) else {
            return (domain, legacy);
        };
        let w = wire.as_str();
        let k = key.as_str();
        let (in_domain, in_legacy) = address_membership(
            k == "runtime",
            k == "arch" || k == "mathlib" || k == "os" || k == "schema",
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(in_domain==(key@=="runtime"@ || common(key@)));
            assert(in_legacy==(key@!="runtime"@));
            assert(wires(W::pending(&it),if in_domain{texts(domain@).push(w@)}else{texts(domain@)},
                 if in_legacy{texts(legacy@).push(w@)}else{texts(legacy@)})==wires(W::ordered(m),Seq::empty(),Seq::empty()));
        }
        if in_domain {
            #[cfg(verus_keep_ghost)]
            proof! {add_text(domain@,w);}
            domain.push(w);
        }
        if in_legacy {
            #[cfg(verus_keep_ghost)]
            proof! {add_text(legacy@,w);}
            legacy.push(w);
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures addresses_view(out)==expected::<W>(b)))]
fn addresses<W: Wire>(b: &Binding) -> Result<Addresses, &'static str> {
    if !b.has_runtime {
        let prefix = W::prefix(V1, W::sha(b.canonical.as_str()).as_str());
        return Ok(Addresses {
            snapshot_prefix: W::snapshot(prefix.as_str()),
            prefix,
            legacy_prefix: None,
        });
    }
    let Some(ref m) = b.fields else {
        return Err(BINDING_TYPE);
    };
    let (domain, legacy) = fields::<W>(m);
    if domain.len() != 5 {
        return Err(BINDING_FIELDS);
    }
    let prefix = W::prefix(V2, W::sha(W::joined(&domain).as_str()).as_str());
    let historical = W::sha(W::joined(&legacy).as_str());
    Ok(Addresses {
        snapshot_prefix: W::historical(prefix.as_str(), historical.as_str()),
        legacy_prefix: Some(W::prefix(V1, historical.as_str())),
        prefix,
    })
}

type Scope = std::collections::BTreeSet<String>;
type Group = Vec<Vec<String>>;
type Entries = Fields<String>;

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct PlanInputs {
    entries: Entries,
    layout: Fields<Group>,
    scope: Option<Scope>,
}
#[cfg(verus_keep_ghost)]
verus! {
type Members=Map<Text,Text>;
trait Selection:Wire{
    type Pairs;
    spec fn left(it:&Self::Pairs)->Seq<(String,String)>;
    spec fn layout(m:&Fields<Group>,name:Text)->Option<Group>;
    spec fn scope(s:&Scope)->Set<Text>;
    spec fn members(m:&Entries)->Members;
    fn take(m:Entries)->(it:Self::Pairs) ensures Self::left(&it)==Self::ordered(&m);
    fn pop(it:&mut Self::Pairs)->(r:Option<(String,String)>) ensures match r{
        None=>Self::left(old(it)).len()==0,
        Some(p)=>Self::left(old(it)).len()>0 && p==Self::left(old(it))[0] && Self::left(final(it))==Self::left(old(it)).drop_first(),
    };
    fn group<'a>(m:&'a Fields<Group>,k:&str)->(r:Option<&'a Group>) ensures (match r{None=>None,Some(g)=>Some(*g)})==Self::layout(m,k@);
    fn has(s:&Scope,k:&str)->(v:bool) ensures v==Self::scope(s).contains(k@);
    fn empty_scope(s:&Scope)->(v:bool) ensures v==(Self::scope(s)==Set::<Text>::empty());
    fn empty_entries()->(m:Entries) ensures Self::members(&m)==Map::<Text,Text>::empty();
    fn append(m:&mut Entries,k:String,v:String) ensures Self::members(final(m))==Self::members(old(m)).insert(k@,v@);
}
spec fn hit(shard:Seq<String>,s:Set<Text>)->bool{
    exists|j:int|0<=j<shard.len() && s.contains((#[trigger]shard[j])@)
}
spec fn intersects(g:Seq<Vec<String>>,s:Set<Text>)->bool{
    exists|i:int|0<=i<g.len() && hit((#[trigger]g[i])@,s)
}
spec fn selected<S:Selection>(k:Text,m:&Fields<Group>,scope:&Option<Scope>)->bool{
    match *scope{
        None=>k!="report"@,
        Some(s)=>S::scope(&s)!=Set::<Text>::empty() && (k=="extras"@ ||
            (S::layout(m,k) matches Some(g) && intersects(g@,S::scope(&s)))),
    }
}
spec fn restore<S:Selection>(xs:Seq<(String,String)>,layout:&Fields<Group>,scope:&Option<Scope>,m:Members)->Members
    decreases xs.len()
{
    if xs.len()==0{m}else{
        let (k,v)=xs[0];
        restore::<S>(xs.drop_first(),layout,scope,if selected::<S>(k@,layout,scope){m.insert(k@,v@)}else{m})
    }
}
spec fn plan_view<S:Selection>(p:&PlanInputs)->Members{
    restore::<S>(S::ordered(&p.entries),&p.layout,&p.scope,Map::empty())
}
}
#[cfg(not(verus_keep_ghost))]
trait Selection: Wire {
    type Pairs;
    fn take(m: Entries) -> Self::Pairs;
    fn pop(it: &mut Self::Pairs) -> Option<(String, String)>;
    fn group<'a>(m: &'a Fields<Group>, k: &str) -> Option<&'a Group>;
    fn has(s: &Scope, k: &str) -> bool;
    fn empty_scope(s: &Scope) -> bool;
    fn empty_entries() -> Entries;
    fn append(m: &mut Entries, k: String, v: String);
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==hit(xs@,S::scope(scope))))]
fn shard_match<S: Selection>(xs: &[String], scope: &Scope) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant j<=xs.len(),forall|k:int|0<=k<j==> !S::scope(scope).contains((#[trigger] xs@[k])@),
        decreases xs.len()-j,
    ))]
    while j < xs.len() {
        if S::has(scope, xs[j].as_str()) {
            return true;
        }
        j += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==intersects(g@,S::scope(scope))))]
fn group_match<S: Selection>(g: &Group, scope: &Scope) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=g.len(),forall|j:int|0<=j<i==> !hit((#[trigger] g@[j])@,S::scope(scope)),
        decreases g.len()-i,
    ))]
    while i < g.len() {
        if shard_match::<S>(&g[i], scope) {
            return true;
        }
        i += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==selected::<S>(k@,layout,scope)))]
fn includes<S: Selection>(k: &str, layout: &Fields<Group>, scope: &Option<Scope>) -> bool {
    let (nonempty, intersects) = match scope {
        None => (false, false),
        Some(s) => {
            let overlap = match S::group(layout, k) {
                Some(g) => group_match::<S>(g, s),
                None => false,
            };
            (!S::empty_scope(s), overlap)
        }
    };
    restore_entry(
        scope.is_some(),
        nonempty,
        k == "report",
        k == "extras",
        intersects,
    )
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures S::members(&out)==plan_view::<S>(&p)))]
fn select<S: Selection>(p: PlanInputs) -> Entries {
    let PlanInputs {
        entries,
        layout,
        scope,
    } = p;
    let mut it = S::take(entries);
    let mut out = S::empty_entries();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant restore::<S>(S::left(&it),&layout,&scope,S::members(&out))==plan_view::<S>(&p),
        decreases S::left(&it).len(),
    ))]
    loop {
        let Some((k, v)) = S::pop(&mut it) else {
            return out;
        };
        if includes::<S>(k.as_str(), &layout, &scope) {
            S::append(&mut out, k, v)
        }
    }
}

type Names<'a> = std::collections::BTreeSet<&'a str>;
type Groups = Fields<(String, Group)>;
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Index {
    state: String,
    binding: Binding,
    owner: Owner,
    layout: Groups,
    entries: Entries,
    fingerprints: Entries,
    sources: Entries,
    required: Fields<Vec<String>>,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Seed:Selection{
    spec fn names(m:&Names)->Set<Text>;
    fn empty_names<'a>()->(r:Names<'a>) ensures Self::names(&r)==Set::<Text>::empty();
    fn add<'a>(m:&mut Names<'a>,s:&'a str)->(new:bool)
        ensures Self::names(final(m))==Self::names(old(m)).insert(s@), new== !Self::names(old(m)).contains(s@);
}
spec fn extend_names(xs:Seq<String>,done:Set<Text>)->Option<Set<Text>>
    decreases xs.len()
{
    if xs.len()==0{Some(done)}else if xs[0]@.len()==0 || done.contains(xs[0]@){None}
    else{extend_names(xs.drop_first(),done.insert(xs[0]@))}
}
spec fn extend_group(g:Seq<Vec<String>>,done:Set<Text>)->Option<Set<Text>>
    decreases g.len()
{
    if g.len()==0{Some(done)}else if !(1<=g[0].len()<=4){None}
    else{match extend_names(g[0]@,done){
        None=>None,Some(t)=>extend_group(g.drop_first(),t)
    }}
}
spec fn inventory<S:Seed>(xs:Seq<(String,(String,Group))>,done:Set<Text>)->Option<Set<Text>>
    decreases xs.len()
{
    if xs.len()==0{Some(done)}else{
        let (k,(c,g))=xs[0];
        if k@!=S::hash(c@)|| !(1<=g.len()<=8){None}
        else{match extend_group(g@,done){
            None=>None,Some(t)=>inventory::<S>(xs.drop_first(),t)
        }}
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Seed: Selection {
    fn empty_names<'a>() -> Names<'a>;
    fn add<'a>(m: &mut Names<'a>, s: &'a str) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    (if ok{Some(S::names(final(done)))}else{None})==extend_names(xs@,S::names(old(done))),
))]
fn add_modules<'a, S: Seed>(xs: &'a [String], done: &mut Names<'a>) -> bool {
    let mut j = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(xs@.skip(0),xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant j<=xs.len(),extend_names(xs@.skip(j as int),S::names(done))==extend_names(xs@,S::names(old(done))),
        decreases xs.len()-j,
    ))]
    while j < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(xs@.skip(j as int).drop_first(),xs@.skip(j+1));}
        let s = xs[j].as_str();
        if s.is_empty() || !S::add(done, s) {
            return false;
        }
        j += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    (if ok{Some(S::names(final(done)))}else{None})==extend_group(g@,S::names(old(done))),
))]
fn add_shards<'a, S: Seed>(g: &'a Group, done: &mut Names<'a>) -> bool {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(g@.skip(0),g@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=g.len(),extend_group(g@.skip(i as int),S::names(done))==extend_group(g@,S::names(old(done))),
        decreases g.len()-i,
    ))]
    while i < g.len() {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(g@.skip(i as int).drop_first(),g@.skip(i+1));}
        if !seed_shard(g[i].len()) || !add_modules::<S>(&g[i], done) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (match r{None=>None,Some(m)=>Some(S::names(&m))})==inventory::<S>(S::ordered(layout),Set::empty()),
))]
fn module_inventory<S: Seed>(layout: &Groups) -> Option<Names<'_>> {
    let mut done = S::empty_names();
    let mut it = S::rows(layout);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant inventory::<S>(S::pending(&it),S::names(&done))==inventory::<S>(S::ordered(layout),Set::empty()),
        decreases S::pending(&it).len(),
    ))]
    loop {
        let Some((k, (canonical, g))) = S::next(&mut it) else {
            return Some(done);
        };
        if !seed_group(k.as_str() == S::sha(canonical.as_str()).as_str(), g.len()) {
            return None;
        }
        if !add_shards::<S>(g, &mut done) {
            return None;
        }
    }
}

type Required = Fields<Vec<String>>;
const LAYOUT_ERROR: &str = "invalid Actions shard layout or module";
const INCOMPLETE: &str = "invalid complete Actions shard index";
#[cfg(verus_keep_ghost)]
verus! {
trait Snapshot:Seed{
    spec fn keys<T>(m:&Fields<T>)->Set<Text>;
    fn contains<T>(m:&Fields<T>,k:&str)->(r:bool) ensures r==Self::keys(m).contains(k@);
    fn equal_keys<T>(m:&Fields<T>,e:&Entries)->(r:bool) ensures r==(Self::keys(m)==Self::keys(e));
    fn source_keys(n:Names,s:&Entries)->(r:bool) ensures r==(Self::names(&n)==Self::keys(s));
    fn key(p:&str,run:&str,a:&str)->(s:String) ensures s@==p@+run@+"-"@+a@;
}
spec fn digests<S:Snapshot>(xs:Seq<(String,String)>,layout:Option<&Groups>)->bool
    decreases xs.len()
{
    if xs.len()==0{true}else{
        let (k,v)=xs[0];
        (match layout{None=>true,Some(g)=>S::keys(g).contains(k@)||k@=="extras"@||k@=="report"@})
            && lower_hex(vstd::utf8::encode_utf8(v@),64) && digests::<S>(xs.drop_first(),layout)
    }
}
spec fn real_group(xs:Seq<(String,Vec<String>)>,layout:Set<Text>)->bool
    decreases xs.len()
{
    xs.len()!=0 && (layout.contains(xs[0].0@)||real_group(xs.drop_first(),layout))
}
spec fn unique_paths(ps:Seq<String>,seen:Set<Text>)->bool decreases ps.len(){
    ps.len()==0 || (components(vstd::utf8::encode_utf8(ps[0]@),0,0) && !seen.contains(ps[0]@)
        && unique_paths(ps.drop_first(),seen.insert(ps[0]@)))
}
spec fn covered(xs:Seq<(String,Vec<String>)>,entries:Set<Text>)->bool decreases xs.len(){
    if xs.len()==0{true}else{
        let (k,ps)=xs[0];
        entries.contains(k@) && ps.len()>0 && unique_paths(ps@,Set::empty()) && covered(xs.drop_first(),entries)
    }
}
spec fn admitted<S:Snapshot>(index:&Index,modules:Set<Text>)->bool{
    index.state@=="complete"@ && owned(&index.owner)
    && digests::<S>(S::ordered(&index.entries),Some(&index.layout))
    && S::keys(&index.entries)==S::keys(&index.fingerprints)
    && digests::<S>(S::ordered(&index.fingerprints),None)
    && modules==S::keys(&index.sources) && digests::<S>(S::ordered(&index.sources),None)
    && real_group(S::ordered(&index.required),S::keys(&index.layout))
    && covered(S::ordered(&index.required),S::keys(&index.entries))
}
spec fn snapshot<S:Snapshot>(index:&Index)->Result<Text,Text>{
    match inventory::<S>(S::ordered(&index.layout),Set::empty()){
        None=>Err(LAYOUT_ERROR@),
        Some(modules)=>if !admitted::<S>(index,modules){Err(INCOMPLETE@)}else{
            match expected::<S>(&index.binding){
                Err(e)=>Err(e),
                Ok(a)=>Ok(a.1+index.owner.run@+"-"@+index.owner.attempt@)
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Snapshot: Seed {
    fn contains<T>(m: &Fields<T>, k: &str) -> bool;
    fn equal_keys<T>(m: &Fields<T>, e: &Entries) -> bool;
    fn source_keys(n: Names, s: &Entries) -> bool;
    fn key(p: &str, run: &str, a: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==digests::<S>(S::ordered(m),layout)))]
fn valid_digests<S: Snapshot>(m: &Entries, layout: Option<&Groups>) -> bool {
    let mut it = S::rows(m);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant digests::<S>(S::pending(&it),layout)==digests::<S>(S::ordered(m),layout),
        decreases S::pending(&it).len(),
    ))]
    loop {
        let Some((k, v)) = S::next(&mut it) else {
            return true;
        };
        if let Some(g) = layout {
            let name = k.as_str();
            if !S::contains(g, name) && name != "extras" && name != "report" {
                return false;
            }
        }
        if !hexadecimal(v.as_str().as_bytes(), 64) {
            return false;
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==real_group(S::ordered(r),S::keys(g))))]
fn requires_group<S: Snapshot>(r: &Required, g: &Groups) -> bool {
    let mut it = S::rows(r);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant real_group(S::pending(&it),S::keys(g))==real_group(S::ordered(r),S::keys(g)),
        decreases S::pending(&it).len(),
    ))]
    loop {
        let Some((key, _)) = S::next(&mut it) else {
            return false;
        };
        if S::contains(g, key.as_str()) {
            return true;
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==unique_paths(xs@,Set::empty())))]
fn valid_paths<S: Snapshot>(xs: &[String]) -> bool {
    let mut seen = S::empty_names();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(xs@.skip(0),xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),unique_paths(xs@.skip(i as int),S::names(&seen))==unique_paths(xs@,Set::empty()),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(xs@.skip(i as int).drop_first(),xs@.skip(i+1));}
        let p = xs[i].as_str();
        if !valid_path(p) || !S::add(&mut seen, p) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==covered(S::ordered(r),S::keys(e))))]
fn required_entries<S: Snapshot>(r: &Required, e: &Entries) -> bool {
    let mut it = S::rows(r);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant covered(S::pending(&it),S::keys(e))==covered(S::ordered(r),S::keys(e)),
        decreases S::pending(&it).len(),
    ))]
    loop {
        let Some((k, ps)) = S::next(&mut it) else {
            return true;
        };
        if !S::contains(e, k.as_str()) || ps.is_empty() || !valid_paths::<S>(ps) {
            return false;
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (match r{Err(s)=>Err(s@),Ok(s)=>Ok(s@)})==snapshot::<S>(i),
))]
fn snapshot_key<S: Snapshot>(i: &Index) -> Result<String, &'static str> {
    let Some(modules) = module_inventory::<S>(&i.layout) else {
        return Err(LAYOUT_ERROR);
    };
    let entries = valid_digests::<S>(&i.entries, Some(&i.layout));
    let fingerprints =
        S::equal_keys(&i.entries, &i.fingerprints) && valid_digests::<S>(&i.fingerprints, None);
    let sources = S::source_keys(modules, &i.sources) && valid_digests::<S>(&i.sources, None);
    let coverage = requires_group::<S>(&i.required, &i.layout)
        && required_entries::<S>(&i.required, &i.entries);
    if !complete_seed(
        i.state.as_str() == "complete",
        valid_owner(&i.owner),
        entries,
        fingerprints,
        sources,
        coverage,
    ) {
        return Err(INCOMPLETE);
    }
    let prefix = addresses::<S>(&i.binding)?.snapshot_prefix;
    Ok(S::key(
        prefix.as_str(),
        i.owner.run.as_str(),
        i.owner.attempt.as_str(),
    ))
}

const PYTHON: &str = "python3";
struct Reply {
    success: bool,
    code: Option<i32>,
    out: Vec<u8>,
    err: Vec<u8>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Observation {
    binding: Binding,
    owner: Owner,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Codec:Snapshot{
    type Fault;
    spec fn error(s:Text)->Self::Fault;
    spec fn lossy(e:Seq<u8>)->Self::Fault;
    spec fn identity(b:Seq<u8>)->Result<Observation,Self::Fault>;
    spec fn parsed_index(b:Seq<u8>)->Result<Index,Self::Fault>;
    spec fn parsed_plan(b:Seq<u8>)->Result<PlanInputs,Self::Fault>;
    spec fn encoded(k:Keys,o:Owner)->Result<String,Self::Fault>;
    spec fn json(m:Members)->Result<String,Self::Fault>;
    fn failure(s:&'static str)->(e:Self::Fault) ensures e==Self::error(s@);
    fn stderr(b:&[u8])->(e:Self::Fault) ensures e==Self::lossy(b@);
    fn decode_id(b:&[u8])->(r:Result<Observation,Self::Fault>) ensures r==Self::identity(b@);
    fn decode_index(b:&[u8])->(r:Result<Index,Self::Fault>) ensures r==Self::parsed_index(b@);
    fn decode_plan(b:&[u8])->(r:Result<PlanInputs,Self::Fault>) ensures r==Self::parsed_plan(b@);
    fn encode_id(a:Addresses,o:Owner)->(r:Result<String,Self::Fault>) ensures r==Self::encoded(address_keys(a),o);
    fn encode_plan(m:&Entries)->(r:Result<String,Self::Fault>) ensures r==Self::json(Self::members(m));
}
trait Driver<P>:Sized{
    type File;
    type Data:Codec;
    spec fn program(self)->(Self,Result<Self::File,<Self::Data as Codec>::Fault>);
    spec fn read_file(self,program:Text,argv:Seq<&str>,path:P)->(Self,Result<Reply,<Self::Data as Codec>::Fault>);
    spec fn response(self,program:Text,argv:Seq<&str>,exe:Self::File,root:P,state:P,args:Seq<Self::File>)->(Self,Result<Reply,<Self::Data as Codec>::Fault>);
    spec fn logged(self,b:Seq<u8>)->Self;
    spec fn printed(self,s:Text)->Self;
    fn exe(&mut self)->(r:Result<Self::File,<Self::Data as Codec>::Fault>) ensures (*final(self),r)==old(self).program();
    fn read(&mut self,program:&str,argv:[&str;4],file:P)->(r:Result<Reply,<Self::Data as Codec>::Fault>)
        ensures (*final(self),r)==old(self).read_file(program@,argv@,file);
    fn observe(&mut self,program:&str,argv:[&str;4],exe:Self::File,root:P,state:P,args:&[Self::File])->(r:Result<Reply,<Self::Data as Codec>::Fault>)
        ensures (*final(self),r)==old(self).response(program@,argv@,exe,root,state,args@);
    fn diagnostic(&mut self,b:&[u8]) ensures *final(self)==old(self).logged(b@);
    fn line(&mut self,s:&str) ensures *final(self)==old(self).printed(s@);
}
spec fn switches(script:&str)->Seq<&str>{seq!["-I","-B","-c",script]}
spec fn checkout<P,D:Driver<P>>(d:D,script:&str,root:P,state:P,args:Seq<D::File>)->(D,Result<Reply,<D::Data as Codec>::Fault>){
    let (next,r)=d.program();
    match r{
        Err(e)=>(next,Err(e)),
        Ok(path)=>next.response(PYTHON@,switches(script),path,root,state,args),
    }
}
spec fn identify<C:Codec>(r:Result<Reply,C::Fault>)->Result<String,C::Fault>{
    match r{
        Err(e)=>Err(e),
        Ok(o)=>if !o.success{Err(C::lossy(o.err@))}else{
            match C::identity(o.out@){
                Err(e)=>Err(e),
                Ok(v)=>match expected::<C>(&v.binding){Err(s)=>Err(C::error(s)),Ok(k)=>C::encoded(k,v.owner)}
            }
        }
    }
}
spec fn text_result<E>(r:Result<String,E>)->Result<Text,E>{match r{Ok(s)=>Ok(s@),Err(e)=>Err(e)}}
spec fn validate_result<C:Codec>(r:Result<Reply,C::Fault>)->Result<Text,C::Fault>{
    match r{
        Err(e)=>Err(e),
        Ok(o)=>if !o.success{Err(C::lossy(o.err@))}else{
            match C::parsed_index(o.out@){
                Err(e)=>Err(e),
                Ok(i)=>match snapshot::<C>(&i){Err(s)=>Err(C::error(s)),Ok(k)=>Ok(k)}
            }
        }
    }
}
spec fn plan_result<P,D:Driver<P>>(d:D,r:Result<Reply,<D::Data as Codec>::Fault>)->(D,Result<u8,<D::Data as Codec>::Fault>){
    match r{
        Err(e)=>(d,Err(e)),
        Ok(o)=>if !o.success{(d.logged(o.err@),Ok(if o.code==Some(2i32){2}else{1}))}else{
            match D::Data::parsed_plan(o.out@){
                Err(e)=>(d,Err(e)),
                Ok(p)=>match D::Data::json(plan_view::<D::Data>(&p)){
                    Err(e)=>(d,Err(e)),
                    Ok(s)=>(d.printed(s@),Ok(0)),
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Codec: Snapshot {
    type Fault;
    fn failure(s: &'static str) -> Self::Fault;
    fn stderr(b: &[u8]) -> Self::Fault;
    fn decode_id(b: &[u8]) -> Result<Observation, Self::Fault>;
    fn decode_index(b: &[u8]) -> Result<Index, Self::Fault>;
    fn decode_plan(b: &[u8]) -> Result<PlanInputs, Self::Fault>;
    fn encode_id(a: Addresses, o: Owner) -> Result<String, Self::Fault>;
    fn encode_plan(m: &Entries) -> Result<String, Self::Fault>;
}
#[cfg(not(verus_keep_ghost))]
trait Driver<P>: Sized {
    type File;
    type Data: Codec;
    fn exe(&mut self) -> Result<Self::File, <Self::Data as Codec>::Fault>;
    fn read(
        &mut self,
        program: &str,
        argv: [&str; 4],
        file: P,
    ) -> Result<Reply, <Self::Data as Codec>::Fault>;
    fn observe(
        &mut self,
        program: &str,
        argv: [&str; 4],
        exe: Self::File,
        root: P,
        state: P,
        args: &[Self::File],
    ) -> Result<Reply, <Self::Data as Codec>::Fault>;
    fn diagnostic(&mut self, b: &[u8]);
    fn line(&mut self, s: &str);
}
#[cfg_attr(verus_keep_ghost,verus_spec(a=>ensures a@==switches(script)))]
fn argv(script: &str) -> [&str; 4] {
    ["-I", "-B", "-c", script]
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(d),r)==checkout::<P,D>(*old(d),script,root,state,args@),
))]
fn observe<P, D: Driver<P>>(
    d: &mut D,
    script: &str,
    root: P,
    state: P,
    args: &[D::File],
) -> Result<Reply, <D::Data as Codec>::Fault> {
    let exe = d.exe()?;
    d.observe(PYTHON, argv(script), exe, root, state, args)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures ({
    let (after,response)=checkout::<P,D>(*old(d),script,root,state,Seq::empty());
    *final(d)==after && r==identify::<D::Data>(response)
})))]
fn checkout_identity<P, D: Driver<P>>(
    d: &mut D,
    script: &str,
    root: P,
    state: P,
) -> Result<String, <D::Data as Codec>::Fault> {
    let args: &[D::File] = &[];
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(args@,Seq::<D::File>::empty());}
    let reply = observe(d, script, root, state, args)?;
    if !reply.success {
        return Err(D::Data::stderr(&reply.err));
    }
    let v = D::Data::decode_id(&reply.out)?;
    let a = match addresses::<D::Data>(&v.binding) {
        Err(s) => return Err(D::Data::failure(s)),
        Ok(a) => a,
    };
    D::Data::encode_id(a, v.owner)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures ({
    let (after,response)=old(d).read_file(PYTHON@,switches(script),path);
    *final(d)==after && text_result(r)==validate_result::<D::Data>(response)
})))]
fn validate<P, D: Driver<P>>(
    d: &mut D,
    script: &str,
    path: P,
) -> Result<String, <D::Data as Codec>::Fault> {
    let reply = d.read(PYTHON, argv(script), path)?;
    if !reply.success {
        return Err(D::Data::stderr(&reply.err));
    }
    let index = D::Data::decode_index(&reply.out)?;
    match snapshot_key::<D::Data>(&index) {
        Ok(k) => Ok(k),
        Err(s) => Err(D::Data::failure(s)),
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures ({
    let (after,response)=checkout::<P,D>(*old(d),script,root,state,args@);
    (*final(d),r)==plan_result::<P,D>(after,response)
})))]
fn checkout_plan<P, D: Driver<P>>(
    d: &mut D,
    script: &str,
    root: P,
    state: P,
    args: &[D::File],
) -> Result<u8, <D::Data as Codec>::Fault> {
    let o = observe(d, script, root, state, args)?;
    if !o.success {
        d.diagnostic(&o.err);
        return Ok(match o.code {
            Some(2) => 2,
            _ => 1,
        });
    }
    let p = D::Data::decode_plan(&o.out)?;
    let selected = select::<D::Data>(p);
    let json = D::Data::encode_plan(&selected)?;
    d.line(json.as_str());
    Ok(0)
}

type Verified = Fields<Option<String>>;
const WRONG_KEYS: &str = "physical shard observations differ from the restore plan";
const NO_MODE: &str = "missing installation mode";
struct Decision<'a> {
    commit: bool,
    complete: bool,
    count: usize,
    missing: Names<'a>,
    requested: usize,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Stage:Codec{
    spec fn physical(v:&Verified,k:Text)->Option<Text>;
    fn actual<'a>(v:&'a Verified,k:&str)->(r:Option<&'a str>) ensures
        (match r{None=>None,Some(s)=>Some(s@)})==Self::physical(v,k@);
    fn count(v:&Names)->(n:usize) ensures n==Self::names(v).len();
    fn requested(m:&Entries)->(n:usize) ensures n==Self::members(m).dom().len();
}
type Split=(Set<Text>,Set<Text>);
type DecisionView=(bool,bool,nat,Set<Text>,nat);
spec fn classified<S:Stage>(rows:Seq<(String,String)>,verified:&Verified,a:Set<Text>,m:Set<Text>)->Split
    decreases rows.len()
{
    if rows.len()==0{(a,m)}else{
        let (k,d)=rows[0];
        if S::physical(verified,k@)==Some(d@){
            classified::<S>(rows.drop_first(),verified,a.insert(d@),m)
        }else{classified::<S>(rows.drop_first(),verified,a,m.insert(d@))}
    }
}
spec fn outcome<S:Stage>(v:Decision)->DecisionView{
    (v.commit,v.complete,v.count as nat,S::names(&v.missing),v.requested as nat)
}
spec fn decision<S:Stage>(m:&Entries,v:&Verified,required:bool,complete:bool,scoped:bool)->Option<DecisionView>{
    if S::keys(v)!=S::keys(m){None}else{
        let (a,missing)=classified::<S>(S::ordered(m),v,Set::empty(),Set::empty());
        let n=S::members(m).dom().len();
        let commit=n>0 && (!required || missing.len()==0);
        Some((commit,n>0 && complete && !scoped && missing.len()==0,if commit{a.len()}else{0nat},missing,n))
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Stage: Codec {
    fn actual<'a>(v: &'a Verified, k: &str) -> Option<&'a str>;
    fn count(v: &Names) -> usize;
    fn requested(m: &Entries) -> usize;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (S::names(&r.0),S::names(&r.1))==classified::<S>(S::ordered(m),v,Set::empty(),Set::empty()),
))]
fn classify<'a, S: Stage>(m: &'a Entries, v: &Verified) -> (Names<'a>, Names<'a>) {
    let mut a = S::empty_names();
    let mut missing = S::empty_names();
    let mut it = S::rows(m);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant classified::<S>(S::pending(&it),v,S::names(&a),S::names(&missing))==classified::<S>(S::ordered(m),v,Set::empty(),Set::empty()),
        decreases S::pending(&it).len(),
    ))]
    loop {
        let Some((key, digest)) = S::next(&mut it) else {
            return (a, missing);
        };
        let d = digest.as_str();
        let same = match S::actual(v, key.as_str()) {
            Some(actual) => actual == d,
            None => false,
        };
        if same {
            S::add(&mut a, d);
        } else {
            S::add(&mut missing, d);
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (match r{None=>None,Some(d)=>Some(outcome::<S>(d))})==decision::<S>(m,v,required,complete,scoped),
))]
fn decide<'a, S: Stage>(
    m: &'a Entries,
    v: &Verified,
    required: bool,
    complete: bool,
    scoped: bool,
) -> Option<Decision<'a>> {
    if !S::equal_keys(v, m) {
        return None;
    }
    let (available, missing) = classify::<S>(m, v);
    let requested = S::requested(m);
    let (commit, complete) = installation(
        requested != 0,
        required,
        S::count(&missing) != 0,
        complete,
        scoped,
    );
    let count = if commit { S::count(&available) } else { 0 };
    Some(Decision {
        commit,
        complete,
        count,
        missing,
        requested,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
trait Protocol:Stage+Sized{
    type Value;
    spec fn plan(v:Self::Value)->Result<PlanInputs,Self::Fault>;
    spec fn required(v:Self::Value)->Option<bool>;
    spec fn entries(m:Members)->Self::Value;
    spec fn verified(v:Self::Value)->Result<Verified,Self::Fault>;
    spec fn summary(d:DecisionView)->Self::Value;
    spec fn command(commit:bool,result:Self::Value)->Self::Value;
    spec fn receipt(d:DecisionView,timing:Self::Value)->Self::Value;
    fn parse(v:&Self::Value)->(r:Result<PlanInputs,Self::Fault>) ensures r==Self::plan(*v);
    fn mode(v:&Self::Value)->(r:Option<bool>) ensures r==Self::required(*v);
    fn encode(m:&Entries)->(r:Self::Value) ensures r==Self::entries(Self::members(m));
    fn physical_entries(v:&Self::Value)->(r:Result<Verified,Self::Fault>) ensures r==Self::verified(*v);
    fn result(d:&Decision)->(r:Self::Value) ensures r==Self::summary(outcome::<Self>(*d));
    fn instruction(c:bool,v:&Self::Value)->(r:Self::Value) ensures r==Self::command(c,*v);
    fn timing(d:&Decision,t:&Self::Value)->(r:Self::Value) ensures r==Self::receipt(outcome::<Self>(*d),*t);
}
trait Channel<C:Protocol>:Sized{
    spec fn read(self)->(Self,Result<C::Value,C::Fault>);
    spec fn write(self,v:C::Value)->(Self,Result<(),C::Fault>);
    fn receive(&mut self)->(r:Result<C::Value,C::Fault>) ensures (*final(self),r)==old(self).read();
    fn send(&mut self,v:&C::Value)->(r:Result<(),C::Fault>) ensures (*final(self),r)==old(self).write(*v);
}
spec fn acknowledge<C:Protocol,H:Channel<C>>(h:H,d:DecisionView)->(H,Result<(C::Value,C::Value),C::Fault>){
    let result=C::summary(d);
    let (after,sent)=h.write(C::command(d.0,result));
    match sent{
        Err(e)=>(after,Err(e)),
        Ok(())=>{
            let (end,r)=after.read();
            match r{Err(e)=>(end,Err(e)),Ok(t)=>(end,Ok((result,C::receipt(d,t))))}
        }
    }
}
spec fn exchange<C:Protocol,H:Channel<C>>(h:H,m:&Entries,required:bool,complete:bool,scoped:bool)->(H,Result<(C::Value,C::Value),C::Fault>){
    let (after,sent)=h.write(C::entries(C::members(m)));
    match sent{
        Err(e)=>(after,Err(e)),
        Ok(())=>{
            let (stage,r)=after.read();
            match r{
                Err(e)=>(stage,Err(e)),
                Ok(v)=>match C::verified(v){
                    Err(e)=>(stage,Err(e)),
                    Ok(verified)=>match decision::<C>(m,&verified,required,complete,scoped){
                        None=>(stage,Err(C::error(WRONG_KEYS@))),
                        Some(d)=>acknowledge::<C,H>(stage,d),
                    }
                }
            }
        }
    }
}
spec fn authorization<C:Protocol,H:Channel<C>>(h:H,complete:bool,out:(H,Result<(C::Value,C::Value),C::Fault>))->bool{
    let (after,r)=h.read();
    match r{
        Err(e)=>out==(after,Err(e)),
        Ok(req)=>match C::plan(req){
            Err(e)=>out==(after,Err(e)),
            Ok(p)=>match C::required(req){
                None=>out==(after,Err(C::error(NO_MODE@))),
                Some(mode)=>exists |m:Entries| #[trigger] C::members(&m)==plan_view::<C>(&p) && out==exchange::<C,H>(after,&m,mode,complete,p.scope.is_some()),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Protocol: Stage {
    type Value;
    fn parse(v: &Self::Value) -> Result<PlanInputs, Self::Fault>;
    fn mode(v: &Self::Value) -> Option<bool>;
    fn encode(m: &Entries) -> Self::Value;
    fn physical_entries(v: &Self::Value) -> Result<Verified, Self::Fault>;
    fn result(d: &Decision) -> Self::Value;
    fn instruction(c: bool, v: &Self::Value) -> Self::Value;
    fn timing(d: &Decision, t: &Self::Value) -> Self::Value;
}
#[cfg(not(verus_keep_ghost))]
trait Channel<C: Protocol>: Sized {
    fn receive(&mut self) -> Result<C::Value, C::Fault>;
    fn send(&mut self, v: &C::Value) -> Result<(), C::Fault>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(h),r)==acknowledge::<C,H>(*old(h),outcome::<C>(*d))))]
fn confirm<C: Protocol, H: Channel<C>>(
    h: &mut H,
    d: &Decision,
) -> Result<(C::Value, C::Value), C::Fault> {
    let result = C::result(d);
    h.send(&C::instruction(d.commit, &result))?;
    let timing = h.receive()?;
    Ok((result, C::timing(d, &timing)))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(h),r)==exchange::<C,H>(*old(h),m,required,complete,scoped),
))]
fn stage<C: Protocol, H: Channel<C>>(
    h: &mut H,
    m: &Entries,
    required: bool,
    complete: bool,
    scoped: bool,
) -> Result<(C::Value, C::Value), C::Fault> {
    h.send(&C::encode(m))?;
    let staged = h.receive()?;
    let v = C::physical_entries(&staged)?;
    let Some(d) = decide::<C>(m, &v, required, complete, scoped) else {
        return Err(C::failure(WRONG_KEYS));
    };
    confirm::<C, H>(h, &d)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures authorization::<C,H>(*old(h),complete,(*final(h),r))))]
fn authorize_install<C: Protocol, H: Channel<C>>(
    h: &mut H,
    complete: bool,
) -> Result<(C::Value, C::Value), C::Fault> {
    let request = h.receive()?;
    let observed = C::parse(&request)?;
    let scoped = observed.scope.is_some();
    let selected = select::<C>(observed);
    let Some(required) = C::mode(&request) else {
        return Err(C::failure(NO_MODE));
    };
    stage::<C, H>(h, &selected, required, complete, scoped)
}

const NO_OBSERVATIONS: &str = "missing shard observation stream";
const NO_COMMANDS: &str = "missing shard command stream";
const FAILED_INSTALL: &str = "Actions shard installation did not finish";
const RECEIPT: &str = "LEAN_ACTIONS_CACHE ";
struct Status {
    success: bool,
    code: Option<i32>,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Installer<P,C:Protocol>:Driver<P,Data=C>{
    type Child;
    type Reader;
    type Writer;
    type Pipe:Channel<C>;
    spec fn launch(self,program:Text,argv:Seq<&str>,exe:Self::File,root:P,state:P,args:Seq<Self::File>)->(Self,Result<Self::Child,C::Fault>);
    spec fn output(self,c:Self::Child)->(Self,Self::Child,Option<Self::Reader>);
    spec fn input(self,c:Self::Child)->(Self,Self::Child,Option<Self::Writer>);
    spec fn streams(r:Self::Reader,w:Self::Writer)->Self::Pipe;
    spec fn closed(self,p:Self::Pipe)->Self;
    spec fn waited(self,c:Self::Child)->(Self,Result<Status,C::Fault>);
    spec fn same_path(p:P,s:Text)->bool;
    spec fn number(v:C::Value)->Option<u64>;
    spec fn sent(self,p:Text,v:C::Value)->Self;
    fn spawn(&mut self,program:&str,args:[&str;4],exe:Self::File,root:P,state:P,tail:&[Self::File])->(r:Result<Self::Child,C::Fault>)
        ensures (*final(self),r)==old(self).launch(program@,args@,exe,root,state,tail@);
    fn reader(&mut self,c:&mut Self::Child)->(r:Option<Self::Reader>) ensures (*final(self),*final(c),r)==old(self).output(*old(c));
    fn writer(&mut self,c:&mut Self::Child)->(r:Option<Self::Writer>) ensures (*final(self),*final(c),r)==old(self).input(*old(c));
    fn connect(r:Self::Reader,w:Self::Writer)->(p:Self::Pipe) ensures p==Self::streams(r,w);
    fn close(&mut self,p:Self::Pipe) ensures *final(self)==old(self).closed(p);
    fn wait(&mut self,c:Self::Child)->(r:Result<Status,C::Fault>) ensures (*final(self),r)==old(self).waited(c);
    fn at(state:P,label:&str)->(r:bool) ensures r==Self::same_path(state,label@);
    fn requested(v:&C::Value)->(r:Option<u64>) ensures r==Self::number(*v);
    fn print(&mut self,prefix:&str,v:&C::Value) ensures *final(self)==old(self).sent(prefix@,*v);
}
type Answer<C> = Result<(<C as Protocol>::Value,<C as Protocol>::Value),<C as Codec>::Fault>;
type Exit<C,D>=(D,Result<u8,<C as Codec>::Fault>);
spec fn finished<P,C:Protocol,D:Installer<P,C>>(d:D,c:D::Child,r:Answer<C>)->Exit<C,D>{
    let (after,w)=d.waited(c);
    match w{
        Err(e)=>(after,Err(e)),
        Ok(status)=>if status.code==Some(2i32){(after,Ok(2))}
        else{match r{
            Err(e)=>(after,Err(e)),
            Ok((result,receipt))=>if !status.success{(after,Err(C::error(FAILED_INSTALL@)))}
            else{
                let shown=if D::number(result)==Some(0u64){after}else{after.sent(RECEIPT@,receipt)};
                (shown.sent(""@,result),Ok(0))
            }
        }}
    }
}
spec fn running<P,C:Protocol,D:Installer<P,C>>(d:D,c:D::Child,state:P,out:Exit<C,D>)->bool{
    let (first,child,r)=d.output(c);
    match r{
        None=>out==(first,Err(C::error(NO_OBSERVATIONS@))),
        Some(reader)=>{
            let (second,next,w)=first.input(child);
            match w{
                None=>out==(second,Err(C::error(NO_COMMANDS@))),
                Some(writer)=>exists|p:D::Pipe,a:Answer<C>|
                    #[trigger] authorization::<C,D::Pipe>(D::streams(reader,writer),D::same_path(state,"complete"@),(p,a))
                    && out==finished::<P,C,D>(second.closed(p),next,a),
            }
        }
    }
}
spec fn installed<P,C:Protocol,D:Installer<P,C>>(d:D,script:&str,root:P,state:P,tail:Seq<D::File>,out:Exit<C,D>)->bool{
    let (first,r)=d.program();
    match r{
        Err(e)=>out==(first,Err(e)),
        Ok(exe)=>{
            let (after,result)=first.launch(PYTHON@,switches(script),exe,root,state,tail);
            match result{
                Err(e)=>out==(after,Err(e)),
                Ok(child)=>running::<P,C,D>(after,child,state,out),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Installer<P, C: Protocol>: Driver<P, Data = C> {
    type Child;
    type Reader;
    type Writer;
    type Pipe: Channel<C>;
    fn spawn(
        &mut self,
        program: &str,
        args: [&str; 4],
        exe: Self::File,
        root: P,
        state: P,
        tail: &[Self::File],
    ) -> Result<Self::Child, C::Fault>;
    fn reader(&mut self, c: &mut Self::Child) -> Option<Self::Reader>;
    fn writer(&mut self, c: &mut Self::Child) -> Option<Self::Writer>;
    fn connect(r: Self::Reader, w: Self::Writer) -> Self::Pipe;
    fn close(&mut self, p: Self::Pipe);
    fn wait(&mut self, c: Self::Child) -> Result<Status, C::Fault>;
    fn at(state: P, label: &str) -> bool;
    fn requested(v: &C::Value) -> Option<u64>;
    fn print(&mut self, prefix: &str, v: &C::Value);
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(d),r)==finished::<P,C,D>(*old(d),child,answer),
))]
fn finish_install<P, C: Protocol, D: Installer<P, C>>(
    d: &mut D,
    child: D::Child,
    answer: Result<(C::Value, C::Value), C::Fault>,
) -> Result<u8, C::Fault> {
    let status = d.wait(child)?;
    if let Some(2) = status.code {
        return Ok(2);
    }
    let (result, receipt) = answer?;
    if !status.success {
        return Err(C::failure(FAILED_INSTALL));
    }
    if !matches!(D::requested(&result), Some(0)) {
        d.print(RECEIPT, &receipt)
    }
    d.print("", &result);
    Ok(0)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures running::<P,C,D>(*old(d),child,state,(*final(d),r))))]
fn run_install<P, C: Protocol, D: Installer<P, C>>(
    d: &mut D,
    child: D::Child,
    state: P,
) -> Result<u8, C::Fault> {
    let mut child = child;
    let Some(reader) = d.reader(&mut child) else {
        return Err(C::failure(NO_OBSERVATIONS));
    };
    let Some(writer) = d.writer(&mut child) else {
        return Err(C::failure(NO_COMMANDS));
    };
    let mut streams = D::connect(reader, writer);
    let answer = authorize_install::<C, _>(&mut streams, D::at(state, "complete"));
    d.close(streams);
    finish_install::<P, C, D>(d, child, answer)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures installed::<P,C,D>(*old(d),script,root,state,tail@,(*final(d),r))))]
fn checkout_install<P: Copy, C: Protocol, D: Installer<P, C>>(
    d: &mut D,
    script: &str,
    root: P,
    state: P,
    tail: &[D::File],
) -> Result<u8, C::Fault> {
    let exe = d.exe()?;
    let child = d.spawn(PYTHON, argv(script), exe, root, state, tail)?;
    run_install::<P, C, D>(d, child, state)
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod runtime {
    use super::{
        Addresses, Channel, Codec, Decision, Driver, Entries, Fields, Group, Index, Installer,
        Names, Observation, Owner, PlanInputs, Protocol, Reply, Rows, SNAP, Scope, Seed, Selection,
        Snapshot, Stage, Status, Verified, Wire, identity_wire_reader, plan_wire_reader,
        wire_reader,
    };

    use crate::observer_io::{receive, send};
    use serde::Serialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};

    use std::error::Error;
    use std::io::{BufRead, BufReader, Write};
    use std::path::Path;
    use std::process::{Command, ExitCode, Stdio};

    // verus-boundary 27bc38631c4a12002f65f898f93e123a4fab7278fd2a9bfb074cc5de70cc45db Compute SHA-256 of the supplied canonical UTF-8 bytes with sha2 and lowercase hex formatting.
    fn sha(text: &str) -> String {
        format!("{:x}", Sha256::digest(text.as_bytes()))
    }

    struct Native;
    impl Wire for Native {
        // verus-boundary 68f6abc09ff34b82766d537fac448af39cf47a37d3223e72632e9cb544e7d52a Borrow the native string-keyed BTreeMap in its original ascending order.
        fn rows<'a, T>(m: &'a Fields<T>) -> Rows<'a, T> {
            m.iter()
        }
        // verus-boundary 0f614beb45caa8b5d6208cb6a708653fee0942562384936655a1c870d732d381 Observe the next native key and value or iterator exhaustion.
        fn next<'a, T>(it: &mut Rows<'a, T>) -> Option<(&'a String, &'a T)> {
            it.next()
        }
        // verus-boundary 23dd184bd52375f81ad1c2c6ae0c3f94a441355ec40715c526b0ee34a659c6e3 Forward the supplied canonical bytes to the original sha2 formatter.
        fn sha(text: &str) -> String {
            sha(text)
        }
        // verus-boundary 57aa750b5cce424ed7602f4b8d2e5f0d18437199d7f53c03faa383ed16c23dd9 Join the supplied canonical field encodings with commas inside braces.
        fn joined(w: &[&str]) -> String {
            format!("{{{}}}", w.join(","))
        }
        // verus-boundary 5af1d8549b74c7eb64536efa331810d08c15a5dea6d552f7a70bf6dcce3a0c26 Format the supplied version and SHA-256 text with one trailing dash.
        fn prefix(version: &str, h: &str) -> String {
            format!("{version}{h}-")
        }
        // verus-boundary 01db53544ac7b7b972ace6f8502d7c697992d9dbc780a674d80b0179b978a996 Append the fixed snapshot label to the supplied prefix.
        fn snapshot(p: &str) -> String {
            format!("{p}{SNAP}")
        }
        // verus-boundary 693384191c2e2e6344d608bfa833f364e6ef38510a14fd34f3c600617cdf1cb0 Format the supplied snapshot prefix and historical digest with one trailing dash.
        fn historical(p: &str, h: &str) -> String {
            format!("{p}{SNAP}{h}-")
        }
    }
    #[cfg(test)]
    use super::Binding;
    #[cfg(test)]
    impl Binding {
        fn addresses(&self) -> Result<Addresses, Box<dyn Error>> {
            Ok(super::addresses::<Native>(self)?)
        }
    }
    impl Codec for Native {
        type Fault = Box<dyn Error>;
        // verus-boundary 5d1926682e71e7b291e6f9120893c24ebebf2efddb069b9b6f6ad0e65a1676e2 Box a supplied static error without changing its message.
        fn failure(s: &'static str) -> Self::Fault {
            s.into()
        }
        // verus-boundary 1cea42d036ba7f035d42f48a031cd6e955f62cf77c6f76634b5395b726255a41 Convert the original stderr bytes to an owned lossy UTF-8 error.
        fn stderr(b: &[u8]) -> Self::Fault {
            String::from_utf8_lossy(b).into_owned().into()
        }
        // verus-boundary 0c9155eb8be8378ab11f332b3e46d402c70b3c6b9fa9228cfca4ec1f2829f786 Use serde to decode the supplied checkout observation bytes.
        fn decode_id(b: &[u8]) -> Result<Observation, Self::Fault> {
            Ok(serde_json::from_slice(b)?)
        }
        // verus-boundary 59d7ed5c158d7dfcaa9cb48b06f4104440088be20c55894f44dac5e21d07d67a Use serde to decode the original index wire and enforce the existing fields.
        fn decode_index(b: &[u8]) -> Result<Index, Self::Fault> {
            Ok(serde_json::from_slice(b)?)
        }
        // verus-boundary 3394f090e6643b7a33084429df6e52f6b6f3b9bceacc5a13f8730227f72f01e4 Use serde to decode the supplied plan bytes.
        fn decode_plan(b: &[u8]) -> Result<PlanInputs, Self::Fault> {
            Ok(serde_json::from_slice(b)?)
        }
        // verus-boundary 464d94525e1eb4074ae94f57124cca3b512b315dbe69f56a054dc5c5137789c0 Serialize the original flattened address and observed owner via serde.
        fn encode_id(address: Addresses, owner: Owner) -> Result<String, Self::Fault> {
            #[derive(Serialize)]
            struct Identity {
                #[serde(flatten)]
                address: Addresses,
                owner: Owner,
            }
            Ok(serde_json::to_string(&Identity { address, owner })?)
        }
        // verus-boundary d9f3bae3961d046b1b26e74f208fe530cebf2899537545449dd3cc2b4221d392 Serialize the supplied selected entries through serde.
        fn encode_plan(m: &Entries) -> Result<String, Self::Fault> {
            Ok(serde_json::to_string(m)?)
        }
    }
    // verus-boundary ee2cda84bb72e30c2e137946ecca10d187ef4fc8086f25ba6fea6f613af23a9b Read the native success status, exit code, stdout and stderr.
    fn reply(o: std::process::Output) -> Reply {
        Reply {
            success: o.status.success(),
            code: o.status.code(),
            out: o.stdout,
            err: o.stderr,
        }
    }
    impl<'a> Driver<&'a Path> for Native {
        type File = std::path::PathBuf;
        type Data = Native;
        // verus-boundary 6033a5e9873e2b3149a4a88e24f26ad46c0b4aee8241062713e8494bbc34a672 Forward the current executable path or its native I/O error.
        fn exe(&mut self) -> Result<Self::File, Box<dyn Error>> {
            Ok(std::env::current_exe()?)
        }
        // verus-boundary ff99ebc08762c0b87a3f8df22634324cf77c1a42598937e3689af805deca3969 Execute the supplied program, arguments and index path and capture native output.
        fn read(
            &mut self,
            program: &str,
            argv: [&str; 4],
            file: &'a Path,
        ) -> Result<Reply, Box<dyn Error>> {
            Ok(reply(Command::new(program).args(argv).arg(file).output()?))
        }
        // verus-boundary 10edb84c1b60409507aac17e34d67279049c49fa4d9830a2626b45468a762c16 Execute the supplied observer, executable, paths and argument tail and capture native output.
        fn observe(
            &mut self,
            program: &str,
            argv: [&str; 4],
            exe: Self::File,
            root: &'a Path,
            state: &'a Path,
            args: &[Self::File],
        ) -> Result<Reply, Box<dyn Error>> {
            Ok(reply(
                Command::new(program)
                    .args(argv)
                    .arg(exe)
                    .arg(root)
                    .arg(state)
                    .args(args)
                    .output()?,
            ))
        }
        // verus-boundary fb728cf908da78692a64482bf28baf1047d6cccbf4032936e243f6a29f52438c Write lossy UTF-8 bytes to stderr without adding a newline.
        fn diagnostic(&mut self, b: &[u8]) {
            eprint!("{}", String::from_utf8_lossy(b))
        }
        // verus-boundary a0c8d5303c314ac2392d82063d7b84f8f0f5ddeeac36e5fd3e18cef16d8b830b Write a single supplied string and line terminator to stdout.
        fn line(&mut self, s: &str) {
            println!("{s}")
        }
    }
    // verus-boundary b4a0839791dcb4a4fe402b97c947dd7e6b1ac82f8050656a1fec0d3c0042fdae Bind the embedded identity input and original native paths to the verified observer.
    pub(crate) fn checkout_identity(root: &Path, state: &Path) -> Result<String, Box<dyn Error>> {
        super::checkout_identity(&mut Native, identity_wire_reader(), root, state)
    }

    impl Selection for Native {
        type Pairs = std::collections::btree_map::IntoIter<String, String>;
        // verus-boundary f0a98ded8e51100258bec92be67e2877a8f03730cfcd97d29e60b1ebcd9c89a5 Start consuming the supplied BTreeMap in original key order.
        fn take(m: Entries) -> Self::Pairs {
            m.into_iter()
        }
        // verus-boundary bc8c1ca8eaaee8f1acbfcf0ed8e0eca6b1a990841599b22c57643cf1b3328fb9 Obtain the next owned key and digest or iterator exhaustion.
        fn pop(it: &mut Self::Pairs) -> Option<(String, String)> {
            it.next()
        }
        // verus-boundary 98ec9a84542fc544d69d11d6557c0726d34fb3f9873204fb01c8b4ff42bfb6e3 Look up the supplied key in the native group map.
        fn group<'a>(m: &'a Fields<Group>, k: &str) -> Option<&'a Group> {
            m.get(k)
        }
        // verus-boundary 90e41035aa4cd66b4572f0d2091ff6263541ae7096e3b19d808e341e9618cdd8 Observe membership of the supplied module in the native set.
        fn has(s: &Scope, k: &str) -> bool {
            s.contains(k)
        }
        // verus-boundary 354b37071d54ee66cf32ace5403b0893fca652a651e6bf849165e5065141172e Observe native BTreeSet emptiness.
        fn empty_scope(s: &Scope) -> bool {
            s.is_empty()
        }
        // verus-boundary 3fa103ee6f35f03697713c4ed312bab0c8123279f9d3fb29be61585f8b94aaf3 Construct an empty native entries map.
        fn empty_entries() -> Entries {
            Entries::new()
        }
        // verus-boundary 6f6e0fbd6bf104de7c562f7946b2af83edfa373662e46dcde3fee7d41cb1d137 Insert one supplied key and digest in the native entries map.
        fn append(m: &mut Entries, k: String, v: String) {
            m.insert(k, v);
        }
    }
    #[cfg(test)]
    impl PlanInputs {
        fn select(self) -> Fields<String> {
            super::select::<Native>(self)
        }
    }

    // verus-boundary ba110c40c43badbe7647c146d0679acd4288f6a8459e7c2aaf3f1ae4c9376011 Bind the embedded plan input and convert the verified status to ExitCode.
    pub(crate) fn checkout_plan(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<std::process::ExitCode, Box<dyn Error>> {
        Ok(ExitCode::from(super::checkout_plan(
            &mut Native,
            plan_wire_reader(),
            root,
            state,
            args,
        )?))
    }

    impl Stage for Native {
        // verus-boundary a22d64da0a0c4ce2366ba3c395dfcbc63584c48742fa1622719371c619d884ce Borrow the verified optional string by key via the native map.
        fn actual<'a>(v: &'a Verified, k: &str) -> Option<&'a str> {
            v.get(k).and_then(Option::as_deref)
        }
        // verus-boundary 5c74939abd0909ce05464c47709a51a0a2990c607e017548599f9a16e6570e33 Read the native number of distinct digests.
        fn count(v: &Names) -> usize {
            v.len()
        }
        // verus-boundary 4e9994c1edf55939bb379e728b30875ae0c0b8754de5a5eea357c8a332c3a458 Read the native number of selected logical entries.
        fn requested(m: &Entries) -> usize {
            m.len()
        }
    }
    impl Protocol for Native {
        type Value = Value;
        // verus-boundary 8185ceaf67fdf5b0ea0ef78ce8a023cf830c75346539b787ef2feed519ef5ade Deserialize the plan property with the original serde_json conversion.
        fn parse(v: &Value) -> Result<PlanInputs, Box<dyn Error>> {
            Ok(serde_json::from_value(v["plan"].clone())?)
        }
        // verus-boundary bb07277ad77aded6338da9badaf783f1c0f48416b8ae43bd95dc959d071a7b79 Read the optional boolean installation mode from JSON.
        fn mode(v: &Value) -> Option<bool> {
            v["require_complete"].as_bool()
        }
        // verus-boundary 866c70fdd57ce92721a0aa9a61b755c02507412244ea1c6da971b258d28dc14d Serialize the selected map as the original entries object.
        fn encode(m: &Entries) -> Value {
            json!({"entries":m})
        }
        // verus-boundary ccc8bbe0ab44ecda434df4b109049d375f48ce66f4a7c82b5a7365cd0148a710 Deserialize the verified property as ordered optional digest strings.
        fn physical_entries(v: &Value) -> Result<Verified, Box<dyn Error>> {
            Ok(serde_json::from_value(v["verified"].clone())?)
        }
        // verus-boundary 0508ee9b3b2a89c15082db0ca9c89f75b5fc185fe233bd9c7e2b0044c4a01c33 Serialize the supplied counters and missing digests to the original summary object.
        fn result(d: &Decision) -> Value {
            json!({"available":d.count,"missing":d.missing,"requested":d.requested,"complete":d.complete})
        }
        // verus-boundary 0064432c17d98d13ac016d50b66cd00def1814514bec6d437a46e9feb12b8080 Serialize the supplied installation flag and summary to JSON.
        fn instruction(c: bool, v: &Value) -> Value {
            json!({"install":c,"result":v})
        }
        // verus-boundary f42398b16aff311a7d6c631cf8656393203facc92ab186fd9140328bc5f8ba55 Format the original receipt from the supplied counts and observed timing fields.
        fn timing(d: &Decision, t: &Value) -> Value {
            json!({"layer":"shards","status":"restore","complete":d.complete,"restored":d.count,
                "missing":d.missing.len(),"requested":d.requested,
                "extract_seconds":t["extract_seconds"],"install_seconds":t["install_seconds"]})
        }
    }
    struct Streams<R, W>(R, W);
    impl<R: BufRead, W: Write> Channel<Native> for Streams<R, W> {
        // verus-boundary 1958f614f857ac2ac40313691fd7da00d2a20ff15518bc457bc2f106f99eb2c7 Forward one observation read to observer_io, including its log handling and first error.
        fn receive(&mut self) -> Result<Value, Box<dyn Error>> {
            receive(&mut self.0)
        }
        // verus-boundary 09564818dbed05719cb0139c3a17b4dd23127f02abd9a2fe103e825a319a6308 Forward one observation write and flush to observer_io.
        fn send(&mut self, v: &Value) -> Result<(), Box<dyn Error>> {
            send(&mut self.1, v)
        }
    }
    #[cfg(test)]
    fn authorize_install(
        reader: &mut impl BufRead,
        writer: &mut impl Write,
        complete: bool,
    ) -> Result<(Value, Value), Box<dyn Error>> {
        super::authorize_install::<Native, _>(&mut Streams(reader, writer), complete)
    }

    impl<'a> Installer<&'a Path, Native> for Native {
        type Child = std::process::Child;
        type Reader = BufReader<std::process::ChildStdout>;
        type Writer = std::process::ChildStdin;
        type Pipe = Streams<Self::Reader, Self::Writer>;
        // verus-boundary f123139e57aa348745e19cf07d7537ad13dc46a4c4ba7f71f91de58da87dfbe3 Start the native command with the supplied argv and both original pipes.
        fn spawn(
            &mut self,
            program: &str,
            args: [&str; 4],
            exe: Self::File,
            root: &'a Path,
            state: &'a Path,
            tail: &[Self::File],
        ) -> Result<Self::Child, Box<dyn Error>> {
            Ok(Command::new(program)
                .args(args)
                .arg(exe)
                .arg(root)
                .arg(state)
                .args(tail)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?)
        }
        // verus-boundary d7c7769c8cfb6779088d945bbf7343a61f0c27e16720c615ffc32fbb702f2cc4 Take and buffer the child stdout stream.
        fn reader(&mut self, c: &mut Self::Child) -> Option<Self::Reader> {
            c.stdout.take().map(BufReader::new)
        }
        // verus-boundary b62d569f8614097a0a3d7808cdd9137e9edee61e42f48cae357b18dc748ea949 Take the child stdin stream.
        fn writer(&mut self, c: &mut Self::Child) -> Option<Self::Writer> {
            c.stdin.take()
        }
        // verus-boundary c9d09d499530c818fb4f79844e055629b491d294deb82f34e8a5b0e986b25b4b Pair the supplied native reader and writer for the verified protocol.
        fn connect(r: Self::Reader, w: Self::Writer) -> Self::Pipe {
            Streams(r, w)
        }
        // verus-boundary b6e1c0c52fb88fd9deadadf8a1bfe6f222de81b25d4e6320fb089fb77a2ef2e1 Drop the native command writer then the observation reader as in the original scope.
        fn close(&mut self, p: Self::Pipe) {
            drop(p.1);
            drop(p.0);
        }
        // verus-boundary 385a2e9fc32efafde2d98526f76903c549c23af1ee6bef98e64e68f1de3c90d8 Wait for the native child and expose its exit status or wait error.
        fn wait(&mut self, mut c: Self::Child) -> Result<Status, Box<dyn Error>> {
            let s = c.wait()?;
            Ok(Status {
                code: s.code(),
                success: s.success(),
            })
        }
        // verus-boundary 3cdbee1dc558be181341be2557e6322506c2ab6a9aae525ccf9b6196e5cdd1f0 Compare the supplied path to the native path spelling.
        fn at(state: &'a Path, label: &str) -> bool {
            state == Path::new(label)
        }
        // verus-boundary e81e57b2414e7ce71c08f88238b8d7ea7d1c7f9e1d4d2f707bd7241cffae150c Read the original unsigned JSON request count.
        fn requested(v: &Value) -> Option<u64> {
            v["requested"].as_u64()
        }
        // verus-boundary dcae80f85bf68f131a78d27bf2ec587a45c02988bdc806caf0b43d7997f90bbc Write the supplied prefix, JSON value and trailing newline.
        fn print(&mut self, prefix: &str, v: &Value) {
            println!("{prefix}{v}")
        }
    }
    // verus-boundary 439cb1844bdda4905cde69dde96c8ff17b361c1ce6e285326c49e419422cf09d Bind the original embedded installer and convert the verified byte to ExitCode.
    pub(crate) fn checkout_install(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<ExitCode, Box<dyn Error>> {
        Ok(ExitCode::from(super::checkout_install::<_, Native, _>(
            &mut Native,
            super::install_reader(),
            root,
            state,
            args,
        )?))
    }

    impl Seed for Native {
        // verus-boundary 854452c15cbf7189e43a0e330e54aa1d63bfe12bfb9dd2aada04184310954a40 Construct the native empty set of borrowed names.
        fn empty_names<'a>() -> Names<'a> {
            Names::new()
        }
        // verus-boundary 279497693da7af4be58a994702cc5bede3c4a4b1b1b4aca2186a0ff01ccfbdd7 Observe whether native BTreeSet insertion allocated a new entry.
        fn add<'a>(m: &mut Names<'a>, s: &'a str) -> bool {
            m.insert(s)
        }
    }
    impl Snapshot for Native {
        // verus-boundary 5509451379e8ba3d7c8d13228bdfad3a728efbb4de25d72b62449ebdc843820c Observe the native BTreeMap key membership.
        fn contains<T>(m: &Fields<T>, k: &str) -> bool {
            m.contains_key(k)
        }
        // verus-boundary 1fc49eb7b61a87750e2a0b2f83649dd3c6279bcab8cdb777b90901ee8e757d71 Compare the two native BTreeMap key iterators in their shared ascending order.
        fn equal_keys<T>(m: &Fields<T>, e: &Entries) -> bool {
            m.keys().eq(e.keys())
        }
        // verus-boundary 7be64040abab4f629603a8f9ae465e0b659edad48c339ad6978016e245bdb556 Compare borrowed module names with native source keys in ascending string order.
        fn source_keys(n: Names, s: &Entries) -> bool {
            n.into_iter().eq(s.keys().map(String::as_str))
        }
        // verus-boundary 18fbae7bc472daabad3727a62449836dd4ab4b765ed59fae334964bfc7c2d0b8 Format the given prefix, run and attempt with the original dash.
        fn key(p: &str, run: &str, a: &str) -> String {
            format!("{p}{run}-{a}")
        }
    }
    #[cfg(test)]
    impl Index {
        fn snapshot_key(&self) -> Result<String, Box<dyn Error>> {
            Ok(super::snapshot_key::<Native>(self)?)
        }
    }
    // verus-boundary 966f75153978f0d4df6070a3ee8fcb5a6ae57d1991a0828590e315cc0f8bce35 Bind the embedded index reader and native path to the verified validator.
    pub(crate) fn validate(path: &Path) -> Result<String, Box<dyn Error>> {
        // Python JSON encoding (including Unicode and numeric values) is part of the wire format.
        super::validate(&mut Native, wire_reader(), path)
    }
    #[cfg(test)]
    mod tests {
        use super::super::{valid_owner, valid_path};
        use super::*;
        fn owner() -> Owner {
            Owner {
                commit: "a".repeat(40),
                reference: "refs/heads/dev".to_string(),
                run: "23".into(),
                attempt: "4".into(),
            }
        }
        fn runtime_binding() -> Binding {
            let fields = [
                ("runtime", r#""runtime":"r""#),
                ("arch", r#""arch":"arm64""#),
                ("os", r#""os":"linux""#),
                ("schema", r#""schema":"v1""#),
                ("config", r#""config":"\u03a9""#),
                ("mathlib", r#""mathlib":"m""#),
                ("execution", r#""execution":1.0"#),
            ];
            Binding {
                has_runtime: true,
                canonical: "unused".into(),
                fields: Some(
                    fields
                        .into_iter()
                        .map(|(k, w)| (k.into(), w.into()))
                        .collect(),
                ),
            }
        }
        #[test]
        fn historical_address_hashes_the_supplied_wire_without_reencoding() {
            let canonical = r#"{"k":"\u03a9","n":1.0}"#;
            let observed = Binding {
                has_runtime: false,
                canonical: canonical.into(),
                fields: None,
            }
            .addresses()
            .unwrap();
            let prefix = format!(
                "lean-shard-index-v1-{:x}-",
                Sha256::digest(canonical.as_bytes())
            );
            assert_eq!(observed.snapshot_prefix, format!("{prefix}snapshot-"));
            assert_eq!(observed.prefix, prefix);
            assert_eq!(observed.legacy_prefix, None);
        }
        #[test]
        fn runtime_domain_includes_five_ordered_fields_while_snapshot_excludes_only_runtime() {
            let addresses = runtime_binding().addresses().unwrap();
            let domain =
                br#"{"arch":"arm64","mathlib":"m","os":"linux","runtime":"r","schema":"v1"}"#;
            let old=br#"{"arch":"arm64","config":"\u03a9","execution":1.0,"mathlib":"m","os":"linux","schema":"v1"}"#;
            let prefix = format!("lean-shard-index-v2-{:x}-", Sha256::digest(domain));
            let historical = format!("{:x}", Sha256::digest(old));
            assert_eq!(
                addresses.snapshot_prefix,
                format!("{prefix}snapshot-{historical}-")
            );
            assert_eq!(
                addresses.legacy_prefix,
                Some(format!("lean-shard-index-v1-{historical}-"))
            );
            assert_eq!(addresses.prefix, prefix);
        }
        #[test]
        fn missing_runtime_object_and_missing_fields_retain_distinct_errors() {
            let mut b = runtime_binding();
            b.fields = None;
            assert_eq!(
                b.addresses().err().unwrap().to_string(),
                "runtime binding must be an object"
            );
            for name in ["runtime", "mathlib", "os", "arch", "schema"] {
                let mut b = runtime_binding();
                b.fields.as_mut().unwrap().remove(name);
                assert_eq!(
                    b.addresses().err().unwrap().to_string(),
                    "missing runtime binding field"
                );
            }
        }
        fn plan(scope: Value) -> Value {
            json!({"entries":{"a":"1","b":"2","extras":"3","report":"4","unlisted":"5"},
                "layout":{"a":[["X"],["Y","A"]],"b":[["B"]]},"scope":scope})
        }
        #[test]
        fn select_preserves_original_keys_and_distinguishes_absent_and_empty_scope() {
            let choices = [
                (
                    Value::Null,
                    json!({"a":"1","b":"2","extras":"3","unlisted":"5"}),
                ),
                (json!([]), json!({})),
                (json!(["A"]), json!({"a":"1","extras":"3"})),
                (
                    json!(["B", "X", "A"]),
                    json!({"a":"1","b":"2","extras":"3"}),
                ),
                (json!(["unknown"]), json!({"extras":"3"})),
            ];
            for (scope, expected) in choices {
                let input: PlanInputs = serde_json::from_value(plan(scope)).unwrap();
                assert_eq!(json!(input.select()), expected);
            }
        }
        #[test]
        fn scoped_report_depends_on_layout_intersection_just_like_other_groups() {
            let mut v = plan(json!(["Z"]));
            v["layout"]["report"] = json!([[], ["Z"]]);
            let input: PlanInputs = serde_json::from_value(v).unwrap();
            assert_eq!(json!(input.select()), json!({"extras":"3","report":"4"}));
        }
        fn seed_value() -> Value {
            let groups: Vec<(Vec<Vec<String>>, bool)> =
                crate::fixture_json(super::super::seed_fixtures(), "SEED_LAYOUT_CASES = ");
            let canonical = r#"[["D5.A","Reg.\u03a9"]]"#;
            let group = sha(canonical);
            json!({"state":"complete","owner":owner(),"binding":{"canonical":"{}","fields":{},"has_runtime":false},
                "layout":{(group.clone()):[canonical,groups[0].0]},"entries":{(group.clone()):"b".repeat(64)},
                "required":{(group.clone()):["lib/lean/A.olean"]},"sources":{"D5.A":"c".repeat(64),"Reg.Ω":"c".repeat(64)},
                "fingerprints":{(group):"d".repeat(64)}})
        }
        fn seed(v: Value) -> Index {
            serde_json::from_value(v).unwrap()
        }
        fn layout(groups: Value) -> Value {
            let canonical = groups.to_string();
            json!({(sha(&canonical)):[canonical,groups]})
        }
        #[test]
        fn seed_inventory_checks_group_and_shard_limits_and_ordered_members() {
            let index = seed(seed_value());
            assert_eq!(
                super::super::module_inventory::<Native>(&index.layout)
                    .unwrap()
                    .into_iter()
                    .collect::<Vec<_>>(),
                ["D5.A", "Reg.Ω"]
            );
            let mut input = seed_value();
            let groups: Vec<Vec<String>> = (0..8)
                .map(|i| (0..4).map(|j| format!("M{i}_{j}")).collect())
                .collect();
            input["layout"] = layout(json!(groups));
            assert_eq!(
                super::super::module_inventory::<Native>(&seed(input.clone()).layout)
                    .unwrap()
                    .len(),
                32
            );
            for invalid in [
                json!([]),
                json!([[]]),
                json!([[""]]),
                json!([["1", "2", "3", "4", "5"]]),
                json!([
                    ["1"],
                    ["2"],
                    ["3"],
                    ["4"],
                    ["5"],
                    ["6"],
                    ["7"],
                    ["8"],
                    ["9"]
                ]),
                json!([["A"], ["A"]]),
            ] {
                input["layout"] = layout(invalid);
                assert!(
                    super::super::module_inventory::<Native>(&seed(input.clone()).layout).is_none()
                );
            }
        }
        #[test]
        fn seed_layout_conflicts_precede_owner_and_binding_errors() {
            let mut input = seed_value();
            input["owner"]["attempt"] = json!("0");
            input["binding"]["has_runtime"] = json!(true);
            let mut duplicate = layout(json!([["A"]]));
            duplicate
                .as_object_mut()
                .unwrap()
                .extend(layout(json!([["B", "A"]])).as_object().unwrap().clone());
            for invalid in [duplicate, json!({"wrong":["[]",[["A"]]]})] {
                input["layout"] = invalid;
                assert_eq!(
                    seed(input.clone()).snapshot_key().unwrap_err().to_string(),
                    "invalid Actions shard layout or module"
                );
            }
        }
        #[test]
        fn snapshot_hash_syntax_matches_the_existing_reader() {
            for n in [0, 39, 40, 63, 64, 65] {
                let s = "a".repeat(n);
                assert_eq!(
                    super::super::hexadecimal(s.as_bytes(), 64),
                    crate::digest(&s)
                );
            }
            let mut bytes = [b'0'; 64];
            for byte in 0..=127 {
                bytes[31] = byte;
                let s = std::str::from_utf8(&bytes).unwrap();
                assert_eq!(
                    super::super::hexadecimal(&bytes, 64),
                    crate::digest(s),
                    "{byte}"
                );
            }
        }
        #[test]
        fn snapshot_requires_exact_source_and_fingerprint_members_before_binding() {
            let base = seed_value();
            let group = base["layout"]
                .as_object()
                .unwrap()
                .keys()
                .next()
                .unwrap()
                .clone();
            let want = format!("lean-shard-index-v1-{}-snapshot-23-4", sha("{}"));
            assert_eq!(seed(base.clone()).snapshot_key().unwrap(), want);
            let mut extended = base.clone();
            for k in ["extras", "report"] {
                extended["entries"][k] = json!("e".repeat(64));
                extended["fingerprints"][k] = json!("f".repeat(64));
            }
            assert_eq!(seed(extended.clone()).snapshot_key().unwrap(), want);
            for (field, value) in [
                ("state", json!("resume")),
                ("entries", json!({(group.clone()):"B".repeat(64)})),
                (
                    "sources",
                    json!({"D5.A":"c".repeat(64),"Wrong":"d".repeat(64)}),
                ),
                (
                    "sources",
                    json!({"D5.A":"c".repeat(64),"Reg.Ω":"A".repeat(64)}),
                ),
                ("fingerprints", json!({"wrong":"d".repeat(64)})),
                ("fingerprints", json!({(group.clone()):"D".repeat(64)})),
                ("required", json!({})),
                ("required", json!({(group.clone()):[]})),
                ("required", json!({(group.clone()):["a","a"]})),
                ("required", json!({(group.clone()):["../a"]})),
                ("required", json!({(group.clone()):["x"],"missing":["y"]})),
                (
                    "owner",
                    json!({"commit":"a".repeat(40),"ref":"refs/heads/dev","run":"01","attempt":"4"}),
                ),
            ] {
                let mut bad = base.clone();
                bad[field] = value;
                bad["binding"]["has_runtime"] = json!(true);
                assert_eq!(
                    seed(bad).snapshot_key().unwrap_err().to_string(),
                    "invalid complete Actions shard index",
                    "{field}"
                );
            }
            extended["required"] = json!({"extras":["a"]});
            assert!(seed(extended.clone()).snapshot_key().is_err());
            extended["required"][&group] = json!(["a"]);
            assert_eq!(seed(extended.clone()).snapshot_key().unwrap(), want);
            extended["binding"]["has_runtime"] = json!(true);
            assert_eq!(
                seed(extended).snapshot_key().unwrap_err().to_string(),
                "missing runtime binding field"
            );
        }
        #[test]
        fn snapshot_preserves_runtime_and_owner_text_and_rejects_unmapped_entries() {
            let mut index = seed(seed_value());
            index.binding = runtime_binding();
            index.owner.run = "7".repeat(60);
            let want = format!(
                "{}{}-4",
                index.binding.addresses().unwrap().snapshot_prefix,
                "7".repeat(60)
            );
            assert_eq!(index.snapshot_key().unwrap(), want);
            index.entries.insert("extra".into(), "c".repeat(64));
            index.fingerprints.insert("extra".into(), "c".repeat(64));
            assert_eq!(
                index.snapshot_key().unwrap_err().to_string(),
                "invalid complete Actions shard index"
            );
        }
        struct Mock {
            code: Option<i32>,
            stdout: Vec<u8>,
            events: Vec<String>,
            broken: Option<&'static str>,
        }
        impl Mock {
            fn reply(v: Value) -> Self {
                Self {
                    code: Some(0),
                    stdout: v.to_string().into_bytes(),
                    events: vec![],
                    broken: None,
                }
            }
            fn respond(&mut self) -> Result<Reply, Box<dyn Error>> {
                if self.broken == Some("output") {
                    return Err("output".into());
                }
                Ok(Reply {
                    code: self.code,
                    success: self.code == Some(0),
                    out: self.stdout.clone(),
                    err: b"first\xff\n".to_vec(),
                })
            }
        }
        impl<'a> Driver<&'a Path> for Mock {
            type File = std::path::PathBuf;
            type Data = Native;
            fn exe(&mut self) -> Result<Self::File, Box<dyn Error>> {
                self.events.push("exe".into());
                if self.broken == Some("exe") {
                    return Err("exe".into());
                }
                Ok("program path".into())
            }
            fn read(
                &mut self,
                program: &str,
                argv: [&str; 4],
                file: &'a Path,
            ) -> Result<Reply, Box<dyn Error>> {
                assert_eq!(program, "python3");
                assert_eq!(argv, ["-I", "-B", "-c", wire_reader()]);
                assert_eq!(file, Path::new("seed file"));
                self.events.push("seed".into());
                self.respond()
            }
            fn observe(
                &mut self,
                program: &str,
                argv: [&str; 4],
                exe: Self::File,
                root: &'a Path,
                state: &'a Path,
                args: &[Self::File],
            ) -> Result<Reply, Box<dyn Error>> {
                assert_eq!(program, "python3");
                assert_eq!(&argv[..3], ["-I", "-B", "-c"]);
                assert_eq!(exe, Path::new("program path"));
                assert_eq!(root, Path::new("checkout root"));
                assert_eq!(state, Path::new("resume"));
                if argv[3] == identity_wire_reader() {
                    assert!(args.is_empty());
                    self.events.push("identity".into());
                } else {
                    assert_eq!(argv[3], plan_wire_reader());
                    assert_eq!(args, [std::path::PathBuf::from("--target"), "M.A".into()]);
                    self.events.push("plan".into());
                }
                self.respond()
            }
            fn diagnostic(&mut self, b: &[u8]) {
                self.events
                    .push(format!("stderr {}", String::from_utf8_lossy(b)))
            }
            fn line(&mut self, s: &str) {
                self.events.push(format!("stdout {s}\n"))
            }
        }
        fn observed(d: &mut Mock) -> Result<String, Box<dyn Error>> {
            super::super::checkout_identity(
                d,
                identity_wire_reader(),
                Path::new("checkout root"),
                Path::new("resume"),
            )
        }
        fn planned(d: &mut Mock) -> Result<u8, Box<dyn Error>> {
            super::super::checkout_plan(
                d,
                plan_wire_reader(),
                Path::new("checkout root"),
                Path::new("resume"),
                &["--target".into(), "M.A".into()],
            )
        }
        fn validated(d: &mut Mock) -> Result<String, Box<dyn Error>> {
            super::super::validate(d, wire_reader(), Path::new("seed file"))
        }
        #[test]
        fn identity_and_seed_validate_keep_their_distinct_paths_and_payloads() {
            let mut wire = seed_value();
            wire["owner"]["run"] = json!("0");
            let mut d = Mock::reply(wire.clone());
            let p = format!("lean-shard-index-v1-{}-", sha("{}"));
            let identity = observed(&mut d).unwrap();
            let expected = format!(
                r#"{{"prefix":"{p}","snapshot_prefix":"{p}snapshot-","legacy_prefix":null,"owner":{}}}"#,
                serde_json::to_string(&seed(wire).owner).unwrap()
            );
            assert_eq!(identity, expected);
            assert_eq!(
                validated(&mut d).unwrap_err().to_string(),
                "invalid complete Actions shard index"
            );
            assert_eq!(d.events, ["exe", "identity", "seed"]);
            let mut d = Mock::reply(seed_value());
            assert_eq!(validated(&mut d).unwrap(), format!("{p}snapshot-23-4"));
            assert_eq!(d.events, ["seed"]);
        }
        #[test]
        fn plan_command_preserves_arguments_lossy_diagnostics_and_exit_two() {
            let mut d = Mock::reply(plan(json!(["A"])));
            assert_eq!(planned(&mut d).unwrap(), 0);
            assert_eq!(
                d.events,
                ["exe", "plan", "stdout {\"a\":\"1\",\"extras\":\"3\"}\n"]
            );
            for status in [None, Some(1), Some(2), Some(9)] {
                let mut d = Mock::reply(Value::Null);
                d.code = status;
                assert_eq!(
                    planned(&mut d).unwrap(),
                    if status == Some(2) { 2 } else { 1 }
                );
                assert_eq!(d.events, ["exe", "plan", "stderr first�\n"]);
                assert_eq!(observed(&mut d).unwrap_err().to_string(), "first�\n");
                assert_eq!(validated(&mut d).unwrap_err().to_string(), "first�\n");
                assert_eq!(d.events.len(), 6);
            }
        }
        #[test]
        fn commands_stop_at_executable_output_deserialization_or_binding_failure() {
            let mut d = Mock::reply(Value::Null);
            d.broken = Some("exe");
            assert_eq!(observed(&mut d).unwrap_err().to_string(), "exe");
            assert_eq!(planned(&mut d).unwrap_err().to_string(), "exe");
            assert_eq!(d.events, ["exe", "exe"]);
            d.broken = Some("output");
            assert_eq!(planned(&mut d).unwrap_err().to_string(), "output");
            assert_eq!(validated(&mut d).unwrap_err().to_string(), "output");
            d.broken = None;
            d.stdout = b"{".to_vec();
            assert!(planned(&mut d).unwrap_err().to_string().contains("EOF"));
            assert!(validated(&mut d).unwrap_err().to_string().contains("EOF"));
            assert!(observed(&mut d).unwrap_err().to_string().contains("EOF"));
            assert!(
                !d.events
                    .iter()
                    .any(|x| x.starts_with("stdout") || x.starts_with("stderr"))
            );
            let mut bad = seed_value();
            bad["binding"]["has_runtime"] = json!(true);
            let mut d = Mock::reply(bad);
            assert_eq!(
                observed(&mut d).unwrap_err().to_string(),
                "missing runtime binding field"
            );
        }
        fn authorize(
            lines: &[Value],
            complete: bool,
        ) -> (Result<(Value, Value), String>, Vec<Value>) {
            let mut buf = vec![];
            for v in lines {
                buf.extend_from_slice(format!("{v}\n").as_bytes())
            }
            let mut out = vec![];
            let result = authorize_install(&mut buf.as_slice(), &mut out, complete)
                .map_err(|e| e.to_string());
            let sent = serde_json::Deserializer::from_slice(&out)
                .into_iter::<Value>()
                .map(Result::unwrap)
                .collect();
            (result, sent)
        }
        fn message(scope: Value, required: bool) -> Value {
            json!({"plan":{"entries":{"a":"A","b":"B","c":"A","d":"B","report":"R"},
                "layout":{"a":[["X"]],"b":[["X"]],"c":[["X"]],"d":[["X"]]},"scope":scope},"require_complete":required})
        }
        #[test]
        fn authorization_checks_the_plan_before_mode_and_stops_at_first_failed_exchange() {
            let (r, sent) = authorize(&[], true);
            assert_eq!(r.unwrap_err(), "cache observation stream closed");
            assert!(sent.is_empty());
            let (r, sent) = authorize(&[json!({})], false);
            assert!(r.unwrap_err().contains("PlanInputs"));
            assert!(sent.is_empty());
            let (r, sent) = authorize(&[json!({"plan":plan(Value::Null)})], true);
            assert_eq!(r.unwrap_err(), "missing installation mode");
            assert!(sent.is_empty());
            let (r, sent) = authorize(&[message(Value::Null, true)], true);
            assert_eq!(r.unwrap_err(), "cache observation stream closed");
            assert_eq!(sent, [json!({"entries":{"a":"A","b":"B","c":"A","d":"B"}})]);
            for v in [
                json!({}),
                json!({"a":"A","b":"B","c":"A","z":"B"}),
                json!({"a":"A","b":"B","c":"A","d":"B","z":null}),
            ] {
                let (r, sent) =
                    authorize(&[message(Value::Null, true), json!({"verified":v})], true);
                assert_eq!(
                    r.unwrap_err(),
                    "physical shard observations differ from the restore plan"
                );
                assert_eq!(sent.len(), 1);
            }
            let (r, sent) = authorize(&[message(json!([]), true), json!({"verified":{}})], true);
            assert_eq!(r.unwrap_err(), "cache observation stream closed");
            assert_eq!(
                sent,
                [
                    json!({"entries":{}}),
                    json!({"install":false,"result":{"available":0,"complete":false,"missing":[],"requested":0}})
                ]
            );
        }
        #[test]
        fn authorization_distinguishes_logical_requests_from_unique_and_missing_digests() {
            for required in [true, false] {
                let (r, sent) = authorize(
                    &[
                        message(Value::Null, required),
                        json!({"verified":{"a":"A","c":"A","b":null,"d":"bad"}}),
                        json!({"extract_seconds":1.25,"install_seconds":2}),
                    ],
                    true,
                );
                let (summary, receipt) = r.unwrap();
                let count = if required { 0 } else { 1 };
                assert_eq!(
                    summary,
                    json!({"available":count,"missing":["B"],"complete":false,"requested":4})
                );
                assert_eq!(
                    sent,
                    [
                        json!({"entries":{"a":"A","b":"B","c":"A","d":"B"}}),
                        json!({"install":!required,"result":summary})
                    ]
                );
                assert_eq!(
                    receipt,
                    json!({"layer":"shards","status":"restore","complete":false,
                    "restored":count,"missing":1,"requested":4,"extract_seconds":1.25,"install_seconds":2})
                );
            }
        }
        #[test]
        fn authorization_only_marks_a_full_nonempty_unscoped_restore_complete() {
            for (scope, complete, expected) in [
                (Value::Null, true, true),
                (json!(["X"]), true, false),
                (Value::Null, false, false),
            ] {
                let (r, sent) = authorize(
                    &[
                        message(scope, true),
                        json!({"verified":{"a":"A","b":"B","c":"A","d":"B"}}),
                        json!({}),
                    ],
                    complete,
                );
                let (summary, receipt) = r.unwrap();
                assert_eq!(
                    summary,
                    json!({"available":2,"missing":[],"complete":expected,"requested":4})
                );
                assert_eq!(sent[1], json!({"install":true,"result":summary}));
                assert_eq!(receipt["complete"], expected);
                assert_eq!(receipt["extract_seconds"], Value::Null);
            }
        }
        #[test]
        fn authorization_propagates_writer_failure_before_reading_the_next_response() {
            struct Broken {
                limit: usize,
                written: Vec<u8>,
            }
            impl Write for Broken {
                fn write(&mut self, p: &[u8]) -> std::io::Result<usize> {
                    if self.limit == 0 {
                        return Err(std::io::Error::other("write refused"));
                    }
                    self.written.extend_from_slice(p);
                    Ok(p.len())
                }
                fn flush(&mut self) -> std::io::Result<()> {
                    self.limit -= 1;
                    Ok(())
                }
            }
            for limit in [0, 1] {
                let request = message(json!([]), false);
                let line = format!("{request}\n{{\"verified\":{{}}}}\nignore\n");
                let mut input = line.as_bytes();
                let mut writer = Broken {
                    limit,
                    written: vec![],
                };
                let result = authorize_install(&mut input, &mut writer, true);
                assert_eq!(result.unwrap_err().to_string(), "write refused");
                if limit == 0 {
                    assert!(writer.written.is_empty());
                    assert_eq!(input, b"{\"verified\":{}}\nignore\n");
                } else {
                    assert_eq!(writer.written, b"{\"entries\":{}}\n");
                    assert_eq!(input, b"ignore\n");
                }
            }
        }
        impl<'a> Installer<&'a Path, Native> for Mock {
            type Child = ();
            type Reader = std::io::Cursor<Vec<u8>>;
            type Writer = Vec<u8>;
            type Pipe = Streams<Self::Reader, Self::Writer>;
            fn spawn(
                &mut self,
                program: &str,
                args: [&str; 4],
                exe: Self::File,
                root: &'a Path,
                state: &'a Path,
                tail: &[Self::File],
            ) -> Result<(), Box<dyn Error>> {
                assert_eq!(program, "python3");
                assert_eq!(args, ["-I", "-B", "-c", super::super::install_reader()]);
                assert_eq!(exe, Path::new("program path"));
                assert_eq!(root, Path::new("work"));
                assert_eq!(
                    tail,
                    [
                        std::path::PathBuf::from("--index"),
                        "path with space".into()
                    ]
                );
                self.events.push(format!("spawn {}", state.display()));
                if self.broken == Some("spawn") {
                    return Err("spawn".into());
                }
                Ok(())
            }
            fn reader(&mut self, _: &mut ()) -> Option<Self::Reader> {
                self.events.push("reader".into());
                (self.broken != Some("reader")).then(|| std::io::Cursor::new(self.stdout.clone()))
            }
            fn writer(&mut self, _: &mut ()) -> Option<Self::Writer> {
                self.events.push("writer".into());
                (self.broken != Some("writer")).then(Vec::new)
            }
            fn connect(r: Self::Reader, w: Self::Writer) -> Self::Pipe {
                Streams(r, w)
            }
            fn close(&mut self, pipe: Self::Pipe) {
                self.events.push(format!(
                    "close {}",
                    String::from_utf8(pipe.1).unwrap().lines().count()
                ));
            }
            fn wait(&mut self, _: ()) -> Result<Status, Box<dyn Error>> {
                self.events.push("wait".into());
                if self.broken == Some("wait") {
                    return Err("wait".into());
                }
                Ok(Status {
                    success: self.code == Some(0),
                    code: self.code,
                })
            }
            fn at(state: &'a Path, label: &str) -> bool {
                state == Path::new(label)
            }
            fn requested(v: &Value) -> Option<u64> {
                v["requested"].as_u64()
            }
            fn print(&mut self, prefix: &str, v: &Value) {
                self.events.push(format!("{prefix}{v}\n"))
            }
        }
        fn install_mock(d: &mut Mock, state: &str) -> Result<u8, String> {
            super::super::checkout_install::<_, Native, _>(
                d,
                super::super::install_reader(),
                Path::new("work"),
                Path::new(state),
                &["--index".into(), "path with space".into()],
            )
            .map_err(|e| e.to_string())
        }
        fn install_reply(empty: bool) -> Mock {
            let scope = if empty { json!([]) } else { Value::Null };
            let verified = if empty {
                json!({})
            } else {
                json!({"a":"A","b":"B","c":"A","d":"B"})
            };
            let mut d = Mock::reply(Value::Null);
            d.stdout = format!(
                "{}\n{}\n{{}}\n",
                message(scope, true),
                json!({"verified":verified})
            )
            .into_bytes();
            d
        }
        #[test]
        fn install_stops_at_the_first_missing_stream_before_authorization() {
            for (broken, err, n) in [
                ("exe", "exe", 1),
                ("spawn", "spawn", 2),
                ("reader", "missing shard observation stream", 3),
                ("writer", "missing shard command stream", 4),
            ] {
                let mut d = install_reply(false);
                d.broken = Some(broken);
                assert_eq!(install_mock(&mut d, "complete").unwrap_err(), err);
                assert_eq!(d.events, ["exe", "spawn complete", "reader", "writer"][..n]);
            }
        }
        #[test]
        fn install_wait_and_exit_two_precede_the_protocol_error() {
            for (code, broken, want) in [
                (Some(2), Some("wait"), Err("wait".to_owned())),
                (Some(2), None, Ok(2)),
                (
                    Some(0),
                    None,
                    Err("cache observation stream closed".to_owned()),
                ),
                (
                    None,
                    None,
                    Err("cache observation stream closed".to_owned()),
                ),
            ] {
                let mut d = install_reply(false);
                d.stdout.clear();
                d.code = code;
                d.broken = broken;
                assert_eq!(install_mock(&mut d, "resume"), want);
                assert_eq!(
                    d.events,
                    ["exe", "spawn resume", "reader", "writer", "close 0", "wait"]
                );
            }
            for code in [Some(1), None] {
                let mut d = install_reply(false);
                d.code = code;
                assert_eq!(
                    install_mock(&mut d, "complete").unwrap_err(),
                    "Actions shard installation did not finish"
                );
                assert_eq!(d.events.last().unwrap(), "wait");
            }
        }
        #[test]
        fn install_emits_a_receipt_only_for_nonempty_success_then_prints_the_result() {
            for state in ["complete", "resume"] {
                let mut d = install_reply(false);
                assert_eq!(install_mock(&mut d, state), Ok(0));
                assert_eq!(d.events[4..6], ["close 2", "wait"]);
                let complete = state == "complete";
                let receipt = json!({"layer":"shards","status":"restore","complete":complete,"requested":4,"restored":2,"missing":0,"extract_seconds":null,"install_seconds":null});
                let summary = json!({"complete":complete,"requested":4,"available":2,"missing":[]});
                assert_eq!(
                    d.events[6..],
                    [
                        format!("LEAN_ACTIONS_CACHE {receipt}\n"),
                        format!("{summary}\n")
                    ]
                );
            }
            let mut d = install_reply(true);
            assert_eq!(install_mock(&mut d, "complete"), Ok(0));
            let summary = json!({"complete":false,"requested":0,"available":0,"missing":[]});
            assert_eq!(d.events[6..], [format!("{summary}\n")]);
        }
        #[test]
        fn owner_uses_the_original_dev_or_nonempty_integration_reference_and_exact_commit() {
            let mut o = owner();
            assert!(valid_owner(&o));
            for suffix in ["x", "a/B_9-1.0", "/", ".."] {
                o.reference = format!("refs/heads/integration-{suffix}");
                assert!(valid_owner(&o), "{suffix}");
            }
            for bad in [
                "refs/heads/main",
                "refs/pull/2/merge",
                "refs/heads/integration-",
                "refs/heads/integration-a b",
                "refs/heads/integration-Ω",
                "refs/heads/developer",
            ] {
                o.reference = bad.into();
                assert!(!valid_owner(&o), "{bad}");
            }
            o.reference = "refs/heads/dev".into();
            for bad in [
                "0".repeat(39),
                "a".repeat(41),
                "A".repeat(40),
                "g".repeat(40),
            ] {
                o.commit = bad;
                assert!(!valid_owner(&o));
            }
        }
        #[test]
        fn owner_rejects_non_decimal_and_leading_zero_attempts_without_integer_conversion() {
            for bad in ["", "0", "01", " 2", "1x", "２", "3\n"] {
                let mut o = owner();
                o.run = bad.into();
                assert!(!valid_owner(&o));
                let mut o = owner();
                o.attempt = bad.into();
                assert!(!valid_owner(&o));
            }
            let mut o = owner();
            o.attempt = "9".repeat(100);
            assert!(valid_owner(&o));
        }
        #[test]
        fn required_paths_reject_empty_and_dot_segments_only() {
            for path in [
                "", "/", "./A", "A//B", "B/.", "A/..", "../lib", "x/", "x/../y",
            ] {
                assert!(!valid_path(path), "{path}");
            }
            for path in ["lib/lean/A.olean", "α/..b", ".cache/Ω", "...", "a\\b"] {
                assert!(valid_path(path), "{path}");
            }
        }
    }
}
