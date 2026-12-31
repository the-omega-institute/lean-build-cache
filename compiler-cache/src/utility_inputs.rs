//! Report utility references and refutation inputs over managed snapshot text.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (previous < next && next <= 4)
))]
fn ordered(previous: u8, next: u8) -> bool {
    previous < next && next <= 4
}

#[cfg_attr(verus_keep_ghost, verus_spec(emit => ensures
    emit == (refutes && claim && result)
))]
fn obligation(refutes: bool, claim: bool, result: bool) -> bool {
    refutes && claim && result
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|j:int| 0 <= j < digits@.len() ==>
        ('0' as u8) <= (#[trigger] digits@[j]) <= ('9' as u8))
))]
pub(crate) fn digits_only(digits: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=digits.len(),forall|j:int|0<=j<i==>('0' as u8)<=(#[trigger] digits@[j])<=('9' as u8),
        decreases digits.len()-i
    ))]
    while i < digits.len() {
        if digits[i] < ('0' as u8) || digits[i] > ('9' as u8) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
type Chunks<'a> = std::str::Split<'a, &'static str>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
struct Chunks<'a>{parts:Ghost<Seq<&'a str>>}
spec fn view(r:Option<&str>)->Option<Text>{match r{None=>None,Some(t)=>Some(t@)}}
spec fn after(s:Text,p:Text)->Option<Text>{
    if p.len()<=s.len() && s.take(p.len() as int)==p{Some(s.skip(p.len() as int))}else{None}
}
trait Syntax:Sized{
    spec fn pieces<'a>(text:Text,sep:Text)->Seq<&'a str>;
    spec fn rest<'a>(it:&Chunks<'a>)->Seq<&'a str>;
    fn split<'a>(text:&'a str,sep:&'static str)->(it:Chunks<'a>) ensures Self::rest(&it)==Self::pieces(text@,sep@);
    fn next<'a>(it:&mut Chunks<'a>)->(r:Option<&'a str>) ensures match r{
        None=>Self::rest(old(it)).len()==0,
        Some(t)=>Self::rest(old(it)).len()>0 && t==Self::rest(old(it))[0] && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
    };
    spec fn stripped<'a>(text:&'a str,p:Text)->Option<&'a str>;
    fn strip<'a>(text:&'a str,p:&str)->(r:Option<&'a str>) ensures view(r)==after(text@,p@),r==Self::stripped(text,p@);
    fn ends(s:&str,c:char)->(b:bool) ensures b==(s@.len()>0 && s@.last()==c);
    spec fn last_split(s:Text,sep:Text)->Option<Text>;
    fn before_last<'a>(s:&'a str,sep:&str)->(r:Option<&'a str>) ensures view(r)==Self::last_split(s@,sep@);
    spec fn trimmed(t:Text)->Text;
    fn trim(s:&str)->(r:&str) ensures r@==Self::trimmed(s@);
}
spec fn field(lines:Seq<&str>,p:Text)->Option<Text>{
    if lines.len()==0{None}else{after(lines[0]@,p)}
}
spec fn declaration<S:Syntax>(lines:Seq<&str>)->Option<Text>{
    let gid=field(lines,"/- GID: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let g=field(lines,"   generality: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let b=field(lines,"   mirror-B: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let e=field(lines,"   mirror-E: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let anchors=field(lines,"   anchors: ["@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let utility=field(lines,"   utility: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let tail=field(lines,"   digest: "@);
    match (gid,g,b,e,anchors,tail){
        (Some(id),Some(kind),Some(mb),Some(me),Some(a),Some(t))=>
            if id.len()>0 && (kind=="G"@ || kind=="I"@ || kind=="E"@) && mb.len()>0 && me.len()>0 &&
                a.len()>0 && a.last()==']' && (S::last_split(t," -/"@) matches Some(d) && S::trimmed(d).len()>0)
            {utility}else{None},
        _=>None,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Syntax: Sized {
    fn split<'a>(text: &'a str, sep: &'static str) -> Chunks<'a>;
    fn next<'a>(it: &mut Chunks<'a>) -> Option<&'a str>;
    fn strip<'a>(text: &'a str, p: &str) -> Option<&'a str>;
    fn ends(s: &str, c: char) -> bool;
    fn before_last<'a>(s: &'a str, sep: &str) -> Option<&'a str>;
    fn trim(s: &str) -> &str;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    view(out)==field(S::rest(old(lines)),prefix@),
    out.is_some() ==> S::rest(final(lines))==S::rest(old(lines)).drop_first(),
))]
fn line<'a, S: Syntax>(lines: &mut Chunks<'a>, prefix: &str) -> Option<&'a str> {
    S::strip(S::next(lines)?, prefix)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures view(out)==declaration::<S>(S::pieces(text@,"\n"@))))]
fn header<S: Syntax>(text: &str) -> Option<&str> {
    let mut lines = S::split(text, "\n");
    let gid = line::<S>(&mut lines, "/- GID: ")?;
    let generality = line::<S>(&mut lines, "   generality: ")?;
    let b = line::<S>(&mut lines, "   mirror-B: ")?;
    let e = line::<S>(&mut lines, "   mirror-E: ")?;
    let anchors = line::<S>(&mut lines, "   anchors: [")?;
    if !S::ends(anchors, ']') {
        return None;
    }
    let utility = line::<S>(&mut lines, "   utility: ")?;
    let tail = line::<S>(&mut lines, "   digest: ")?;
    let digest = S::before_last(tail, " -/")?;
    if !gid.is_empty()
        && (generality == "G" || generality == "I" || generality == "E")
        && !b.is_empty()
        && !e.is_empty()
        && !S::trim(digest).is_empty()
    {
        Some(utility)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn alnum(b:u8)->bool{65<=b<=90 || 97<=b<=122 || 48<=b<=57}
spec fn capitalized(bs:Seq<u8>)->bool{
    bs.len()>0 && 65<=bs[0]<=90 && forall|i:int|0<=i<bs.len() ==> alnum(#[trigger] bs[i])
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==capitalized(name.spec_bytes())))]
fn camel(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes[0] < b'A' || bytes[0] > b'Z' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes@==name.spec_bytes(),i<=bytes.len(),forall|j:int| 0<=j<i ==> alnum(#[trigger] bytes@[j]),
        decreases bytes.len()-i
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if !((b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z') || (b'0' <= b && b <= b'9')) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg(not(verus_keep_ghost))]
use unicode_general_category::GeneralCategory;
#[cfg(not(verus_keep_ghost))]
type Characters<'a> = std::str::Chars<'a>;
#[cfg(verus_keep_ghost)]
verus! {
struct Characters<'a>{source:Ghost<&'a str>}
// All native categories apart from these five take the wildcard arm.
enum GeneralCategory{UppercaseLetter,LowercaseLetter,TitlecaseLetter,ModifierLetter,OtherLetter,Other}
trait Alphabet:Syntax{
    spec fn class(c:char)->GeneralCategory;
    fn category(c:char)->(k:GeneralCategory) ensures k==Self::class(c);
    fn width(c:char)->(n:usize) ensures n==if (c as u32)<=65535{1int}else{2int};
    spec fn left(it:&Characters<'_>)->Text;
    fn chars(s:&str)->(it:Characters<'_>) ensures Self::left(&it)==s@;
    fn advance(it:&mut Characters<'_>)->(r:Option<char>) ensures match r{
        None=>Self::left(old(it)).len()==0,
        Some(c)=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==c && Self::left(final(it))==Self::left(old(it)).drop_first()
    };
}
spec fn is_letter<S:Alphabet>(c:char)->bool{
    (c as u32)<=65535 && match S::class(c){
        GeneralCategory::UppercaseLetter | GeneralCategory::LowercaseLetter | GeneralCategory::TitlecaseLetter |
        GeneralCategory::ModifierLetter | GeneralCategory::OtherLetter=>true,
        _=>false,
    }
}
spec fn permitted<S:Alphabet>(cs:Text,first:bool)->bool decreases cs.len(){
    if cs.len()==0{!first}
    else{
        let c=cs[0];
        (c=='_' || is_letter::<S>(c) || (!first && 48<=c as u32<=57)) && permitted::<S>(cs.drop_first(),false)
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Alphabet: Syntax {
    fn category(c: char) -> GeneralCategory;
    fn width(c: char) -> usize;
    fn chars(s: &str) -> Characters<'_>;
    fn advance(it: &mut Characters<'_>) -> Option<char>;
}
// The managed parser accepts letters within one UTF-16 code unit.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==is_letter::<S>(c)))]
fn letter<S: Alphabet>(c: char) -> bool {
    S::width(c) == 1
        && matches!(
            S::category(c),
            GeneralCategory::UppercaseLetter
                | GeneralCategory::LowercaseLetter
                | GeneralCategory::TitlecaseLetter
                | GeneralCategory::ModifierLetter
                | GeneralCategory::OtherLetter
        )
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==permitted::<S>(s@,true)))]
fn valid_selector<S: Alphabet>(s: &str) -> bool {
    let mut chars = S::chars(s);
    let mut first = true;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant permitted::<S>(s@,true)==permitted::<S>(S::left(&chars),first),
        decreases S::left(&chars).len()
    ))]
    loop {
        let Some(c) = S::advance(&mut chars) else {
            return !first;
        };
        if !(c == '_'
            || letter::<S>(c)
            || !first && ('0' as u32) <= c as u32 && c as u32 <= ('9' as u32))
        {
            return false;
        }
        first = false;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn numbered(zone:Text)->bool{
    zone=="S0"@ || zone=="S1"@ || zone=="S2"@ || zone=="S3"@ || zone=="S4"@
}
spec fn direct(zone:Text)->bool{
    zone=="X_Assumptions"@ || zone=="X_Certificates"@ || zone=="X_Frontier"@
}
spec fn zone_ok(xs:Seq<&str>)->bool{
    xs.len()>=2 && if numbered(xs[0]@){
        xs.len()>=3 && (forall|i:int|1<=i<xs.len()-1 ==> capitalized((#[trigger] xs[i]).spec_bytes()))
            && (forall|i:int|2<=i<xs.len()-1 ==> xs[i-1]@!=(#[trigger] xs[i])@)
    }else{direct(xs[0]@) && xs.len()==2}
}
}
// The final component is the module, not a bucket. It may repeat its parent.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==zone_ok(parts@)))]
fn zone_allowed(parts: &[&str]) -> bool {
    if parts.len() < 2 {
        return false;
    }
    let zone = parts[0];
    if !(zone == "S0" || zone == "S1" || zone == "S2" || zone == "S3" || zone == "S4") {
        return (zone == "X_Assumptions" || zone == "X_Certificates" || zone == "X_Frontier")
            && parts.len() == 2;
    }
    if parts.len() < 3 {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 1<=i<parts.len(),forall|j:int|1<=j<i ==> capitalized((#[trigger] parts@[j]).spec_bytes()),
        decreases parts.len()-i,
    ))]
    while i < parts.len() - 1 {
        if !camel(parts[i]) {
            return false;
        }
        i += 1;
    }
    let mut j = 2;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 2<=j<parts.len(),forall|k:int|2<=k<j ==> parts@[k-1]@!=(#[trigger] parts@[k])@,
        decreases parts.len()-j,
    ))]
    while j < parts.len() - 1 {
        if parts[j - 1] == parts[j] {
            return false;
        }
        j += 1;
    }
    true
}

struct Gid<'a> {
    value: &'a str,
    stem: &'a str,
    selector: &'a str,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Grammar:Alphabet{
    spec fn divided(s:&str,at:char)->Option<(&str,&str)>;
    fn first(s:&str,at:char)->(r:Option<(&str,&str)>) ensures r==Self::divided(s,at);
    spec fn path<'a>(s:Text)->Seq<&'a str>;
    fn parts(s:&str)->(r:Vec<&str>) ensures r@==Self::path(s@);
    fn replace(s:&str,at:char,by:&str)->(r:String)
        requires by@.len()==1,
        ensures r@==Seq::new(s@.len(),|i:int|if s@[i]==at{by@[0]}else{s@[i]});
}
spec fn identifier<S:Grammar>(v:&str)->Option<Gid<'_>>{
    match S::divided(v,'.'){
        None=>None,
        Some((stem,selector))=>match after(stem@,"D5/"@){
            None=>None,
            Some(t)=>{
                let parts=S::path(t);
                if parts.len()>0 && zone_ok(parts) && capitalized(parts.last().spec_bytes()) && permitted::<S>(selector@,true){
                    Some(Gid{value:v,stem,selector})
                }else{None}
            }
        }
    }
}
spec fn dotted(stem:Text)->Text{Seq::new(stem.len(),|i:int|if stem[i]=='/'{'.'}else{stem[i]})}
}
#[cfg(not(verus_keep_ghost))]
trait Grammar: Alphabet {
    fn first(s: &str, at: char) -> Option<(&str, &str)>;
    fn parts(s: &str) -> Vec<&str>;
    fn replace(s: &str, at: char, by: &str) -> String;
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==identifier::<S>(value)))]
fn parse_gid<S: Grammar>(value: &str) -> Option<Gid<'_>> {
    let (stem, selector) = S::first(value, '.')?;
    let parts = S::parts(S::strip(stem, "D5/")?);
    if !zone_allowed(parts.as_slice())
        || !camel(parts[parts.len() - 1])
        || !valid_selector::<S>(selector)
    {
        return None;
    }
    Some(Gid {
        value,
        stem,
        selector,
    })
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r@==dotted(gid.stem@)))]
fn module<S: Grammar>(gid: &Gid<'_>) -> String {
    #[cfg(verus_keep_ghost)]
    proof! {reveal_strlit(".");}
    S::replace(gid.stem, '/', ".")
}

use crate::publication_policy::lowercase_hex;
#[cfg(verus_keep_ghost)]
verus! {
spec fn known(k:Text)->bool{
    k=="bounded-enumeration"@ || k=="checker"@ || k=="numeric-reduction"@ || k=="certified-instance"@
}
spec fn atom(t:&str)->bool{
    t.spec_bytes().len()==64 && forall|i:int|0<=i<t.spec_bytes().len()==>
        48<=#[trigger] t.spec_bytes()[i]<=57 || 97<=t.spec_bytes()[i]<=102
}
spec fn task<S:Grammar>(raw:&str)->bool{
    match S::stripped(raw,"D5-T"@){
        None=>false,
        Some(t)=>t.spec_bytes().len()==4 && forall|i:int|0<=i<t.spec_bytes().len()==>48<=#[trigger] t.spec_bytes()[i]<=57,
    }
}
spec fn basis_view(out:Option<(bool,Option<String>)>)->Option<(bool,Option<Text>)>{
    match out{
        None=>None,
        Some((r,x))=>Some((r,match x{None=>None,Some(m)=>Some(m@)})),
    }
}
spec fn named_basis<S:Grammar>(r:bool,gid:&str)->Option<(bool,Option<Text>)>{
    match identifier::<S>(gid){None=>None,Some(g)=>Some((r,Some(dotted(g.stem@))))}
}
spec fn basis_result<S:Grammar>(basis:Text,target:&str)->Option<(bool,Option<Text>)>{
    let r=basis=="refutes"@;
    if basis=="consumer"@{named_basis::<S>(false,target)}
    else if r || basis=="terminal"@{
        match S::divided(target,':'){
            None=>None,
            Some((kind,t))=>if kind@=="gid"@{named_basis::<S>(r,t)}
                else if (kind@=="atom"@ && atom(t)) || (kind@=="task"@ && task::<S>(t)){Some((r,None))}
                else{None},
        }
    }else{None}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==known(k@)))]
fn supported(k: &str) -> bool {
    k == "bounded-enumeration"
        || k == "checker"
        || k == "numeric-reduction"
        || k == "certified-instance"
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==task::<S>(raw)))]
fn valid_task<S: Grammar>(raw: &str) -> bool {
    let Some(digits) = S::strip(raw, "D5-T") else {
        return false;
    };
    digits.as_bytes().len() == 4 && digits_only(digits.as_bytes())
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures basis_view(out)==basis_result::<S>(basis@,target)))]
fn base_reference<S: Grammar>(basis: &str, target: &str) -> Option<(bool, Option<String>)> {
    let refutes = basis == "refutes";
    let raw = if basis == "consumer" {
        target
    } else if refutes || basis == "terminal" {
        let (kind, t) = S::first(target, ':')?;
        if kind == "gid" {
            t
        } else if kind == "atom" && lowercase_hex(t.as_bytes(), 64)
            || kind == "task" && valid_task::<S>(t)
        {
            return Some((refutes, None));
        } else {
            return None;
        }
    } else {
        return None;
    };
    Some((refutes, Some(module::<S>(&parse_gid::<S>(raw)?))))
}

use std::collections::BTreeSet;
type Names = BTreeSet<String>;
#[cfg(verus_keep_ghost)]
verus! {
trait References:Grammar{
    fn insert(set:&mut Names,v:String)
        ensures final(set).deep_view()==old(set).deep_view().insert(v@);
}
spec fn collected<S:Grammar>(rows:Seq<&str>,seen:Set<Text>)->Option<Set<Text>>
    decreases rows.len()
{
    if rows.len()==0{Some(seen)}
    else{match identifier::<S>(rows[0]){
        None=>None,
        Some(g)=>collected::<S>(rows.drop_first(),seen.insert(dotted(g.stem@))),
    }}
}
spec fn set_view(r:Option<Names>)->Option<Set<Text>>{
    match r{None=>None,Some(set)=>Some(set.deep_view())}
}
}
#[cfg(not(verus_keep_ghost))]
trait References: Grammar {
    fn insert(set: &mut Names, v: String);
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures set_view(r)==collected::<S>(S::pieces(raw@,","@),initial.deep_view())))]
fn premises<S: References>(raw: &str, initial: Names) -> Option<Names> {
    let mut items = S::split(raw, ",");
    let mut seen = initial;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant collected::<S>(S::pieces(raw@,","@),initial.deep_view())==collected::<S>(S::rest(&items),seen.deep_view()),
        decreases S::rest(&items).len(),
    ))]
    loop {
        let Some(item) = S::next(&mut items) else {
            return Some(seen);
        };
        let gid = parse_gid::<S>(item)?;
        S::insert(&mut seen, module::<S>(&gid));
    }
}

struct Utility<'a> {
    references: Names,
    refutes: bool,
    claim: Option<Gid<'a>>,
    result: Option<Gid<'a>>,
}
#[cfg(verus_keep_ghost)]
verus! {
struct State<'a>{refs:Set<Text>,refutes:bool,claim:Option<Gid<'a>>,result:Option<Gid<'a>>}
spec fn state<'a>(u:Utility<'a>)->State<'a>{
    State{refs:u.references.deep_view(),refutes:u.refutes,claim:u.claim,result:u.result}
}
spec fn utility<'a>(u:Option<Utility<'a>>)->Option<State<'a>>{
    match u{None=>None,Some(value)=>Some(state(value))}
}
spec fn position(key:Text)->u8{
    if key=="instance"@{1}else if key=="premises"@{2}else if key=="result"@{3}else if key=="claim"@{4}else{0}
}
spec fn updated<'a,S:References>(u:State<'a>,prev:u8,t:&'a str)->Option<(State<'a>,u8)>{
    match S::divided(t,'='){
        None=>None,
        Some((k,v))=>{
            let n=position(k@);
            if prev>=n || n>4{None}
            else if n==2{
                match collected::<S>(S::pieces(v@,","@),u.refs){
                    None=>None,
                    Some(refs)=>Some((State{refs,..u},n)),
                }
            }else{
                match identifier::<S>(v){
                    None=>None,
                    Some(g)=>Some((State{refs:u.refs.insert(dotted(g.stem@)),refutes:u.refutes,
                        result:if n==3{Some(g)}else{u.result},claim:if n==4{Some(g)}else{u.claim}},n)),
                }
            }
        }
    }
}
spec fn completed<'a,S:References>(u:State<'a>,prev:u8,items:Seq<&'a str>)->Option<State<'a>>
    decreases items.len()
{
    if items.len()==0{Some(u)}
    else{match updated::<S>(u,prev,items[0]){
        None=>None,
        Some((next,n))=>completed::<S>(next,n,items.drop_first()),
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    updated::<S>(state(initial),previous,field)==match out{None=>None,Some((v,n))=>Some((state(v),n))},
))]
fn update<'a, S: References>(
    initial: Utility<'a>,
    previous: u8,
    field: &'a str,
) -> Option<(Utility<'a>, u8)> {
    let (name, raw) = S::first(field, '=')?;
    let rank = if name == "instance" {
        1
    } else if name == "premises" {
        2
    } else if name == "result" {
        3
    } else if name == "claim" {
        4
    } else {
        return None;
    };
    if !ordered(previous, rank) {
        return None;
    }
    let mut u = initial;
    if name == "premises" {
        u.references = premises::<S>(raw, u.references)?;
    } else {
        let g = parse_gid::<S>(raw)?;
        S::insert(&mut u.references, module::<S>(&g));
        if name == "claim" {
            u.claim = Some(g);
        } else if name == "result" {
            u.result = Some(g);
        }
    }
    Some((u, rank))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures utility(out)==completed::<S>(state(initial),0,S::rest(&items))))]
fn finish<'a, S: References>(initial: Utility<'a>, items: Chunks<'a>) -> Option<Utility<'a>> {
    let mut fields = items;
    let mut u = initial;
    let mut previous = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant completed::<S>(state(initial),0,S::rest(&items))==completed::<S>(state(u),previous,S::rest(&fields)),
        decreases S::rest(&fields).len(),
    ))]
    loop {
        let Some(field) = S::next(&mut fields) else {
            return Some(u);
        };
        let (next, rank) = update::<S>(u, previous, field)?;
        previous = rank;
        u = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn start<'a,S:References>(b:Text,target:&str,tail:Seq<&'a str>)->Option<State<'a>>{
    match basis_result::<S>(b,target){
        None=>None,
        Some((refutes,m))=>{
            let refs=match m{None=>Set::empty(),Some(t)=>Set::empty().insert(t)};
            completed::<S>(State{refs,refutes,result:None,claim:None},0,tail)
        }
    }
}
spec fn body<'a,S:References>(fields:Seq<&'a str>)->Option<State<'a>>{
    if fields.len()<2{None}
    else{
        match (field(fields,"kind="@),S::stripped(fields[1],"basis="@)){
            (Some(k),Some(raw))=>if !known(k){None}else{
                match S::divided(raw,'='){
                    None=>None,
                    Some((basis,t))=>start::<S>(basis@,t,fields.drop_first().drop_first())
                }
            },
            _=>None,
        }
    }
}
spec fn parsed<'a,S:References>(text:Text)->Option<State<'a>>{
    match declaration::<S>(S::pieces(text,"\n"@)){
        None=>None,
        Some(line)=>body::<S>(S::pieces(line,"; "@))
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures utility(out)==parsed::<S>(text@)))]
fn parse<S: References>(text: &str) -> Option<Utility<'_>> {
    let mut fields = S::split(header::<S>(text)?, "; ");
    let kind = line::<S>(&mut fields, "kind=")?;
    if !supported(kind) {
        return None;
    }
    let raw = S::strip(S::next(&mut fields)?, "basis=")?;
    let (basis, target) = S::first(raw, '=')?;
    let (refutes, reference) = base_reference::<S>(basis, target)?;
    let mut refs = Names::new();
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_sets_equal!(refs.deep_view(),Set::<Text>::empty());}
    if let Some(name) = reference {
        S::insert(&mut refs, name);
    }
    finish::<S>(
        Utility {
            refutes,
            references: refs,
            claim: None,
            result: None,
        },
        fields,
    )
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn reference_set<S:References>(text:Text,root:bool)->Set<Text>{
    match parsed::<S>(text){
        None=>Set::empty(),
        Some(u)=>if root{u.refs}
            else{match u.claim{
                Some(g) if u.refutes && u.result.is_some()=>Set::empty().insert(dotted(g.stem@)),
                _=>Set::empty(),
            }},
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.deep_view()==reference_set::<S>(text@,root)))]
fn references<S: References>(text: &str, root: bool) -> Names {
    let mut names = Names::new();
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_sets_equal!(names.deep_view(),Set::<Text>::empty());}
    let Some(u) = parse::<S>(text) else {
        return names;
    };
    if root {
        return u.references;
    }
    if obligation(u.refutes, u.claim.is_some(), u.result.is_some()) {
        if let Some(g) = u.claim {
            S::insert(&mut names, module::<S>(&g));
        }
    }
    names
}

use std::collections::BTreeMap;
type Files = BTreeMap<String, String>;
type Checked<S, T> = Result<T, <S as Evidence>::Fault>;
#[cfg(verus_keep_ghost)]
verus! {
type Sources=Map<Text,Text>;
trait Evidence:References{
    type Fault;
    type Value;
    spec fn error(msg:Text)->Self::Fault;
    fn fail(msg:&'static str)->(e:Self::Fault) ensures e==Self::error(msg@);
    fn append(stem:&str,suffix:&str)->(r:String) ensures r@==stem@+suffix@;
    fn get<'a>(files:&'a Files,key:&String)->(r:Option<&'a String>) ensures match r{
        Some(s)=>files.deep_view().contains_key(key@) && s@==files.deep_view()[key@],
        None=>!files.deep_view().contains_key(key@),
    };
    spec fn missing(path:Text)->Self::Fault;
    fn absent(path:&str)->(e:Self::Fault) ensures e==Self::missing(path@);
    spec fn digest(text:Text)->Text;
    fn sha256(text:&str)->(r:String) ensures r@==Self::digest(text@);
    spec fn row(path:Text,c:Gid<'_>,cm:Text,source:Text,digest:Text,r:Gid<'_>,rm:Text)->Self::Value;
    fn encode(path:&str,c:Gid<'_>,cm:String,source:String,digest:String,r:Gid<'_>,rm:String)->(v:Self::Value)
        ensures v==Self::row(path@,c,cm@,source@,digest@,r,rm@);
}
spec fn evidence_result<S:Evidence>(files:Sources,path:Text,claim:Option<Gid<'_>>,result:Option<Gid<'_>>)->Checked<S,S::Value>{
    match (claim,result){
        (None,_)=>Err(S::error("missing claim"@)),
        (_,None)=>Err(S::error("missing result"@)),
        (Some(c),Some(r))=>{
            let source=c.stem@+".lean"@;
            if !files.contains_key(source){Err(S::missing(source))}
            else{Ok(S::row(path,c,dotted(c.stem@),source,S::digest(files[source]),r,dotted(r.stem@)))}
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Evidence: References {
    type Fault;
    type Value;
    fn fail(msg: &'static str) -> Self::Fault;
    fn append(stem: &str, suffix: &str) -> String;
    fn get<'a>(files: &'a Files, key: &String) -> Option<&'a String>;
    fn absent(path: &str) -> Self::Fault;
    fn sha256(text: &str) -> String;
    fn encode(
        path: &str,
        c: Gid<'_>,
        cm: String,
        source: String,
        digest: String,
        r: Gid<'_>,
        rm: String,
    ) -> Self::Value;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==evidence_result::<S>(files.deep_view(),path@,claim,result)))]
fn evidence<S: Evidence>(
    files: &Files,
    path: &str,
    claim: Option<Gid<'_>>,
    result: Option<Gid<'_>>,
) -> Checked<S, S::Value> {
    let Some(c) = claim else {
        return Err(S::fail("missing claim"));
    };
    let Some(r) = result else {
        return Err(S::fail("missing result"));
    };
    let source = S::append(c.stem, ".lean");
    let Some(text) = S::get(files, &source) else {
        return Err(S::absent(source.as_str()));
    };
    let digest = S::sha256(text.as_str());
    let cm = module::<S>(&c);
    let rm = module::<S>(&r);
    Ok(S::encode(path, c, cm, source, digest, r, rm))
}

type Rows<'a, T> = BTreeMap<&'a String, T>;
#[cfg(verus_keep_ghost)]
verus! {
type Scopes=Map<Text,Set<Text>>;
type Records<S>=Map<Text,<S as Evidence>::Value>;
trait Project:Evidence{
    fn starts(s:&str,p:&str)->(b:bool) ensures b==after(s@,p@).is_some();
    fn suffix(s:&str,t:&str)->(b:bool) ensures b==(s@.len()>=t@.len() && s@.skip(s@.len()-t@.len())==t@);
    fn empty(names:&Names)->(b:bool) ensures b==(names.deep_view()==Set::<Text>::empty());
    spec fn scopes(rows:&Rows<'_,Names>)->Scopes;
    spec fn records(rows:&Rows<'_,Self::Value>)->Records<Self>;
    fn save_scope<'a>(rows:&mut Rows<'a,Names>,path:&'a String,names:Names)
        ensures Self::scopes(final(rows))==Self::scopes(old(rows)).insert(path@,names.deep_view());
    fn save_record<'a>(rows:&mut Rows<'a,Self::Value>,path:&'a String,v:Self::Value)
        ensures Self::records(final(rows))==Self::records(old(rows)).insert(path@,v);
}
spec fn managed(p:Text)->bool{
    p=="Trureturing.lean"@ || (after(p,"D5/"@).is_some() && p.len()>=".lean"@.len() && p.skip(p.len()-".lean"@.len())==".lean"@)
}
spec fn projected<S:Project>(files:Sources,p:Text,text:Text,scopes:Scopes,records:Records<S>)
    ->(Scopes,Records<S>,Checked<S,()>){
    match if managed(p){parsed::<S>(text)}else{None}{
        None=>(scopes,records,Ok(())),
        Some(u)=>{
            let updated=if u.refs==Set::empty(){scopes}else{scopes.insert(p,u.refs)};
            if u.refutes && u.claim.is_some() && u.result.is_some(){
                match evidence_result::<S>(files,p,u.claim,u.result){
                    Err(e)=>(updated,records,Err(e)),
                    Ok(v)=>(updated,records.insert(p,v),Ok(())),
                }
            }else{(updated,records,Ok(()))}
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Project: Evidence {
    fn starts(s: &str, p: &str) -> bool;
    fn suffix(s: &str, t: &str) -> bool;
    fn empty(names: &Names) -> bool;
    fn save_scope<'a>(rows: &mut Rows<'a, Names>, path: &'a String, names: Names);
    fn save_record<'a>(rows: &mut Rows<'a, Self::Value>, path: &'a String, v: Self::Value);
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (S::scopes(final(scopes)),S::records(final(records)),out)==projected::<S>(files.deep_view(),path@,text@,S::scopes(old(scopes)),S::records(old(records))),
))]
fn project<'a, S: Project>(
    files: &Files,
    path: &'a String,
    text: &str,
    scopes: &mut Rows<'a, Names>,
    records: &mut Rows<'a, S::Value>,
) -> Checked<S, ()> {
    let p = path.as_str();
    if !(p == "Trureturing.lean" || S::starts(p, "D5/") && S::suffix(p, ".lean")) {
        return Ok(());
    }
    let Some(u) = parse::<S>(text) else {
        return Ok(());
    };
    if !S::empty(&u.references) {
        S::save_scope(scopes, path, u.references);
    }
    if obligation(u.refutes, u.claim.is_some(), u.result.is_some()) {
        let row = evidence::<S>(files, p, u.claim, u.result)?;
        S::save_record(records, path, row);
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
type FileIter<'a> = std::collections::btree_map::Iter<'a, String, String>;
#[cfg(verus_keep_ghost)]
verus! {
struct FileIter<'a>{items:Ghost<Seq<(&'a String,&'a String)>>}
trait Snapshot:Project{
    spec fn paths(files:Sources)->Seq<Text>;
    spec fn remaining(it:&FileIter<'_>)->Seq<(Text,Text)>;
    fn iter(files:&Files)->(it:FileIter<'_>) ensures
        Self::paths(files.deep_view()).to_set()==files.deep_view().dom(),Self::paths(files.deep_view()).no_duplicates(),
        Self::remaining(&it)==entries(files.deep_view(),Self::paths(files.deep_view()));
    fn entry<'a>(it:&mut FileIter<'a>)->(r:Option<(&'a String,&'a String)>) ensures match r{
        None=>Self::remaining(old(it)).len()==0,
        Some((p,t))=>Self::remaining(old(it)).len()>0 && Self::remaining(old(it))[0]==(p@,t@) &&
            Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
    };
    fn new_scopes<'a>()->(m:Rows<'a,Names>) ensures Self::scopes(&m)==Map::empty();
    fn new_records<'a>()->(m:Rows<'a,Self::Value>) ensures Self::records(&m)==Map::empty();
    spec fn object(scopes:Scopes,records:Records<Self>)->Self::Value;
    fn result(scopes:Rows<'_,Names>,records:Rows<'_,Self::Value>)->(v:Self::Value)
        ensures v==Self::object(Self::scopes(&scopes),Self::records(&records));
}
spec fn entries(files:Sources,paths:Seq<Text>)->Seq<(Text,Text)>{
    paths.map(|i:int,p:Text| (p,files[p]))
}
spec fn folded<S:Snapshot>(files:Sources,xs:Seq<(Text,Text)>,scopes:Scopes,records:Records<S>)->Checked<S,S::Value>
    decreases xs.len()
{
    if xs.len()==0{Ok(S::object(scopes,records))}
    else{
        let (path,text)=xs[0];
        let (new_scopes,new_records,r)=projected::<S>(files,path,text,scopes,records);
        match r{
            Err(e)=>Err(e),
            Ok(())=>folded::<S>(files,xs.drop_first(),new_scopes,new_records),
        }
    }
}
spec fn snapshot<S:Snapshot>(files:Sources)->Checked<S,S::Value>{
    folded::<S>(files,entries(files,S::paths(files)),Map::empty(),Map::empty())
}
}
#[cfg(not(verus_keep_ghost))]
trait Snapshot: Project {
    fn iter(files: &Files) -> FileIter<'_>;
    fn entry<'a>(it: &mut FileIter<'a>) -> Option<(&'a String, &'a String)>;
    fn new_scopes<'a>() -> Rows<'a, Names>;
    fn new_records<'a>() -> Rows<'a, Self::Value>;
    fn result(scopes: Rows<'_, Names>, records: Rows<'_, Self::Value>) -> Self::Value;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==snapshot::<S>(files.deep_view())))]
fn read<S: Snapshot>(files: Files) -> Checked<S, S::Value> {
    let mut scopes = S::new_scopes();
    let mut utilities = S::new_records();
    let mut it = S::iter(&files);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant snapshot::<S>(files.deep_view())==folded::<S>(files.deep_view(),S::remaining(&it),S::scopes(&scopes),S::records(&utilities)),
        decreases S::remaining(&it).len(),
    ))]
    loop {
        let Some((path, text)) = S::entry(&mut it) else {
            return Ok(S::result(scopes, utilities));
        };
        project::<S>(&files, path, text.as_str(), &mut scopes, &mut utilities)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Console<F,S:Snapshot>:Sized{
    spec fn loaded(self,file:F)->(Self,Checked<S,Seq<u8>>);
    fn load(&mut self,file:F)->(r:Checked<S,Vec<u8>>)
        ensures old(self).loaded(file)==(*final(self),match r{Err(e)=>Err(e),Ok(data)=>Ok(data@)});
    spec fn decoded(self,data:Seq<u8>)->(Self,Checked<S,Sources>);
    fn decode(&mut self,data:&[u8])->(r:Checked<S,Files>)
        ensures old(self).decoded(data@)==(*final(self),match r{Err(e)=>Err(e),Ok(files)=>Ok(files.deep_view())});
    spec fn printed(self,v:S::Value)->Self;
    fn stdout(&mut self,v:S::Value) ensures *final(self)==old(self).printed(v);
    spec fn diagnostic(self,prefix:Text,e:S::Fault)->Self;
    fn stderr(&mut self,prefix:&str,e:S::Fault) ensures *final(self)==old(self).diagnostic(prefix@,e);
}
spec fn request<F,S:Snapshot,C:Console<F,S>>(c:C,file:F)->(C,Checked<S,S::Value>){
    let (c,r)=c.loaded(file);
    match r{
        Err(e)=>(c,Err(e)),
        Ok(bytes)=>{
            let (c,r)=c.decoded(bytes);
            (c,match r{Err(e)=>Err(e),Ok(files)=>snapshot::<S>(files)})
        }
    }
}
spec fn dispatched<F,S:Snapshot,C:Console<F,S>>(c:C,file:F)->(C,u8){
    let (c,r)=request::<F,S,C>(c,file);
    match r{
        Ok(v)=>(c.printed(v),0u8),
        Err(e)=>(c.diagnostic("utility inputs: "@,e),1u8),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Console<F, S: Snapshot>: Sized {
    fn load(&mut self, file: F) -> Checked<S, Vec<u8>>;
    fn decode(&mut self, data: &[u8]) -> Checked<S, Files>;
    fn stdout(&mut self, v: S::Value);
    fn stderr(&mut self, prefix: &str, e: S::Fault);
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==request::<F,S,C>(*old(c),file)))]
fn inputs<F, S: Snapshot, C: Console<F, S>>(c: &mut C, file: F) -> Checked<S, S::Value> {
    let data = c.load(file)?;
    read::<S>(c.decode(data.as_slice())?)
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures (*final(c),code)==dispatched::<F,S,C>(*old(c),file)))]
fn run<F, S: Snapshot, C: Console<F, S>>(c: &mut C, file: F) -> u8 {
    match inputs::<F, S, C>(c, file) {
        Ok(v) => {
            c.stdout(v);
            0
        }
        Err(e) => {
            c.stderr("utility inputs: ", e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    use unicode_general_category::get_general_category;
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    struct Native;
    impl Syntax for Native {
        // verus-boundary cae80de5bb1c211ba5f676311c7ddf06f7c7258ad590da50a1e6de41935925ae Borrow the std split iterator over the supplied literal delimiter, retaining empty fields.
        fn split<'a>(text: &'a str, sep: &'static str) -> Chunks<'a> {
            text.split(sep)
        }
        // verus-boundary b7d42a44f7f8bf2fde6230affb7b6ca779831f451c25dd88dfdcf351b4018899 Advance the native iterator once and return its borrowed head, if present.
        fn next<'a>(it: &mut Chunks<'a>) -> Option<&'a str> {
            it.next()
        }
        // verus-boundary 501957f38f86520970b139ac539e94ce7c0e6523f009227a1d2a45ab55af42ab Use the standard library to strip the exact prefix, preserving the suffix verbatim.
        fn strip<'a>(text: &'a str, p: &str) -> Option<&'a str> {
            text.strip_prefix(p)
        }
        // verus-boundary fc98211b47be24a3481473ceef2af35e72d014f4187e16d27614aef63ab8dcd2 Use native str::ends_with on the supplied character.
        fn ends(s: &str, c: char) -> bool {
            s.ends_with(c)
        }
        // verus-boundary c9dcec2c5e221ecdffb63412224f15226279b7eca8b15a15500308e7a52dd1a6 Borrow the left component of the last native delimiter split.
        fn before_last<'a>(s: &'a str, sep: &str) -> Option<&'a str> {
            s.rsplit_once(sep).map(|(left, _)| left)
        }
        // verus-boundary a06d2a096edc4451a11e7cf63a16b5d8a1c69db72a389134a779581268e973b2 Borrow the native Unicode whitespace trim result.
        fn trim(s: &str) -> &str {
            s.trim()
        }
    }
    impl Alphabet for Native {
        // verus-boundary e391b11dc30d34ae295bd3b08f45be4cfcc3263c5839601cac36869e557b8d02 Observe the scalar category from the pinned Unicode general category library.
        fn category(c: char) -> GeneralCategory {
            get_general_category(c)
        }
        // verus-boundary 2fc43de8ed5ae3b4af72cd24a670159aeb24a92bfd6ce1c860caf67df83b0f4f Observe the native scalar width in UTF-16 code units.
        fn width(c: char) -> usize {
            c.len_utf16()
        }
        // verus-boundary 7bf2beed8588ba1dc2cf28dad3f2589f9c074312a49dec20b2729e878bfebe16 Obtain the native Unicode scalar iterator for the borrowed selector.
        fn chars(s: &str) -> Characters<'_> {
            s.chars()
        }
        // verus-boundary a1b62caccf404765bcbb38f195e4f0c20411ee1729034d9c631c3b04682573d1 Consume one scalar from std::str::Chars, preserving iterator order.
        fn advance(it: &mut Characters<'_>) -> Option<char> {
            it.next()
        }
    }
    impl Grammar for Native {
        // verus-boundary 20b299bfc96c227af5f79a9e48d961604c262126534bb2ccb5d62e95ac651698 Borrow both components of the first native split on the supplied delimiter.
        fn first(s: &str, at: char) -> Option<(&str, &str)> {
            s.split_once(at)
        }
        // verus-boundary 530b7e2927e0dbae3e2168dd73d224e148d48641336fc4ce872683d2fd70cdf0 Collect borrowed path components, including empty components, in native split order.
        fn parts(s: &str) -> Vec<&str> {
            s.split('/').collect()
        }
        // verus-boundary 22bb0d2ab956b472328976c23d246e1a443c9938e6df5fe3255ebf6261a58f36 Use str::replace for every occurrence of the supplied character.
        fn replace(s: &str, at: char, by: &str) -> String {
            s.replace(at, by)
        }
    }
    impl References for Native {
        // verus-boundary aa356694c9724052db00b3c08965aa5cfeb90b92f7392cc41b0ecc84073587ba Insert the supplied module into the native ordered set by string contents.
        fn insert(set: &mut Names, v: String) {
            set.insert(v);
        }
    }
    // verus-boundary ad2eaccc67156ca62782168009bd6a5cddf89fb94580b2c71ade0f904d9f3e9c Pass the original source and root flag to the verified reference selection with native string operations.
    pub(crate) fn references(text: &str, root: bool) -> BTreeSet<String> {
        super::references::<Native>(text, root)
    }
    impl Evidence for Native {
        type Fault = Box<dyn Error>;
        type Value = Value;
        // verus-boundary 882ec4d0dc9394db6e7dfa836b3ca93ab52237fbbf9db1a9316f84e7d4592647 Box the supplied static message as the original error type.
        fn fail(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary fea852c89bba0b78d57d0ffb805d10bb0acfd18f92bd0f416d47d169849b9f6e Concatenate the supplied source stem and suffix without normalizing either string.
        fn append(stem: &str, suffix: &str) -> String {
            format!("{stem}{suffix}")
        }
        // verus-boundary cdde474d7ca4774c603cec6b7bae4f92d83bf445cc757beec68d411a7ec3de92 Borrow the original source text by exact key via the native BTreeMap.
        fn get<'a>(files: &'a Files, key: &String) -> Option<&'a String> {
            files.get(key)
        }
        // verus-boundary 930348ec524a0009facee62fd1347a0fa84fc3a7d244b4d6db4cf50b6fe7f4b3 Format the original missing-source error with the supplied path.
        fn absent(path: &str) -> Self::Fault {
            format!("missing claim source: {path}").into()
        }
        // verus-boundary 00fe2845d586d1f98e10b433d6fbeff14907266fc9b4b3301d648d4f30b39b06 Compute the original lowercase sha2 digest over unmodified UTF-8 bytes, including all line endings.
        fn sha256(text: &str) -> String {
            format!("sha256:{:x}", Sha256::digest(text.as_bytes()))
        }
        // verus-boundary ca847f554ba8f9f3cf01721059878ed09ab363872a706bae154868ad6eccff6b Serialize the supplied module, claim, source and result fields using the original serde_json object representation.
        fn encode(
            path: &str,
            c: Gid<'_>,
            cm: String,
            source: String,
            digest: String,
            r: Gid<'_>,
            rm: String,
        ) -> Value {
            json!({"modulePath":path,"claimGid":c.value,"claimModule":cm,"claimSelector":c.selector,
                "claimSourcePath":source,"claimSourceSha256":digest,"resultGid":r.value,"resultModule":rm,"resultSelector":r.selector})
        }
    }
    impl Project for Native {
        // verus-boundary 5bd4cc660aeceb792669c1e008cac16e11d10ab62f98ba4c87435d49bb8cbf43 Test a literal prefix using std str::starts_with.
        fn starts(s: &str, p: &str) -> bool {
            s.starts_with(p)
        }
        // verus-boundary c157ab94e6d38f17d54eb1ead77def217ac58dc99ba013cf8564f5a92f9c246e Test a literal suffix using std str::ends_with.
        fn suffix(s: &str, t: &str) -> bool {
            s.ends_with(t)
        }
        // verus-boundary 466be8d90fb811ec5c6bc3a60c8db24e317a51292b32c2c15d479d399d035b2b Observe the native reference set's emptiness.
        fn empty(names: &Names) -> bool {
            names.is_empty()
        }
        // verus-boundary b70ec8a432a0540ca14c2408898baaf6a101bf532fb3b14c183d64da2b4a531c Store a set in the native ordered map under the original borrowed source path.
        fn save_scope<'a>(rows: &mut Rows<'a, Names>, path: &'a String, names: Names) {
            rows.insert(path, names);
        }
        // verus-boundary 6fc650fc00c611d0035e05633f7be9cbd1eb9377c60a4205072b091733745e63 Store the supplied serialized record in the native ordered map by borrowed path.
        fn save_record<'a>(rows: &mut Rows<'a, Value>, path: &'a String, v: Value) {
            rows.insert(path, v);
        }
    }
    impl Snapshot for Native {
        // verus-boundary 59f5835735ca015e4d867604d4205ce2c290aade7258a08ba87ff0be5681c3ea Iterate over each native BTreeMap entry once in ascending String key order.
        fn iter(files: &Files) -> FileIter<'_> {
            files.iter()
        }
        // verus-boundary f8f4c485582821e4a46c674190bba066872b9d36b1b6ee4a5c24f8a51b128f25 Consume the next pair of borrowed keys and values from the native map iterator.
        fn entry<'a>(it: &mut FileIter<'a>) -> Option<(&'a String, &'a String)> {
            it.next()
        }
        // verus-boundary 1c83b61b5674f5ff753035073864ffcdd83b06ce302e58558aeb2011964f0ab9 Create an empty native ordered scope map.
        fn new_scopes<'a>() -> Rows<'a, Names> {
            Rows::new()
        }
        // verus-boundary 88dd93bd25046e48ad994e158a06c733664c5d5d9174967d2f4c079441ad9cc9 Create an empty native ordered utility record map.
        fn new_records<'a>() -> Rows<'a, Value> {
            Rows::new()
        }
        // verus-boundary 61d104b91091adf9ca0c447e79b22065c1087dba6e330371168154e191ff790b Serialize both ordered maps under the original scope_inputs and utilities keys via serde_json.
        fn result(scopes: Rows<'_, Names>, records: Rows<'_, Value>) -> Value {
            json!({"scope_inputs":scopes,"utilities":records})
        }
    }
    // verus-boundary df0b170b9ed5a681e9ef0e73b3ffb30a87bc1f2acae9d5ba16eb20651b88b58f Forward the supplied map to the verified snapshot reader without changing its keys or text.
    pub(crate) fn read(files: BTreeMap<String, String>) -> Result<Value> {
        super::read::<Native>(files)
    }
    impl Console<&OsStr, Native> for Native {
        // verus-boundary 067447e3b0a7f41a1c70fb839ab8ace51c50014de69044116c787321da9bed67 Pass the original OS string directly to std::fs::read, preserving the first file error.
        fn load(&mut self, file: &OsStr) -> Result<Vec<u8>> {
            Ok(fs::read(file)?)
        }
        // verus-boundary 6c234533b8079c3b18dd8ce45c5fbd612442012c8884dd3310a06550ca2fc55f Deserialize the supplied bytes into the original string map through serde_json.
        fn decode(&mut self, data: &[u8]) -> Result<Files> {
            Ok(serde_json::from_slice(data)?)
        }
        // verus-boundary 2fa45ab9dbf79d5db644ea31e97b8bb64407d06737974f16b17b1f9e415f7b43 Display the supplied compact JSON value with the original standard-output newline.
        fn stdout(&mut self, v: Value) {
            println!("{v}");
        }
        // verus-boundary eef22b2227c2606424453d9e2a9f3e9a55a2a78b0de125ea7d9ac1b412740b3e Print the supplied prefix and original diagnostic with one standard-error newline.
        fn stderr(&mut self, prefix: &str, e: Box<dyn Error>) {
            eprintln!("{prefix}{e}");
        }
    }
    // verus-boundary 59c7f0bbd07f6c5e8566193b10d9262505b155c86467cd5fdc8e0df9b7165108 Forward the original OS path to the verified request handler and convert its numeric process status.
    pub fn run(file: &OsStr) -> ExitCode {
        ExitCode::from(super::run::<_, Native, _>(&mut Native, file))
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn document(fields: &str) -> String {
            format!(
                "/- GID: id\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: {fields}\n   digest: bound -/\n"
            )
        }
        #[test]
        fn header_keeps_the_exact_utility_and_the_last_digest_delimiter() {
            for kind in ["G", "I", "E"] {
                let text = document("  x; y  ")
                    .replace("generality: G", &format!("generality: {kind}"))
                    .replace("bound -/", " -/ other -/tail");
                assert_eq!(header::<Native>(&text), Some("  x; y  "));
            }
            assert_eq!(
                header::<Native>(&document("").replace("id", " ").replace("[]", "[a,b]")),
                Some("")
            );
        }
        #[test]
        fn header_rejects_missing_lines_bad_anchors_and_blank_digests() {
            let text = document("value");
            for (old, new) in [
                ("id", ""),
                ("generality: G", "generality: g"),
                ("mirror-B: b", "mirror-B: "),
                ("mirror-E: e", "mirror-E: "),
                ("[]", "[a] "),
                ("   utility: ", "  utility: "),
                ("bound -/", "bound"),
                ("bound", " \u{2003}\t"),
                ("\n", "\r\n"),
            ] {
                assert_eq!(header::<Native>(&text.replace(old, new)), None, "{new:?}");
            }
            for n in 0..7 {
                assert_eq!(
                    header::<Native>(&text.lines().take(n).collect::<Vec<_>>().join("\n")),
                    None
                );
            }
        }
        #[test]
        fn module_names_start_with_an_ascii_capital_and_contain_only_ascii_alphanumerics() {
            for name in ["Z", "A0", "AbC12", "XYZ"] {
                assert!(camel(name));
            }
            for name in ["", "1A", "x", "Aa_", "É", "Aβ", "A.", "A\n"] {
                assert!(!camel(name), "{name}");
            }
        }
        #[test]
        fn selectors_accept_bmp_letters_and_underscore_but_digits_only_after_the_first_scalar() {
            for s in ["_", "_1", "A9", "β", "ǅ", "ʰ", "字", "α_0"] {
                assert!(valid_selector::<Native>(s), "{s}");
            }
            for s in [
                "",
                "9a",
                "x.y",
                "x٢",
                "a\u{301}",
                "a-b",
                "x\u{10400}",
                "\u{10400}",
            ] {
                assert!(!valid_selector::<Native>(s), "{s}");
            }
        }
        #[test]
        fn numbered_zones_need_camel_buckets_without_adjacent_repeats() {
            for zone in ["S0", "S1", "S2", "S3", "S4"] {
                assert!(zone_allowed(&[zone, "A", "A"]));
                assert!(zone_allowed(&[zone, "A", "B", "A", "Module"]));
                assert!(!zone_allowed(&[zone, "Module"]));
                assert!(!zone_allowed(&[zone, "A", "A", "Module"]));
                assert!(!zone_allowed(&[zone, "A", "bad", "Module"]));
            }
            assert!(!zone_allowed(&["S5", "A", "Module"]));
        }
        #[test]
        fn direct_zones_forbid_buckets_and_still_need_a_module_component() {
            for zone in ["X_Assumptions", "X_Certificates", "X_Frontier"] {
                assert!(zone_allowed(&[zone, "Mod"]));
                assert!(!zone_allowed(&[zone]));
                assert!(!zone_allowed(&[zone, "Bucket", "Mod"]));
            }
            assert!(!zone_allowed(&[]));
            assert!(!zone_allowed(&["X_FrontierX", "Mod"]));
        }
        #[test]
        fn gid_borrows_both_components_and_dots_only_the_module_stem() {
            for (raw, leaf, name) in [
                ("D5/S0/One/Two/Three._x1", "_x1", "D5.S0.One.Two.Three"),
                ("D5/X_Frontier/Alpha.α", "α", "D5.X_Frontier.Alpha"),
                ("D5/S4/A/A.x", "x", "D5.S4.A.A"),
            ] {
                let g = parse_gid::<Native>(raw).unwrap();
                let (stem, selector) = raw.split_once('.').unwrap();
                assert!(
                    std::ptr::eq(g.value, raw)
                        && std::ptr::eq(g.stem, stem)
                        && std::ptr::eq(g.selector, selector)
                );
                assert_eq!(g.selector, leaf);
                assert_eq!(module::<Native>(&g), name);
            }
        }
        #[test]
        fn gid_rejects_missing_components_extra_dots_and_invalid_modules() {
            for raw in [
                "D5/S0/A/B",
                "D5/S0/A/B.",
                "D5/S0/A/B.c.d",
                "D5/S0//B.c",
                "D5/S1/A/.c",
                "D5/S1/A/b.c",
                "D5/S1/A/B.2c",
                "d5/S2/A/B.c",
                "D5/S4/B.c",
                "D5/X_Frontier/A/B.c",
                "D5/X_Assumptions/.α",
            ] {
                assert!(parse_gid::<Native>(raw).is_none(), "{raw}");
            }
        }
        #[test]
        fn kinds_and_basis_keep_consumer_gids_distinct_from_prefixed_targets() {
            for kind in [
                "bounded-enumeration",
                "checker",
                "numeric-reduction",
                "certified-instance",
            ] {
                assert!(supported(kind));
            }
            for kind in ["Checker", "checker ", "", "terminal"] {
                assert!(!supported(kind));
            }
            let raw = "D5/S1/Area/Module.x";
            let tagged = format!("gid:{raw}");
            for (basis, t, r) in [
                ("consumer", raw, false),
                ("refutes", tagged.as_str(), true),
                ("terminal", tagged.as_str(), false),
            ] {
                assert_eq!(
                    base_reference::<Native>(basis, t),
                    Some((r, Some("D5.S1.Area.Module".into())))
                );
            }
            for (basis, t) in [
                ("consumer", tagged.as_str()),
                ("refutes", raw),
                ("terminal", raw),
                ("consumer", "task:D5-T0123"),
                ("unknown", raw),
            ] {
                assert_eq!(base_reference::<Native>(basis, t), None);
            }
        }
        #[test]
        fn atom_and_task_require_exact_lowercase_hex_or_four_ascii_digits() {
            for (basis, r) in [("refutes", true), ("terminal", false)] {
                for target in [
                    format!("atom:{}", "af01".repeat(16)),
                    "task:D5-T0000".into(),
                    "task:D5-T9999".into(),
                ] {
                    assert_eq!(base_reference::<Native>(basis, &target), Some((r, None)));
                }
                for target in [
                    format!("atom:{}", "a".repeat(63)),
                    format!("atom:{}", "A".repeat(64)),
                    format!("atom:{}", "0".repeat(65)),
                    "task:D5-T000".into(),
                    "task:D5-T12345".into(),
                    "task:D5-X1234".into(),
                    "task:D5-T+123".into(),
                    "task:D5-T1٢3".into(),
                ] {
                    assert_eq!(base_reference::<Native>(basis, &target), None, "{target}");
                }
            }
        }
        #[test]
        fn premises_merge_existing_modules_and_deduplicate_different_selectors() {
            let raw = "D5/S1/Area/A.x,D5/S1/Area/A.y,D5/X_Frontier/Z.z";
            let prior = Names::from(["FromBasis".into()]);
            assert_eq!(
                premises::<Native>(raw, prior).unwrap(),
                Names::from([
                    "FromBasis".into(),
                    "D5.S1.Area.A".into(),
                    "D5.X_Frontier.Z".into()
                ])
            );
        }
        #[test]
        fn a_bad_or_empty_premise_discards_the_whole_list_without_trimming() {
            let a = "D5/S1/Area/A.x";
            for raw in [
                String::new(),
                format!(",{a}"),
                format!("{a},"),
                format!("{a}, {a}"),
                format!("{a},bad,{a}"),
                format!("{a},,{a}"),
            ] {
                assert!(premises::<Native>(&raw, Names::new()).is_none(), "{raw:?}");
            }
        }
        fn declaration(fields: &str) -> Option<Utility<'_>> {
            finish::<Native>(
                Utility {
                    references: Names::from(["Basis".into()]),
                    refutes: true,
                    claim: None,
                    result: None,
                },
                Native::split(fields, "; "),
            )
        }
        #[test]
        fn ordered_fields_keep_distinct_result_and_claim_selectors_and_the_basis() {
            let u=declaration("instance=D5/S1/A/P.x; premises=D5/S1/A/Q.p,D5/S1/A/Q.q; result=D5/S1/A/R.r; claim=D5/S1/A/C.c").unwrap();
            assert!(u.refutes);
            assert_eq!(u.result.unwrap().selector, "r");
            assert_eq!(u.claim.unwrap().selector, "c");
            assert_eq!(
                u.references,
                Names::from([
                    "Basis".into(),
                    "D5.S1.A.P".into(),
                    "D5.S1.A.Q".into(),
                    "D5.S1.A.R".into(),
                    "D5.S1.A.C".into()
                ])
            );
            let u = declaration("claim=D5/S1/A/C.c").unwrap();
            assert!(u.result.is_none() && u.claim.is_some());
        }
        #[test]
        fn out_of_order_repeated_or_malformed_tail_fields_invalidate_the_declaration() {
            let gid = "D5/S1/A/P.x";
            for (a, b) in [
                ("claim", "result"),
                ("result", "premises"),
                ("premises", "instance"),
                ("instance", "instance"),
                ("claim", "claim"),
                ("result", "bad"),
            ] {
                assert!(declaration(&format!("{a}={gid}; {b}={gid}")).is_none());
            }
            for tail in ["", "claim", "claim=bad", "claim=", "claim= D5/S1/A/C.c"] {
                assert!(declaration(&format!("result={gid}; {tail}")).is_none());
            }
        }
        #[test]
        fn parse_preserves_the_basis_and_all_ordered_fields() {
            let text = document(
                "kind=checker; basis=refutes=gid:D5/S0/Bucket/A.a; premises=D5/S1/Area/B.b,D5/S1/Area/B.c; result=D5/X_Frontier/R.r; claim=D5/S2/Case/C.c",
            );
            let u = parse::<Native>(&text).unwrap();
            assert!(u.refutes);
            assert_eq!(u.claim.unwrap().value, "D5/S2/Case/C.c");
            assert_eq!(u.result.unwrap().value, "D5/X_Frontier/R.r");
            assert_eq!(
                u.references,
                Names::from([
                    "D5.S0.Bucket.A".into(),
                    "D5.S1.Area.B".into(),
                    "D5.X_Frontier.R".into(),
                    "D5.S2.Case.C".into()
                ])
            );
            let other = document("kind=numeric-reduction; basis=terminal=task:D5-T0123");
            let u = parse::<Native>(&other).unwrap();
            assert!(
                !u.refutes && u.references.is_empty() && u.result.is_none() && u.claim.is_none()
            );
        }
        #[test]
        fn parse_requires_the_exact_separator_and_discards_all_fields_after_any_error() {
            let good = "kind=checker; basis=consumer=D5/S0/Bucket/A.a";
            assert!(parse::<Native>(good).is_none());
            for fields in [
                "kind=checker".into(),
                good.replace("; ", ";"),
                good.replace("; ", ";  "),
                good.replace("basis=", "base="),
                good.replace("consumer=", "consumer:"),
                format!("{good}; "),
                format!("{good}; claim=D5/S0/Bucket/C.c; claim=D5/S0/Bucket/C.c"),
                format!("{good}; premises=D5/S1/Area/B.b,"),
            ] {
                assert!(parse::<Native>(&document(&fields)).is_none(), "{fields:?}");
            }
        }
        #[test]
        fn roots_see_every_reference_while_complete_refutations_expose_only_the_claim_to_dependencies()
         {
            let text = document(
                "kind=checker; basis=refutes=gid:D5/S0/A/Base.g; instance=D5/S0/A/I.i; premises=D5/S0/A/P.p; result=D5/S0/A/R.r; claim=D5/S0/A/C.c",
            );
            assert_eq!(
                references(&text, true),
                Names::from([
                    "D5.S0.A.Base".into(),
                    "D5.S0.A.I".into(),
                    "D5.S0.A.P".into(),
                    "D5.S0.A.R".into(),
                    "D5.S0.A.C".into()
                ])
            );
            assert_eq!(references(&text, false), Names::from(["D5.S0.A.C".into()]));
        }
        #[test]
        fn partial_or_terminal_obligations_and_invalid_headers_do_not_add_dependency_edges() {
            for fields in [
                "basis=refutes=task:D5-T0001; result=D5/S0/A/R.r",
                "basis=refutes=task:D5-T0001; claim=D5/S0/A/C.c",
                "basis=terminal=task:D5-T0001; result=D5/S0/A/R.r; claim=D5/S0/A/C.c",
                "basis=consumer=D5/S0/A/C.c; result=D5/S0/A/R.r; claim=D5/S0/A/C.c",
            ] {
                let text = document(&format!("kind=checker; {fields}"));
                assert!(references(&text, false).is_empty());
                assert!(!references(&text, true).is_empty());
            }
            let bad = document("kind=checker; basis=consumer=D5/S0/A/C.c; claim=bad");
            for root in [true, false] {
                assert!(references(&bad, root).is_empty());
            }
        }
        #[test]
        fn evidence_hashes_the_exact_claim_text_and_keeps_distinct_result_fields() {
            let path = "D5/S3/Proof/Root.lean";
            let raw = "D5/S0/A/Claim.lean";
            let other = "D5/S1/B/Proof.lean";
            let files = Files::from([(raw.into(), "a\r\n".into()), (other.into(), "a\n".into())]);
            let row = evidence::<Native>(
                &files,
                path,
                parse_gid::<Native>("D5/S0/A/Claim.c"),
                parse_gid::<Native>("D5/S1/B/Proof.r"),
            )
            .unwrap();
            assert_eq!(
                row,
                json!({"modulePath":path,"claimGid":"D5/S0/A/Claim.c","claimModule":"D5.S0.A.Claim","claimSelector":"c",
                "claimSourcePath":raw,"claimSourceSha256":format!("sha256:{:x}",Sha256::digest(b"a\r\n")),
                "resultGid":"D5/S1/B/Proof.r","resultModule":"D5.S1.B.Proof","resultSelector":"r"})
            );
        }
        #[test]
        fn evidence_preserves_claim_then_result_then_missing_source_failures() {
            let files = Files::new();
            for (claim, result, err) in [
                (None, None, "missing claim"),
                (Some("D5/S1/A/Claim.c"), None, "missing result"),
                (
                    Some("D5/S1/A/Claim.c"),
                    Some("D5/S1/A/Proof.r"),
                    "missing claim source: D5/S1/A/Claim.lean",
                ),
            ] {
                assert_eq!(
                    evidence::<Native>(
                        &files,
                        "path",
                        claim.and_then(parse_gid::<Native>),
                        result.and_then(parse_gid::<Native>)
                    )
                    .unwrap_err()
                    .to_string(),
                    err
                );
            }
        }
        #[test]
        fn only_managed_sources_with_references_contribute_scope_inputs() {
            let text = document("kind=checker; basis=consumer=D5/S1/A/Claim.x");
            for path in [
                "Trureturing.lean",
                "D5/A.lean",
                "Reg/X.lean",
                "Other.lean",
                "D50/X.lean",
                "D5/A.LEAN",
                "Trureturing.lean2",
            ] {
                let key = path.to_string();
                let mut scopes = Rows::new();
                let mut records = Rows::new();
                project::<Native>(&Files::new(), &key, &text, &mut scopes, &mut records).unwrap();
                if path == "Trureturing.lean" || path == "D5/A.lean" {
                    assert_eq!(
                        scopes,
                        Rows::from([(&key, Names::from(["D5.S1.A.Claim".into()]))])
                    );
                } else {
                    assert!(scopes.is_empty());
                }
                assert!(records.is_empty());
            }
            let key = "D5/X.lean".to_string();
            for raw in ["bad", "kind=checker; basis=terminal=task:D5-T0001"] {
                let mut scopes = Rows::new();
                let mut records = Rows::new();
                project::<Native>(
                    &Files::new(),
                    &key,
                    &document(raw),
                    &mut scopes,
                    &mut records,
                )
                .unwrap();
                assert!(scopes.is_empty() && records.is_empty());
            }
        }
        #[test]
        fn scope_is_saved_before_the_first_missing_claim_source_but_no_partial_record_is_added() {
            let text = document(
                "kind=checker; basis=refutes=task:D5-T0001; result=D5/S0/A/R.r; claim=D5/S0/A/C.c",
            );
            let key = "D5/X.lean".to_string();
            let mut scopes = Rows::new();
            let mut records = Rows::new();
            assert_eq!(
                project::<Native>(&Files::new(), &key, &text, &mut scopes, &mut records)
                    .unwrap_err()
                    .to_string(),
                "missing claim source: D5/S0/A/C.lean"
            );
            assert_eq!(
                scopes[&key],
                Names::from(["D5.S0.A.C".into(), "D5.S0.A.R".into()])
            );
            assert!(records.is_empty());
        }
        fn refutation(claim: &str) -> String {
            document(&format!(
                "kind=checker; basis=refutes=task:D5-T0055; result=D5/S1/B/Proof.r; claim=D5/S0/A/{claim}.c"
            ))
        }
        #[test]
        fn read_stops_at_the_first_missing_source_in_path_order_and_ignores_unmanaged_inputs() {
            let mut files = Files::from([
                ("Trureturing.lean".into(), refutation("Last")),
                ("D5/Z.lean".into(), refutation("Second")),
                ("D5/A.lean".into(), refutation("First")),
                ("D5/0.lean".into(), document("not a declaration")),
                ("D5/00.txt".into(), refutation("Unused")),
            ]);
            for name in ["First", "Second", "Last"] {
                let source = format!("D5/S0/A/{name}.lean");
                assert_eq!(
                    read(files.clone()).unwrap_err().to_string(),
                    format!("missing claim source: {source}")
                );
                files.insert(source, String::new());
            }
            let out = read(files).unwrap();
            assert_eq!(out["utilities"].as_object().unwrap().len(), 3);
            assert_eq!(out["scope_inputs"].as_object().unwrap().len(), 3);
        }
        #[test]
        fn read_uses_the_full_map_for_claim_lookup_and_keeps_scope_only_sources() {
            let files = Files::from([
                ("D5/A.lean".into(), refutation("Later")),
                ("D5/S0/A/Later.lean".into(), "a\r\n".into()),
                (
                    "Trureturing.lean".into(),
                    document("kind=checker; basis=consumer=D5/S1/B/Proof.r"),
                ),
                ("Reg/Other.lean".into(), refutation("Unused")),
            ]);
            let out = read(files).unwrap();
            assert_eq!(
                out["scope_inputs"],
                json!({"D5/A.lean":["D5.S0.A.Later","D5.S1.B.Proof"],"Trureturing.lean":["D5.S1.B.Proof"]})
            );
            assert_eq!(out["utilities"].as_object().unwrap().len(), 1);
            assert_eq!(
                out["utilities"]["D5/A.lean"]["claimSourceSha256"],
                format!("sha256:{:x}", Sha256::digest(b"a\r\n"))
            );
            assert_eq!(
                read(Files::new()).unwrap(),
                json!({"utilities":{},"scope_inputs":{}})
            );
        }
        struct Mock {
            data: Option<Vec<u8>>,
            calls: Vec<String>,
        }
        impl Console<&OsStr, Native> for Mock {
            fn load(&mut self, file: &OsStr) -> Result<Vec<u8>> {
                assert_eq!(file, OsStr::new("snapshot request"));
                self.calls.push("load".into());
                self.data.take().ok_or_else(|| "read failed".into())
            }
            fn decode(&mut self, data: &[u8]) -> Result<Files> {
                self.calls.push("decode".into());
                Native.decode(data)
            }
            fn stdout(&mut self, v: Value) {
                self.calls.push(format!("stdout {v}\n"));
            }
            fn stderr(&mut self, prefix: &str, e: Box<dyn Error>) {
                self.calls.push(format!("stderr {prefix}{e}\n"));
            }
        }
        #[test]
        fn run_loads_one_snapshot_and_prints_the_exact_compact_result_line() {
            let data = br#"{"D5/A.lean":"bad header"}"#.to_vec();
            let mut mock = Mock {
                data: Some(data),
                calls: vec![],
            };
            assert_eq!(
                super::super::run::<_, Native, _>(&mut mock, OsStr::new("snapshot request")),
                0
            );
            assert_eq!(
                mock.calls,
                [
                    "load",
                    "decode",
                    "stdout {\"scope_inputs\":{},\"utilities\":{}}\n"
                ]
            );
        }
        #[test]
        fn run_stops_at_file_decode_or_claim_failure_and_reports_the_original_error() {
            let request = json!({"D5/Root.lean":refutation("Absent")})
                .to_string()
                .into_bytes();
            for (data, msg) in [
                (None, "read failed"),
                (Some(vec![]), "EOF while parsing a value at line 1 column 0"),
                (Some(request), "missing claim source: D5/S0/A/Absent.lean"),
            ] {
                let mut expected = vec!["load".to_string()];
                if data.is_some() {
                    expected.push("decode".to_string());
                }
                expected.push(format!("stderr utility inputs: {msg}\n"));
                let mut mock = Mock {
                    data,
                    calls: vec![],
                };
                assert_eq!(
                    super::super::run::<_, Native, _>(&mut mock, OsStr::new("snapshot request")),
                    1
                );
                assert_eq!(mock.calls, expected);
            }
        }
    }
}
