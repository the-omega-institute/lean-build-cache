//! Source header imports shared by compilation and Golden report selection.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (present || (!owned && !reference))
))]
pub fn resolved(present: bool, owned: bool, reference: bool) -> bool {
    present || (!owned && !reference)
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{imports, report_imports};

#[cfg(not(verus_keep_ghost))]
use unicode_general_category::GeneralCategory;
#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
// Native categories outside the accepted groups all reach the wildcard arm.
enum GeneralCategory{
    UppercaseLetter,LowercaseLetter,TitlecaseLetter,ModifierLetter,OtherLetter,LetterNumber,
    DecimalNumber,NonspacingMark,SpacingMark,OtherNumber,Other,
}
trait Alphabet:Sized{
    spec fn class(c:char)->GeneralCategory;
    fn category(c:char)->(k:GeneralCategory) ensures k==Self::class(c);
}
spec fn initial<S:Alphabet>(c:char)->bool{
    c=='_' || match S::class(c){
        GeneralCategory::UppercaseLetter | GeneralCategory::LowercaseLetter | GeneralCategory::TitlecaseLetter |
        GeneralCategory::ModifierLetter | GeneralCategory::OtherLetter | GeneralCategory::LetterNumber=>true,
        _=>false,
    }
}
spec fn continuation<S:Alphabet>(c:char)->bool{
    initial::<S>(c) || c=='\'' || match S::class(c){
        GeneralCategory::DecimalNumber | GeneralCategory::NonspacingMark | GeneralCategory::SpacingMark |
        GeneralCategory::OtherNumber=>true,
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Alphabet: Sized {
    fn category(c: char) -> GeneralCategory;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==initial::<S>(c)))]
fn start<S: Alphabet>(c: char) -> bool {
    c == '_'
        || matches!(
            S::category(c),
            GeneralCategory::UppercaseLetter
                | GeneralCategory::LowercaseLetter
                | GeneralCategory::TitlecaseLetter
                | GeneralCategory::ModifierLetter
                | GeneralCategory::OtherLetter
                | GeneralCategory::LetterNumber
        )
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==continuation::<S>(c)))]
fn part<S: Alphabet>(c: char) -> bool {
    start::<S>(c)
        || c == '\''
        || matches!(
            S::category(c),
            GeneralCategory::DecimalNumber
                | GeneralCategory::NonspacingMark
                | GeneralCategory::SpacingMark
                | GeneralCategory::OtherNumber
        )
}

#[cfg(verus_keep_ghost)]
verus! {
trait Lex:Alphabet{
    fn prefix<'a>(input:&'a str,t:&str)->(r:&'a str)
        requires suffix(input@,t@),
        ensures r@==input@.take(input@.len()-t@.len());
    spec fn trimmed(s:Text)->Text;
    fn trim(s:&str)->(r:&str) ensures r@==Self::trimmed(s@),r@.len()<=s@.len();
    fn strip<'a>(s:&'a str,p:&str)->(r:Option<&'a str>)
        requires p@.len()>0,
        ensures tail_view(r)==strip(s@,p@), r.is_some() ==> r.unwrap()@.len()<s@.len();
    fn head(s:&str)->(r:Option<(char,&str)>) ensures match r{
        None=>s@.len()==0,
        Some((c,t))=>s@.len()>0 && c==s@[0] && t@==s@.drop_first(),
    };
    spec fn split(s:Text,c:char)->Option<(Text,Text)>;
    fn cut(s:&str,c:char)->(r:Option<(&str,&str)>) ensures match r{
        None=>Self::split(s@,c)==None,
        Some((a,b))=>Self::split(s@,c)==Some((a@,b@)) && s@==a@.push(c)+b@ && suffix(s@,b@) && !a@.contains(c) && b@.len()<s@.len(),
    };
}
spec fn simple<S:Lex>(s:Text,first:bool)->bool decreases s.len(){
    if s.len()==0{!first}
    else{(if first{initial::<S>(s[0])}else{continuation::<S>(s[0])}) && simple::<S>(s.drop_first(),false)}
}
spec fn expanded<S:Lex>(s:Text,out:Text)->Text decreases s.len(){
    match S::split(s,'«'){
        None=>out+s,
        Some((before,tail))=>match S::split(tail,'»'){
            Some((segment,after)) if after.len()<s.len()=>{
                let prefix=out+before;
                let next=if simple::<S>(segment,true){prefix+segment}
                    else{(prefix.push('«')+segment).push('»')};
                expanded::<S>(after,next)
            },
            _=>out+s,
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Lex: Alphabet {
    fn prefix<'a>(input: &'a str, t: &str) -> &'a str;
    fn trim(s: &str) -> &str;
    fn strip<'a>(s: &'a str, p: &str) -> Option<&'a str>;
    fn head(s: &str) -> Option<(char, &str)>;
    fn cut(s: &str, c: char) -> Option<(&str, &str)>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==simple::<S>(segment@,true)))]
fn bare<S: Lex>(segment: &str) -> bool {
    let mut s = segment;
    let mut first = true;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant simple::<S>(segment@,true)==simple::<S>(s@,first),
        decreases s@.len(),
    ))]
    loop {
        let Some((c, t)) = S::head(s) else {
            return !first;
        };
        if first {
            if !start::<S>(c) {
                return false;
            }
        } else if !part::<S>(c) {
            return false;
        }
        first = false;
        s = t;
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==expanded::<S>(input@,Seq::empty())))]
fn unquote<S: Lex>(input: &str) -> String {
    let mut s = input;
    let mut result = String::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant expanded::<S>(input@,Seq::empty())==expanded::<S>(s@,result@),
        ensures expanded::<S>(input@,Seq::empty())==result@+s@,
        decreases s@.len(),
    ))]
    loop {
        let Some((before, tail)) = S::cut(s, '«') else {
            break;
        };
        let Some((segment, after)) = S::cut(tail, '»') else {
            break;
        };
        result.push_str(before);
        if bare::<S>(segment) {
            result.push_str(segment);
        } else {
            result.push('«');
            result.push_str(segment);
            result.push('»');
        }
        s = after;
    }
    result.push_str(s);
    result
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn strip(s:Text, p:Text)->Option<Text>{
    if p.len()<=s.len() && s.take(p.len() as int)==p {Some(s.skip(p.len() as int))} else {None}
}
spec fn tail_view(t:Option<&str>)->Option<Text>{
    match t { None=>None, Some(v)=>Some(v@) }
}
// The outer None is reserved for an unrepresentable depth. A missing
// terminator is an ordinary lexical failure, including at the initial depth.
spec fn comment(s:Text,depth:int)->Option<Option<Text>> decreases s.len(){
    if depth==0 { Some(Some(s)) }
    else if let Some(t)=strip(s,"/-"@) {
        if depth<i32::MAX && t.len()<s.len() {comment(t,depth+1)} else {None}
    } else if let Some(t)=strip(s,"-/"@) {
        if t.len()<s.len() {comment(t,depth-1)} else {None}
    } else if s.len()==0 {Some(None)}
    else {comment(s.drop_first(),depth)}
}
}

// Called just after the opening delimiter. Only the depth actually reached
// before closing or reaching EOF must fit i32. Keep native overflow behavior.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires comment(input@,1).is_some(),
    ensures comment(input@,1)==Some(tail_view(out)),
        out.is_some() ==> out.unwrap()@.len()<=input@.len(),
))]
fn block<S: Lex>(input: &str) -> Option<&str> {
    let mut s = input;
    let mut depth: i32 = 1;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 0<=depth, s@.len()<=input@.len(),
            comment(input@,1).is_some(), comment(s@,depth as int)==comment(input@,1),
        decreases s@.len(),
    ))]
    while depth != 0 {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_strlit("/-"); reveal_strlit("-/"); }
        if let Some(tail) = S::strip(s, "/-") {
            depth += 1;
            s = tail;
        } else if let Some(tail) = S::strip(s, "-/") {
            depth -= 1;
            s = tail;
        } else {
            let Some((_, tail)) = S::head(s) else {
                return None;
            };
            s = tail;
        }
    }
    Some(s)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn skipped<S:Lex>(input:Text)->Option<Option<Text>> decreases input.len(){
    let t=S::trimmed(input);
    if strip(t,"--"@).is_some(){
        match S::split(t,'\n'){
            None=>Some(Some(Seq::empty())),
            Some((_,rest))=>if rest.len()<input.len(){skipped::<S>(rest)}else{None},
        }
    }else if let Some(rest)=strip(t,"/-"@){
        match comment(rest,1){
            Some(Some(after))=>if after.len()<input.len(){skipped::<S>(after)}else{None},
            other=>other,
        }
    }else{Some(Some(t))}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires skipped::<S>(input@).is_some(),
    ensures skipped::<S>(input@)==Some(tail_view(out)),
        out.is_some() ==> out.unwrap()@.len()<=input@.len(),
))]
fn skip<S: Lex>(input: &str) -> Option<&str> {
    let mut s = input;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant s@.len()<=input@.len(),
            skipped::<S>(input@).is_some(), skipped::<S>(s@)==skipped::<S>(input@),
        decreases s@.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_strlit("/-"); reveal_strlit("--"); reveal_strlit(""); }
        let t = S::trim(s);
        if S::strip(t, "--").is_some() {
            let Some((_, rest)) = S::cut(t, '\n') else {
                return Some("");
            };
            s = rest;
        } else if let Some(rest) = S::strip(t, "/-") {
            let Some(after) = block::<S>(rest) else {
                return None;
            };
            s = after;
        } else {
            return Some(t);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn suffix(s:Text,t:Text)->bool{
    t.len()<=s.len() && t==s.skip(s.len()-t.len())
}
proof fn whole(s:Text) ensures suffix(s,s){
    assert(s =~= s.skip(0));
}
proof fn advance(s:Text,t:Text,u:Text)
    requires suffix(s,t),suffix(t,u),
    ensures suffix(s,u),
{
    assert(u =~= s.skip(s.len()-u.len()));
}
spec fn string_end(s:Text,escaped:bool)->Option<Text> decreases s.len(){
    if s.len()==0 {None}
    else if s[0]=='"' && !escaped {Some(s.drop_first())}
    else {string_end(s.drop_first(),!escaped && s[0]=='\\')}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures tail_view(out)==string_end(input@,false),
        out.is_some() ==> suffix(input@,out.unwrap()@),
))]
fn string_tail<S: Lex>(input: &str) -> Option<&str> {
    let mut s = input;
    #[cfg(verus_keep_ghost)]
    proof! {whole(input@);}
    let mut escaped = false;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant suffix(input@,s@), string_end(input@,false)==string_end(s@,escaped),
        decreases s@.len(),
    ))]
    loop {
        let Some((c, t)) = S::head(s) else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {advance(input@,s@,t@);}
        if c == '"' && !escaped {
            return Some(t);
        }
        escaped = !escaped && c == '\\';
        s = t;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn identifier<S:Lex>(s:Text)->(Text,bool) decreases s.len(){
    if s.len()==0 {(s,true)}
    else if s[0]=='«' {
        match S::split(s,'»'){
            Some((_,t)) if t.len()<s.len()=>identifier::<S>(t),
            _=>(s,false),
        }
    }else if continuation::<S>(s[0]) || s[0]=='.' || s[0]=='?' || s[0]=='!' {
        identifier::<S>(s.drop_first())
    }else{(s,true)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires input@.len()>0, input@[0]=='«' || initial::<S>(input@[0]),
    ensures identifier::<S>(input@)==(out.0@,out.1), suffix(input@,out.0@),
        out.1 ==> out.0@.len()<input@.len(),
))]
fn ident<S: Lex>(input: &str) -> (&str, bool) {
    #[cfg(verus_keep_ghost)]
    proof! {whole(input@);}
    let mut s = input;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant suffix(input@,s@), identifier::<S>(input@)==identifier::<S>(s@),
            s@.len()<input@.len() || (s@.len()>0 && (s@[0]=='«' || initial::<S>(s@[0]))),
        decreases s@.len(),
    ))]
    loop {
        let Some((c, t)) = S::head(s) else {
            return (s, true);
        };
        if c == '«' {
            let Some((_, after)) = S::cut(s, '»') else {
                return (s, false);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                advance(input@,s@,after@);
            }
            s = after;
        } else if part::<S>(c) || matches!(c, '.' | '?' | '!') {
            #[cfg(verus_keep_ghost)]
            proof! {advance(input@,s@,t@);}
            s = t;
        } else {
            return (s, true);
        }
    }
}

type Scan<T> = Result<T, &'static str>;
#[cfg(verus_keep_ghost)]
verus! {
type Step=(Text,Result<Text,Text>);
spec fn taken(input:Text,t:Text)->Step{
    (t,Ok(input.take(input.len()-t.len())))
}
spec fn next_word<S:Lex>(s:Text)->Step{
    if s.len()==0{(s,Ok(""@))}
    else if s[0]=='"' {
        match string_end(s.drop_first(),false){
            None=>(s,Err("unterminated string"@)),
            Some(after)=>taken(s,after),
        }
    }else if s[0]==')' || s[0]=='}' || s[0]==']'{(s,Err("unbalanced header"@))}
    else if s[0]!='«' && !initial::<S>(s[0]){taken(s,s.drop_first())}
    else{
        let (t,closed)=identifier::<S>(s);
        if closed{taken(s,t)}else{(t,Err("unterminated identifier"@))}
    }
}
spec fn scanned<S:Lex>(s:Text)->Option<Step>{
    match skipped::<S>(s){
        None=>None,
        Some(None)=>Some((""@,Err("unterminated comment"@))),
        Some(Some(t))=>Some(next_word::<S>(t)),
    }
}
spec fn word_view(w:Scan<&str>)->Result<Text,Text>{
    match w{Ok(t)=>Ok(t@),Err(e)=>Err(e@)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires scanned::<S>((*old(src))@).is_some(),
    ensures scanned::<S>((*old(src))@)==Some(((*final(src))@,word_view(out))),
        (*final(src))@.len()<=(*old(src))@.len(),
        out.is_ok() && out.unwrap()@.len()>0 ==> (*final(src))@.len()<(*old(src))@.len(),
))]
fn token<'a, S: Lex>(src: &mut &'a str) -> Scan<&'a str> {
    #[cfg(verus_keep_ghost)]
    proof! {reveal_strlit("");}
    let Some(input) = skip::<S>(*src) else {
        *src = "";
        return Err("unterminated comment");
    };
    *src = input;
    let Some((first, tail)) = S::head(input) else {
        return Ok("");
    };
    if first == '"' {
        let Some(after) = string_tail::<S>(tail) else {
            return Err("unterminated string");
        };
        #[cfg(verus_keep_ghost)]
        proof! {advance(input@,tail@,after@);}
        *src = after;
    } else if matches!(first, ')' | '}' | ']') {
        return Err("unbalanced header");
    } else if first != '«' && !start::<S>(first) {
        *src = tail;
    } else {
        let (after, closed) = ident::<S>(input);
        *src = after;
        if !closed {
            return Err("unterminated identifier");
        }
    }
    Ok(S::prefix(input, *src))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn through<S:Lex>(step:Option<Step>,flag:Text)->Option<Step>{
    match step {
        Some((s,Ok(w))) if w==flag=>scanned::<S>(s),
        _=>step,
    }
}
spec fn named<S:Lex>(input:Text)->Option<Result<(Text,Text),Text>>{
    match through::<S>(scanned::<S>(input),"all"@){
        None=>None,
        Some((_,Err(e)))=>Some(Err(e)),
        Some((s,Ok(word)))=>{
            if word.len()==0 || (!initial::<S>(word[0]) && word[0]!='«'){
                Some(Err("expected import name"@))
            }else{
                Some(Ok((s,expanded::<S>(word,Seq::empty()))))
            }
        }
    }
}
spec fn name_view(s:Text,r:Scan<String>)->Result<(Text,Text),Text>{
    match r { Ok(v)=>Ok((s,v@)),Err(e)=>Err(e@) }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires named::<S>((*old(src))@).is_some(),
    ensures named::<S>((*old(src))@)==Some(name_view((*final(src))@,out)),
        out.is_ok() ==> (*final(src))@.len()<(*old(src))@.len(),
))]
fn import_name<S: Lex>(src: &mut &str) -> Scan<String> {
    let mut word = token::<S>(src)?;
    if word == "all" {
        word = token::<S>(src)?;
    }
    let Some((first, _)) = S::head(word) else {
        return Err("expected import name");
    };
    if !start::<S>(first) && first != '«' {
        return Err("expected import name");
    }
    Ok(unquote::<S>(word))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn preamble<S:Lex>(s:Text,implicit:bool)->Option<(Step,bool)>{
    match through::<S>(scanned::<S>(s),"module"@){
        None=>None,
        Some((rest,Ok(word))) if word=="prelude"@=>match scanned::<S>(rest){
            None=>None,
            Some(next)=>Some((next,false)),
        },
        Some(step)=>Some((step,implicit && step.1.is_ok())),
    }
}
spec fn first_view(s:Text,out:Scan<(&str,bool)>)->(Step,bool){
    match out{
        Err(e)=>((s,Err(e@)),false),
        Ok((word,init))=>((s,Ok(word@)),init),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires preamble::<S>((*old(src))@,implicit).is_some(),
    ensures preamble::<S>((*old(src))@,implicit)==Some(first_view((*final(src))@,out)),
))]
fn first_word<'a, S: Lex>(src: &mut &'a str, implicit: bool) -> Scan<(&'a str, bool)> {
    let mut word = token::<S>(src)?;
    if word == "module" {
        word = token::<S>(src)?;
    }
    if word == "prelude" {
        Ok((token::<S>(src)?, false))
    } else {
        Ok((word, implicit))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Entry=Result<Option<(Text,Text)>,Text>;
spec fn entry<S:Lex>(s:Text,word:Text)->Option<Entry>{
    let public=through::<S>(Some((s,Ok(word))),"public"@);
    match through::<S>(public,"meta"@){
        None=>None,
        Some((_,Err(e)))=>Some(Err(e)),
        Some((rest,Ok(next)))=>if next!="import"@{Some(Ok(None))}
        else{match named::<S>(rest){
            None=>None,
            Some(Err(e))=>Some(Err(e)),
            Some(Ok(v))=>Some(Ok(Some(v))),
        }},
    }
}
spec fn entry_view(s:Text,result:Scan<Option<String>>)->Entry{
    match result{Err(e)=>Err(e@),Ok(None)=>Ok(None),Ok(Some(n))=>Ok(Some((s,n@)))}
}
}
// Only a recognized import reads its name. Stop before any later commands.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires entry::<S>((*old(src))@,first@).is_some(),
    ensures entry::<S>((*old(src))@,first@)==Some(entry_view((*final(src))@,out)),
        out.is_ok() && out.unwrap().is_some() ==> (*final(src))@.len()<(*old(src))@.len(),
))]
fn next_import<'a, S: Lex>(src: &mut &'a str, first: &'a str) -> Scan<Option<String>> {
    let mut word = first;
    if word == "public" {
        word = token::<S>(src)?;
    }
    if word == "meta" {
        word = token::<S>(src)?;
    }
    if word != "import" {
        return Ok(None);
    }
    Ok(Some(import_name::<S>(src)?))
}

use std::collections::BTreeSet;
type Names = BTreeSet<String>;
#[cfg(verus_keep_ghost)]
verus! {
trait Collect:Lex{
    fn remember(seen:&mut Names,name:String)->(fresh:bool)
        ensures final(seen).deep_view()==old(seen).deep_view().insert(name@),
            fresh==!old(seen).deep_view().contains(name@);
}
type Listing=Result<Seq<Text>,Text>;
spec fn listed<S:Collect>(s:Text,w:Text,seen:Set<Text>,names:Seq<Text>)->Option<Listing>
    decreases s.len()
{
    match entry::<S>(s,w){
        None=>None,
        Some(Err(e))=>Some(Err(e)),
        Some(Ok(None))=>Some(Ok(names)),
        Some(Ok(Some((rest,name))))=>match scanned::<S>(rest){
            None=>None,
            Some((_,Err(e)))=>Some(Err(e)),
            Some((tail,Ok(next)))=>{
                let out=if seen.contains(name){names}else{names.push(name)};
                if tail.len()<s.len(){listed::<S>(tail,next,seen.insert(name),out)}else{None}
            }
        }
    }
}
spec fn parsed<S:Collect>(s:Text,implicit:bool)->Option<Listing>{
    match preamble::<S>(s,implicit){
        None=>None,
        Some(((_,Err(e)),_))=>Some(Err(e)),
        Some(((rest,Ok(w)),init))=>{
            let seen=if init{Set::empty().insert("Init"@)}else{Set::empty()};
            let names=if init{seq!["Init"@]}else{Seq::empty()};
            listed::<S>(rest,w,seen,names)
        }
    }
}
spec fn listing_view(r:Scan<Vec<String>>)->Listing{
    match r{Err(e)=>Err(e@),Ok(names)=>Ok(names.deep_view())}
}
}
#[cfg(not(verus_keep_ghost))]
trait Collect: Lex {
    fn remember(seen: &mut Names, name: String) -> bool;
}

// The model propagates an unrepresentable depth only along scans reached
// before the first non-header command or failure. The unvisited body is free.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires parsed::<S>(input@,implicit_init).is_some(),
    ensures parsed::<S>(input@,implicit_init)==Some(listing_view(out)),
))]
fn parse<S: Collect>(input: &str, implicit_init: bool) -> Scan<Vec<String>> {
    let mut src = input;
    let mut names = Vec::new();
    let mut seen = Names::new();
    let (mut word, init) = first_word::<S>(&mut src, implicit_init)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_sets_equal!(seen.deep_view(),Set::<Text>::empty());
        vstd::assert_seqs_equal!(names.deep_view(),Seq::<Text>::empty());
    }
    if init {
        let mut name = String::new();
        name.push_str("Init");
        S::remember(&mut seen, name.clone());
        names.push(name);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(names.deep_view(),seq!["Init"@]);}
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant parsed::<S>(input@,implicit_init).is_some(),
            parsed::<S>(input@,implicit_init)==listed::<S>(src@,word@,seen.deep_view(),names.deep_view()),
        decreases src@.len(),
    ))]
    loop {
        let Some(name) = next_import::<S>(&mut src, word)? else {
            return Ok(names);
        };
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(names.deep_view()));
        if S::remember(&mut seen, name.clone()) {
            names.push(name);
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(names.deep_view(),prior@.push(name@));}
        }
        word = token::<S>(&mut src)?;
    }
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use unicode_general_category::get_general_category;
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct Native;
    impl Alphabet for Native {
        // verus-boundary e391b11dc30d34ae295bd3b08f45be4cfcc3263c5839601cac36869e557b8d02 Look up the pinned Unicode general category for the supplied scalar.
        fn category(c: char) -> GeneralCategory {
            get_general_category(c)
        }
    }
    impl Lex for Native {
        // verus-boundary 567cc3f4f0a380e03ddf50454d6b4763dd99f7e7908ec5afd2fe55327f3992d0 Borrow the UTF-8 prefix before a verified suffix of the original input.
        fn prefix<'a>(input: &'a str, t: &str) -> &'a str {
            &input[..input.len() - t.len()]
        }
        // verus-boundary 004bb79ded97545c67f0e261467696ed1cf6dff711a2cf71c90793a2ab635fe0 Delegate leading Unicode whitespace removal to str::trim_start.
        fn trim(s: &str) -> &str {
            s.trim_start()
        }
        // verus-boundary 151da586083368aa1626a0a8eca9cdc9e0c71ac4de6886175747610faa99b86a Borrow the native suffix after the exact nonempty delimiter.
        fn strip<'a>(s: &'a str, p: &str) -> Option<&'a str> {
            s.strip_prefix(p)
        }
        // verus-boundary 6dfb0dc7577d12e9e97237be0c9660a81504039d3ca0837fd7e0fecf724e23e2 Borrow the next native Unicode scalar and the exact UTF-8 suffix from the same iterator.
        fn head(s: &str) -> Option<(char, &str)> {
            let mut it = s.chars();
            Some((it.next()?, it.as_str()))
        }
        // verus-boundary fe91f6c60d3d9254f65786a013a6f507a9d29654dfebc26effc385eb3d60d384 Borrow the left and right slices from the first occurrence of the supplied delimiter.
        fn cut(s: &str, c: char) -> Option<(&str, &str)> {
            s.split_once(c)
        }
    }
    impl Collect for Native {
        // verus-boundary 5b0c6d39fc7078b2da6159eb2c0884d6a9186901ea82e48e63b01a7eb09f1361 Insert the exact normalized name into the native ordered set and return its freshness flag.
        fn remember(seen: &mut Names, name: String) -> bool {
            seen.insert(name)
        }
    }

    // verus-boundary e2d3ee6222a8578972e4c358ecf00ae03bc065b8c3866c7c9f2308ce69592b1d Forward to the source parser and box its diagnostic. Scanned comment depths must fit i32.
    pub fn imports(src: &str) -> Result<Vec<String>> {
        parse::<Native>(src, false).map_err(Into::into)
    }

    // verus-boundary 93c73928cf72dde02b2f5297630ffa7d4fcd4a3e8a61d3aae91b4c4a430c423b Forward to the implicit Init parser and box its diagnostic. Scanned comment depths must fit i32.
    pub fn report_imports(src: &str) -> Result<Vec<String>> {
        parse::<Native>(src, true).map_err(Into::into)
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn starts_include_letter_numbers_underscore_and_supplementary_letters() {
            for c in ['A', 'α', 'ǅ', 'ʰ', '漢', 'Ⅷ', '_', '\u{10400}'] {
                assert!(start::<Native>(c), "{c:?}");
                assert!(part::<Native>(c), "{c:?}");
            }
        }
        #[test]
        fn marks_digits_and_apostrophes_are_continuations_only() {
            for c in ['0', '٢', '\u{301}', '\u{903}', '²', '\''] {
                assert!(!start::<Native>(c), "{c:?}");
                assert!(part::<Native>(c), "{c:?}");
            }
            for c in ['.', '?', '!', '«', '»', '\u{20dd}', '-', ' '] {
                assert!(!start::<Native>(c) && !part::<Native>(c), "{c:?}");
            }
        }
        #[test]
        fn unquote_removes_only_simple_identifier_quotes() {
            for (input, expected) in [
                ("A.«Foo».«β'».«_0»", "A.Foo.β'._0"),
                ("«Ⅷ».«𐐀».«x\u{301}»", "Ⅷ.𐐀.x\u{301}"),
                ("«».«9».«x.y».«Foo!».«a b»", "«».«9».«x.y».«Foo!».«a b»"),
            ] {
                assert_eq!(unquote::<Native>(input), expected);
            }
        }
        #[test]
        fn unquote_keeps_unclosed_tails_and_uses_the_first_closing_quote() {
            assert_eq!(unquote::<Native>("pre«A»x«B.abc"), "preAx«B.abc");
            assert_eq!(unquote::<Native>("«a«b»c»«D»"), "«a«b»c»D");
            assert_eq!(unquote::<Native>("plain"), "plain");
        }
        #[test]
        fn block_tracks_nested_comments_and_stops_at_the_outer_close() {
            assert_eq!(
                block::<Native>("α/- b /- c -/ d -/ e -/import A/-"),
                Some("import A/-")
            );
            assert_eq!(block::<Native>("-/-/"), Some("-/"));
            assert_eq!(block::<Native>("-- text\n\"-/\""), Some("\""));
        }
        #[test]
        fn block_requires_every_closing_pair_and_advances_over_unicode() {
            for input in ["", "𐐀-", "/-β-/", "x/-/-/-/"] {
                assert_eq!(block::<Native>(input), None, "{input}");
            }
            let mut src = "/- /-𐐀-/";
            assert_eq!(
                token::<Native>(&mut src).unwrap_err().to_string(),
                "unterminated comment"
            );
            assert!(src.is_empty());
        }
        #[test]
        fn skip_consumes_line_comments_through_lf_and_trims_again_after_each_block() {
            assert_eq!(
                skip::<Native>("\u{2003}-- α\rimport Hidden\n/-/-/-/-/"),
                None
            );
            assert_eq!(
                skip::<Native>("\u{2003}-- α\rimport Hidden\n/- /-x-/ -/ \t--/-\n  import Z "),
                Some("import Z ")
            );
            assert_eq!(skip::<Native>("-- no LF \rimport X"), Some(""));
        }
        #[test]
        fn skip_leaves_the_first_non_comment_in_place_and_preserves_first_failure() {
            for text in ["-x", "/x", "-/", "import X /-"] {
                assert_eq!(skip::<Native>(text), Some(text));
            }
            assert_eq!(skip::<Native>("-- x\n/- ) \" «"), None);
        }
        #[test]
        fn strings_close_only_after_an_even_run_of_backslashes() {
            for quoted in ["\"\"", "\"α\\\"β\"", "\"𐐀\\\\\"", "\"/-\n--\""] {
                let source = format!("{quoted}import B");
                let mut s = source.as_str();
                assert_eq!(token::<Native>(&mut s).unwrap(), quoted);
                assert_eq!(s, "import B");
            }
        }
        #[test]
        fn unclosed_strings_leave_the_cursor_at_the_opening_quote() {
            for mut s in ["  \"", "--\n \"x\\\"", "/-b-/\"\\"] {
                let expected = &s[s.find('"').unwrap()..];
                assert_eq!(
                    token::<Native>(&mut s).unwrap_err().to_string(),
                    "unterminated string"
                );
                assert_eq!(s, expected);
            }
        }
        #[test]
        fn identifiers_consume_adjacent_quoted_segments_marks_and_punctuation() {
            for name in ["A.«b c»«x»'?!.", "«A.B»", "α\u{301}٢.Ⅷ!", "«»", "««a»"] {
                let text = format!("{name}#end");
                let mut s = text.as_str();
                assert_eq!(token::<Native>(&mut s).unwrap(), name);
                assert_eq!(s, "#end");
            }
        }
        #[test]
        fn unclosed_identifier_retains_the_unmatched_quote_after_a_valid_prefix() {
            for mut s in ["«tail", "A.«tail", " /-a-/ «α»β«tail"] {
                assert_eq!(
                    token::<Native>(&mut s).unwrap_err().to_string(),
                    "unterminated identifier"
                );
                assert_eq!(s, "«tail");
            }
        }
        #[test]
        fn token_takes_one_nonstarter_scalar_and_stops_cleanly_at_eof() {
            let mut s = " -- heading\n .?²🦉X/- eof -/";
            for want in [".", "?", "²", "🦉", "X", "", ""] {
                assert_eq!(token::<Native>(&mut s), Ok(want));
            }
            assert!(s.is_empty());
        }
        #[test]
        fn token_rejects_each_unbalanced_closer_without_consuming_it_or_later_errors() {
            for mut s in [") /-", "] /-", "} /-"] {
                let before = s;
                assert_eq!(token::<Native>(&mut s), Err("unbalanced header"));
                assert_eq!(s, before);
            }
        }
        #[test]
        fn import_name_skips_one_exact_all_and_normalizes_only_simple_segments() {
            for (text, name) in [
                ("all «Foo».«a.b»", "Foo.«a.b»"),
                ("all all", "all"),
                ("All", "All"),
                ("«all»", "all"),
            ] {
                let input = format!("import {text}");
                assert_eq!(imports(&input).unwrap(), [name]);
            }
        }
        #[test]
        fn import_name_distinguishes_missing_names_from_prior_lexical_failures() {
            for tail in ["", "all", "all -- empty", "9 /-", "\"string\"", "? ]"] {
                assert_eq!(
                    imports(&format!("import {tail}")).unwrap_err().to_string(),
                    "expected import name"
                );
            }
            for (tail, err) in [
                ("all ]", "unbalanced header"),
                ("all «x", "unterminated identifier"),
                ("/-", "unterminated comment"),
                ("\"", "unterminated string"),
            ] {
                assert_eq!(
                    imports(&format!("import {tail}")).unwrap_err().to_string(),
                    err
                );
            }
        }
        #[test]
        fn report_mode_adds_init_only_without_an_exact_prelude() {
            for src in ["", "module", "-- heading\n", "preludeX import X"] {
                assert_eq!(report_imports(src).unwrap(), ["Init"]);
                assert!(imports(src).unwrap().is_empty());
            }
            for src in ["prelude import A", "module /-x-/ prelude import A"] {
                assert_eq!(report_imports(src).unwrap(), ["A"]);
                assert_eq!(imports(src).unwrap(), ["A"]);
            }
            assert_eq!(report_imports("module import A").unwrap(), ["Init", "A"]);
        }
        #[test]
        fn preamble_consumes_module_then_prelude_once_and_propagates_the_first_error() {
            for src in ["module module ]", "prelude module ]", "prelude prelude ]"] {
                assert!(imports(src).unwrap().is_empty());
            }
            assert_eq!(
                imports("module ] /-").unwrap_err().to_string(),
                "unbalanced header"
            );
            assert_eq!(
                report_imports("module prelude /-").unwrap_err().to_string(),
                "unterminated comment"
            );
        }
        #[test]
        fn import_modifiers_are_consumed_once_in_public_then_meta_order() {
            let src = "public meta import A meta import B public import C import D";
            assert_eq!(imports(src).unwrap(), ["A", "B", "C", "D"]);
            for prefix in [
                "meta public",
                "public public",
                "meta meta",
                "Public",
                "public meta public",
            ] {
                assert_eq!(
                    imports(&format!("import A {prefix} import B ]")).unwrap(),
                    ["A"]
                );
            }
        }
        #[test]
        fn first_non_header_command_hides_later_imports_and_lexical_failures() {
            for command in ["def", "\"import X\"", "@", "public def", "meta def"] {
                let s = format!("import A {command} import Later /-");
                assert_eq!(imports(&s).unwrap(), ["A"]);
            }
            assert_eq!(
                imports("public meta } /-").unwrap_err().to_string(),
                "unbalanced header"
            );
            assert_eq!(
                imports("import A /-").unwrap_err().to_string(),
                "unterminated comment"
            );
        }
        #[test]
        fn imports_deduplicate_after_unquoting_in_first_seen_order() {
            let src =
                "import Z import «A» import all Z import A import «x.y» import x.y import «Z»";
            assert_eq!(imports(src).unwrap(), ["Z", "A", "«x.y»", "x.y"]);
            let init = "import X import «Init» import Init";
            assert_eq!(report_imports(init).unwrap(), ["Init", "X"]);
            assert_eq!(imports(init).unwrap(), ["X", "Init"]);
            assert_eq!(
                report_imports(&format!("prelude {init}")).unwrap(),
                ["X", "Init"]
            );
        }
        #[test]
        fn duplicates_do_not_suppress_subsequent_errors_or_force_scanning_the_body() {
            let src = "import A import «A» ";
            assert_eq!(
                imports(&format!("{src}import . /-"))
                    .unwrap_err()
                    .to_string(),
                "expected import name"
            );
            assert_eq!(
                report_imports(&format!("{src}] «"))
                    .unwrap_err()
                    .to_string(),
                "unbalanced header"
            );
            assert_eq!(imports(&format!("{src}def x /-")).unwrap(), ["A"]);
        }
    }
}
