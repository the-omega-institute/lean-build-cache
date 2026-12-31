//! Git-backed utility inputs for the report publication planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take == (managed || (scoped && registration))
))]
fn included(managed: bool, registration: bool, scoped: bool) -> bool {
    managed || (scoped && registration)
}

type ResultOf<S, T> = Result<T, <S as Checkout>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Checkout:Sized{
    type Fault;
    type Paths;
    spec fn listed(self,patterns:Seq<Text>,links:bool)->(Self,ResultOf<Self,Self::Paths>);
    fn list(&mut self,patterns:&[&str],links:bool)->(out:ResultOf<Self,Self::Paths>)
        ensures (*final(self),out)==old(self).listed(patterns.deep_view(),links);
}
spec fn inventory_result<S:Checkout>(s:S,scoped:bool)->(S,ResultOf<S,S::Paths>){
    let common=seq!["D5"@,"Trureturing.lean"@,":(glob)Meta/*"@];
    s.listed(if scoped{common.push("Reg"@)}else{common},false)
}
}
#[cfg(not(verus_keep_ghost))]
trait Checkout: Sized {
    type Fault;
    type Paths;
    fn list(&mut self, patterns: &[&str], links: bool) -> ResultOf<Self, Self::Paths>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==inventory_result::<S>(*old(s),scoped)))]
fn inventory<S: Checkout>(s: &mut S, scoped: bool) -> ResultOf<S, S::Paths> {
    let mut patterns = vec!["D5", "Trureturing.lean", ":(glob)Meta/*"];
    if scoped {
        patterns.push("Reg");
    }
    let args = patterns.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! {
        let common=seq!["D5"@,"Trureturing.lean"@,":(glob)Meta/*"@];
        vstd::assert_seqs_equal!(patterns.deep_view(),if scoped {common.push("Reg"@)}else{common});
        vstd::assert_seqs_equal!(args.deep_view(),patterns.deep_view());
    }
    s.list(args, false)
}

use std::collections::{BTreeMap, BTreeSet};
type Sources = BTreeMap<String, String>;
type Names = BTreeSet<String>;

#[cfg(verus_keep_ghost)]
verus! {
trait Spelling:Checkout{
    fn starts(s:&str,p:&str)->(b:bool) ensures b==prefix(s@,p@);
    fn ends(s:&str,p:&str)->(b:bool) ensures b==suffix(s@,p@);
    spec fn uppercase(s:Text)->Text;
    fn upper(s:&str)->(out:String) ensures out@==Self::uppercase(s@);
    fn remember(names:&mut Names,n:String)->(fresh:bool)
        ensures final(names).deep_view()==old(names).deep_view().insert(n@),fresh==!old(names).deep_view().contains(n@);
    spec fn unsafe_path(p:Text)->Self::Fault;
    fn reject(path:&str)->(e:Self::Fault) ensures e==Self::unsafe_path(path@);
}
spec fn prefix(s:Text,p:Text)->bool{p.len()<=s.len() && s.take(p.len() as int)==p}
spec fn suffix(s:Text,p:Text)->bool{p.len()<=s.len() && s.skip(s.len()-p.len())==p}
spec fn kept(path:Text,scoped:bool)->bool{
    path=="Trureturing.lean"@ || (suffix(path,".lean"@) && (prefix(path,"D5/"@) || (scoped && prefix(path,"Reg/"@))))
}
spec fn policy_file(dir:Text,file:Text)->bool{
    dir=="Meta"@ && prefix(file,"FILEMAP."@) && suffix(file,".toml"@)
}
spec fn checked<S:Spelling>(seen:Set<Text>,regular:bool,path:Text,dir:Text,file:Text,scoped:bool)
    ->(Set<Text>,ResultOf<S,(bool,bool)>){
    let key=S::uppercase(path);
    if !regular || seen.contains(key){(seen,Err(S::unsafe_path(path)))}
    else{(seen.insert(key),Ok((kept(path,scoped),policy_file(dir,file))))}
}
}
#[cfg(not(verus_keep_ghost))]
trait Spelling: Checkout {
    fn starts(s: &str, p: &str) -> bool;
    fn ends(s: &str, p: &str) -> bool;
    fn upper(s: &str) -> String;
    fn remember(names: &mut Names, n: String) -> bool;
    fn reject(path: &str) -> Self::Fault;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(seen).deep_view(),out)==checked::<S>(old(seen).deep_view(),regular,path@,dir@,file@,scoped)
))]
fn admit<S: Spelling>(
    seen: &mut Names,
    regular: bool,
    path: &str,
    dir: &str,
    file: &str,
    scoped: bool,
) -> ResultOf<S, (bool, bool)> {
    if !regular {
        return Err(S::reject(path));
    }
    let key = S::upper(path);
    if !S::remember(seen, key) {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(seen.deep_view(),old(seen).deep_view());}
        return Err(S::reject(path));
    }
    let managed = path == "Trureturing.lean" || S::starts(path, "D5/") && S::ends(path, ".lean");
    let take = included(
        managed,
        S::starts(path, "Reg/") && S::ends(path, ".lean"),
        scoped,
    );
    let policy = dir == "Meta" && S::starts(file, "FILEMAP.") && S::ends(file, ".toml");
    Ok((take, policy))
}

type Last<S> = Option<(String, Option<<S as Directories>::Handle>)>;
#[cfg(verus_keep_ghost)]
verus! {
type Cached<S>=Option<(Text,Option<<S as Directories>::Handle>)>;
trait Directories:Spelling{
    type Handle;
    type Code;
    spec fn split(p:Text)->Option<(Text,Text)>;
    fn separate(p:&str)->(r:Option<(&str,&str)>) ensures Self::split(p@)==match r{
        Some((a,b))=>Some((a@,b@)),None=>None,
    };
    spec fn directory(self,root:Self::Handle,path:Text)->(Self,ResultOf<Self,Option<Self::Handle>>);
    fn lookup(&mut self,root:&Self::Handle,p:&str)->(r:ResultOf<Self,Option<Self::Handle>>)
        ensures (*final(self),r)==old(self).directory(*root,p@);
    spec fn stat(self,d:Self::Handle,n:Text)->(Self,Result<bool,Self::Code>);
    fn regular(&mut self,d:&Self::Handle,n:&str)->(r:Result<bool,Self::Code>) ensures (*final(self),r)==old(self).stat(*d,n@);
    spec fn noent()->Self::Code;
    fn missing(code:&Self::Code)->(b:bool) ensures b==(*code==Self::noent());
    spec fn boxed(code:Self::Code)->Self::Fault;
    fn errno(code:Self::Code)->(e:Self::Fault) ensures e==Self::boxed(code);
}
spec fn cached<S:Directories>(c:Last<S>)->Cached<S>{
    match c{Some((p,h))=>Some((p@,h)),None=>None}
}
spec fn refreshed<S:Directories>(s:S,root:S::Handle,p:Text,last:Cached<S>)->(S,Cached<S>,ResultOf<S,()>){
    if last matches Some((prior,_)) && prior==p{(s,last,Ok(()))}
    else{
        let (s,r)=s.directory(root,p);
        match r{
            Err(e)=>(s,last,Err(e)),
            Ok(h)=>(s,Some((p,h)),Ok(())),
        }
    }
}
spec fn inspected<S:Directories>(s:S,d:S::Handle,n:Text)->(S,ResultOf<S,Option<bool>>){
    let (s,r)=s.stat(d,n);
    (s,match r{
        Ok(b)=>Ok(Some(b)),
        Err(e)=>if e==S::noent(){Ok(None)}else{Err(S::boxed(e))},
    })
}
spec fn parts<S:Directories>(p:Text)->(Text,Text){
    match S::split(p){Some(pair)=>pair,None=>(""@,p)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Directories: Spelling {
    type Handle;
    type Code;
    fn separate(p: &str) -> Option<(&str, &str)>;
    fn lookup(&mut self, root: &Self::Handle, p: &str) -> ResultOf<Self, Option<Self::Handle>>;
    fn regular(&mut self, d: &Self::Handle, n: &str) -> Result<bool, Self::Code>;
    fn missing(code: &Self::Code) -> bool;
    fn errno(code: Self::Code) -> Self::Fault;
}
#[cfg_attr(verus_keep_ghost,verus_spec(pair=>ensures (pair.0@,pair.1@)==parts::<S>(p@)))]
fn split<S: Directories>(p: &str) -> (&str, &str) {
    match S::separate(p) {
        Some(pair) => pair,
        None => ("", p),
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),cached::<S>(*final(last)),r)==refreshed::<S>(*old(s),*root,p@,cached::<S>(*old(last)))
))]
fn refresh<S: Directories>(
    s: &mut S,
    root: &S::Handle,
    p: &str,
    last: &mut Last<S>,
) -> ResultOf<S, ()> {
    if let Some((prior, _)) = &*last {
        if prior.as_str() == p {
            return Ok(());
        }
    }
    *last = Some((p.to_owned(), s.lookup(root, p)?));
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==inspected::<S>(*old(s),*dir,name@)))]
fn inspect<S: Directories>(s: &mut S, dir: &S::Handle, name: &str) -> ResultOf<S, Option<bool>> {
    match s.regular(dir, name) {
        Ok(b) => Ok(Some(b)),
        Err(e) => {
            if S::missing(&e) {
                Ok(None)
            } else {
                Err(S::errno(e))
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Reader:Directories{
    spec fn failure(msg:Text)->Self::Fault;
    fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::failure(msg@);
    spec fn opened(self,d:Self::Handle,n:Text)->(Self,ResultOf<Self,Self::Handle>);
    fn open(&mut self,d:&Self::Handle,n:&str)->(r:ResultOf<Self,Self::Handle>) ensures (*final(self),r)==old(self).opened(*d,n@);
    spec fn metadata(self,h:Self::Handle)->(Self,ResultOf<Self,bool>);
    fn is_file(&mut self,h:&Self::Handle)->(r:ResultOf<Self,bool>) ensures (*final(self),r)==old(self).metadata(*h);
    spec fn contents(self,h:Self::Handle)->(Self,ResultOf<Self,String>);
    fn text(&mut self,h:Self::Handle)->(r:ResultOf<Self,String>) ensures (*final(self),r)==old(self).contents(h);
}
spec fn read_result<S:Reader>(s:S,dir:S::Handle,base:Text,take:bool,policy:bool)->(S,ResultOf<S,Option<String>>){
    if !take && !policy{(s,Ok(None))}
    else{
        let (s,r)=s.opened(dir,base);
        match r{
            Err(e)=>(s,Err(e)),
            Ok(h)=>{
                let (s,r)=s.metadata(h);
                match r{
                    Err(e)=>(s,Err(e)),
                    Ok(false)=>(s,Err(S::failure("invalid workspace source"@))),
                    Ok(true)=>{
                        let (s,r)=s.contents(h);
                        (s,match r{Err(e)=>Err(e),Ok(text)=>Ok(if take{Some(text)}else{None})})
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Reader: Directories {
    fn error(msg: &'static str) -> Self::Fault;
    fn open(&mut self, d: &Self::Handle, n: &str) -> ResultOf<Self, Self::Handle>;
    fn is_file(&mut self, h: &Self::Handle) -> ResultOf<Self, bool>;
    fn text(&mut self, h: Self::Handle) -> ResultOf<Self, String>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==read_result::<S>(*old(s),*dir,base@,take,policy)))]
fn selected_text<S: Reader>(
    s: &mut S,
    dir: &S::Handle,
    base: &str,
    take: bool,
    policy: bool,
) -> ResultOf<S, Option<String>> {
    if !take && !policy {
        return Ok(None);
    }
    let file = s.open(dir, base)?;
    if !s.is_file(&file)? {
        return Err(S::error("invalid workspace source"));
    }
    let text = s.text(file)?;
    Ok(if take { Some(text) } else { None })
}

#[cfg(verus_keep_ghost)]
use vstd::map::assert_maps_equal_internal;
#[cfg(verus_keep_ghost)]
verus! {
type Table=Map<Text,Text>;
type Visit<S>=(S,Cached<S>,Set<Text>,ResultOf<S,Option<String>>);
trait Workspace:Reader{
    spec fn rooted(self)->(Self,ResultOf<Self,Self::Handle>);
    fn root(&mut self)->(r:ResultOf<Self,Self::Handle>) ensures (*final(self),r)==old(self).rooted();
    spec fn paths(it:&Self::Paths)->Seq<String>;
    fn next(it:&mut Self::Paths)->(path:Option<String>) ensures match path{
        None=>Self::paths(old(it)).len()==0,
        Some(p)=>Self::paths(old(it)).len()>0 && p==Self::paths(old(it))[0] &&
            Self::paths(final(it))==Self::paths(old(it)).drop_first(),
    };
    fn store(files:&mut Sources,p:String,text:String)
        ensures final(files).deep_view()==old(files).deep_view().insert(p@,text@);
}
spec fn visited<S:Workspace>(s:S,root:S::Handle,last:Cached<S>,seen:Set<Text>,path:Text,scoped:bool)->Visit<S>{
    let (dir,base)=parts::<S>(path);
    let (s,last,r)=refreshed::<S>(s,root,dir,last);
    match r{
        Err(e)=>(s,last,seen,Err(e)),
        Ok(())=>match last{
            Some((_,Some(h)))=>{
                let (s,r)=inspected::<S>(s,h,base);
                match r{
                    Err(e)=>(s,last,seen,Err(e)),
                    Ok(None)=>(s,last,seen,Ok(None)),
                    Ok(Some(regular))=>{
                        let (seen,r)=checked::<S>(seen,regular,path,dir,base,scoped);
                        match r{
                            Err(e)=>(s,last,seen,Err(e)),
                            Ok((take,policy))=>{
                                let (s,r)=read_result::<S>(s,h,base,take,policy);
                                (s,last,seen,r)
                            }
                        }
                    }
                }
            }
            _=>(s,last,seen,Ok(None)),
        }
    }
}
spec fn gathered<S:Workspace>(s:S,root:S::Handle,last:Cached<S>,seen:Set<Text>,files:Table,paths:Seq<String>,scoped:bool)
    ->(S,ResultOf<S,Table>) decreases paths.len()
{
    if paths.len()==0{(s,Ok(files))}
    else{
        let path=paths[0]@;
        let (s,last,seen,r)=visited::<S>(s,root,last,seen,path,scoped);
        match r{
            Err(e)=>(s,Err(e)),
            Ok(text)=>{
                let files=match text{Some(v)=>files.insert(path,v@),None=>files};
                gathered::<S>(s,root,last,seen,files,paths.drop_first(),scoped)
            }
        }
    }
}
spec fn captured<S:Workspace>(s:S,scoped:bool)->(S,ResultOf<S,Table>){
    let (s,r)=s.rooted();
    match r{
        Err(e)=>(s,Err(e)),
        Ok(root)=>{
            let (s,r)=inventory_result::<S>(s,scoped);
            match r{
                Err(e)=>(s,Err(e)),
                Ok(it)=>gathered::<S>(s,root,None,Set::empty(),Map::empty(),S::paths(&it),scoped),
            }
        }
    }
}
spec fn table_view<S:Workspace>(r:ResultOf<S,Sources>)->ResultOf<S,Table>{
    match r{Err(e)=>Err(e),Ok(m)=>Ok(m.deep_view())}
}
}
#[cfg(not(verus_keep_ghost))]
trait Workspace: Reader {
    fn root(&mut self) -> ResultOf<Self, Self::Handle>;
    fn next(it: &mut Self::Paths) -> Option<String>;
    fn store(files: &mut Sources, p: String, text: String);
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),cached::<S>(*final(last)),final(seen).deep_view(),out)==visited::<S>(*old(s),*root,cached::<S>(*old(last)),old(seen).deep_view(),path@,scoped),
))]
fn visit<S: Workspace>(
    s: &mut S,
    root: &S::Handle,
    last: &mut Last<S>,
    seen: &mut Names,
    path: &str,
    scoped: bool,
) -> ResultOf<S, Option<String>> {
    let (prefix, base) = split::<S>(path);
    refresh(s, root, prefix, last)?;
    let Some((_, Some(dir))) = &*last else {
        return Ok(None);
    };
    let Some(regular) = inspect(s, dir, base)? else {
        return Ok(None);
    };
    let (take, policy) = admit::<S>(seen, regular, path, prefix, base, scoped)?;
    selected_text(s, dir, base, take, policy)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),table_view::<S>(out))==captured::<S>(*old(s),scoped)))]
fn capture<S: Workspace>(s: &mut S, scoped: bool) -> ResultOf<S, Sources> {
    let root = s.root()?;
    let mut files = Sources::new();
    let mut seen = Names::new();
    let mut last = None;
    let mut paths = inventory(s, scoped)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(files);
        vstd::assert_maps_equal!(files.deep_view(),Table::empty());
        vstd::assert_sets_equal!(seen.deep_view(),Set::<Text>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant captured::<S>(*old(s),scoped)==gathered::<S>(*s,root,cached::<S>(last),seen.deep_view(),files.deep_view(),S::paths(&paths),scoped),
        decreases S::paths(&paths).len(),
    ))]
    loop {
        let Some(path) = S::next(&mut paths) else {
            return Ok(files);
        };
        if let Some(text) = visit(s, &root, &mut last, &mut seen, path.as_str(), scoped)? {
            S::store(&mut files, path, text);
        }
    }
}

type Index<'a> = BTreeMap<String, &'a String>;
#[cfg(not(verus_keep_ghost))]
type Keys<'a> = std::collections::btree_map::Keys<'a, String, String>;
#[cfg(verus_keep_ghost)]
verus! {
struct Keys<'a>{ rows:Ghost<Seq<&'a String>> }
spec fn stem(p:Text)->Option<Text>{
    if suffix(p,".lean"@){Some(p.take(p.len()-".lean"@.len()))}else{None}
}
spec fn dots(p:Text)->Text{Seq::new(p.len(),|i:int| if p[i]=='/'{'.'}else{p[i]})}
trait Modules:Workspace{
    spec fn ordered(keys:Set<Text>)->Seq<Text>;
    spec fn keys_left(it:&Keys<'_>)->Seq<Text>;
    fn keys(files:&Sources)->(it:Keys<'_>) ensures
        Self::keys_left(&it)==Self::ordered(files.deep_view().dom()),
        Self::keys_left(&it).to_set()==files.deep_view().dom(),Self::keys_left(&it).no_duplicates();
    fn next_path<'a>(it:&mut Keys<'a>)->(out:Option<&'a String>) ensures match out{
        None=>Self::keys_left(old(it)).len()==0,
        Some(p)=>Self::keys_left(old(it)).len()>0 && p@==Self::keys_left(old(it))[0]
            && Self::keys_left(final(it))==Self::keys_left(old(it)).drop_first(),
    };
    fn strip(p:&str)->(r:Option<&str>) ensures stem(p@)==match r{Some(v)=>Some(v@),None=>None};
    fn dotted(n:&str)->(r:String) ensures r@==dots(n@);
    fn bind<'a>(paths:&mut Index<'a>,key:String,p:&'a String)->(duplicate:bool)
        ensures duplicate==old(paths).deep_view().contains_key(key@),final(paths).deep_view()==old(paths).deep_view().insert(key@,p@);
}
spec fn indexed<S:Modules>(paths:Seq<Text>,map:Table)->ResultOf<S,Table> decreases paths.len(){
    if paths.len()==0{Ok(map)}
    else{match stem(paths[0]){
        None=>Err(S::failure("invalid module path"@)),
        Some(n)=>if map.contains_key(dots(n)){Err(S::failure("duplicate module"@))}
            else{indexed::<S>(paths.drop_first(),map.insert(dots(n),paths[0]))}
    }}
}
spec fn module_paths<S:Modules>(files:Table)->ResultOf<S,Table>{
    indexed::<S>(S::ordered(files.dom()),Map::empty())
}
}
#[cfg(not(verus_keep_ghost))]
trait Modules: Workspace {
    fn keys(files: &Sources) -> Keys<'_>;
    fn next_path<'a>(it: &mut Keys<'a>) -> Option<&'a String>;
    fn strip(p: &str) -> Option<&str>;
    fn dotted(n: &str) -> String;
    fn bind<'a>(paths: &mut Index<'a>, key: String, p: &'a String) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.is_ok() ==> indexed_paths(files.deep_view()),
    out matches Ok(index) ==> backed(index.deep_view(),files.deep_view()),
    module_paths::<S>(files.deep_view())==match out{Err(e)=>Err(e),Ok(m)=>Ok(m.deep_view())},
))]
fn module_index<S: Modules>(files: &Sources) -> ResultOf<S, Index<'_>> {
    let mut paths = Index::new();
    let mut it = S::keys(files);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(paths);
        vstd::assert_maps_equal!(paths.deep_view(),Table::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            forall|p:Text| #[trigger] files.deep_view().contains_key(p) ==> stem(p).is_some() || S::keys_left(&it).contains(p),
            backed(paths.deep_view(),files.deep_view()), S::keys_left(&it).to_set().subset_of(files.deep_view().dom()), module_paths::<S>(files.deep_view())==indexed::<S>(S::keys_left(&it),paths.deep_view()),
        decreases S::keys_left(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let previous: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(S::keys_left(&it)));
        let Some(path) = S::next_path(&mut it) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(previous@.len()==0);
                assert forall|p:Text| #[trigger] files.deep_view().contains_key(p) implies stem(p).is_some() by {
                    assert(!previous@.contains(p));
                }
            }
            return Ok(paths);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(previous@.contains(path@));
            assert(files.deep_view().contains_key(path@));
            assert(S::keys_left(&it).to_set().subset_of(files.deep_view().dom())) by {
                assert forall |x:Text| S::keys_left(&it).to_set().contains(x) implies files.deep_view().dom().contains(x) by {
                    let j=choose|j:int|0<=j<S::keys_left(&it).len() && S::keys_left(&it)[j]==x;
                    assert(previous@[j+1]==x);
                    assert(previous@.contains(x));
                }
            }
        }
        let Some(stem) = S::strip(path.as_str()) else {
            return Err(S::error("invalid module path"));
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|p:Text| #[trigger] files.deep_view().contains_key(p) implies self::stem(p).is_some() || S::keys_left(&it).contains(p) by {
                if !self::stem(p).is_some(){
                    assert(previous@.contains(p));
                    let j=choose|j:int| 0<=j<previous@.len() && previous@[j]==p;
                    assert(j>0);
                    assert(S::keys_left(&it)[j-1]==p);
                }
            }
        }
        let module = S::dotted(stem);
        if S::bind(&mut paths, module, path) {
            return Err(S::error("duplicate module"));
        }
    }
}

type Roots<'a> = BTreeSet<&'a str>;
#[cfg(not(verus_keep_ghost))]
type Targets<'a, 'b> = std::collections::btree_set::Iter<'b, &'a str>;
#[cfg(verus_keep_ghost)]
verus! {
struct Targets<'a,'b>{rows:Ghost<Seq<&'b &'a str>>}
spec fn canonical(n:Text)->Text{
    Seq::new(n.len(),|i:int| if n[i]=='.'{'/'}else{n[i]})+".lean"@
}
trait Target:Modules{
    spec fn todo(it:&Targets<'_,'_>)->Seq<Text>;
    fn targets<'a,'b>(roots:&'b Roots<'a>)->(it:Targets<'a,'b>)
        ensures Self::todo(&it)==Self::ordered(roots.deep_view()),Self::todo(&it).to_set()==roots.deep_view(),Self::todo(&it).no_duplicates();
    fn next_target<'a,'b>(it:&mut Targets<'a,'b>)->(out:Option<&'a str>) ensures match out{
        None=>Self::todo(old(it)).len()==0,
        Some(n)=>Self::todo(old(it)).len()>0 && n@==Self::todo(old(it))[0] && Self::todo(final(it))==Self::todo(old(it)).drop_first(),
    };
    fn find<'a>(paths:&Index<'a>,n:&str)->(r:Option<&'a String>) ensures match r{
        Some(p)=>paths.deep_view().contains_key(n@) && paths.deep_view()[n@]==p@,
        None=>!paths.deep_view().contains_key(n@),
    };
    spec fn absent(name:Text)->Self::Fault;
    fn missing_target(name:&str)->(e:Self::Fault) ensures e==Self::absent(name@);
    fn path(name:&str)->(r:String) ensures r@==canonical(name@);
}
spec fn queued<S:Target>(map:Table,todo:Seq<Text>,prior:Seq<Text>)->ResultOf<S,Seq<Text>>
    decreases todo.len()
{
    if todo.len()==0{Ok(prior)}
    else{
        let key=todo[0];
        if !map.contains_key(key){Err(S::absent(key))}
        else if map[key]!=canonical(key){Err(S::failure("invalid target"@))}
        else{queued::<S>(map,todo.drop_first(),prior.push(key))}
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Target: Modules {
    fn targets<'a, 'b>(roots: &'b Roots<'a>) -> Targets<'a, 'b>;
    fn next_target<'a, 'b>(it: &mut Targets<'a, 'b>) -> Option<&'a str>;
    fn find<'a>(paths: &Index<'a>, n: &str) -> Option<&'a String>;
    fn missing_target(name: &str) -> Self::Fault;
    fn path(name: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    queued::<S>(paths.deep_view(),S::ordered(roots.deep_view()),Seq::empty())==match out{Err(e)=>Err(e),Ok(names)=>Ok(names.deep_view())},
    out matches Ok(names) ==> names.deep_view().to_set().subset_of(paths.deep_view().dom()),
))]
fn queue<S: Target>(paths: &Index<'_>, roots: &Roots<'_>) -> ResultOf<S, Vec<String>> {
    let mut pending = Vec::new();
    let mut it = S::targets(roots);
    #[cfg(verus_keep_ghost)]
    proof! {assert(pending.deep_view()==Seq::<Text>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            queued::<S>(paths.deep_view(),S::ordered(roots.deep_view()),Seq::empty())==queued::<S>(paths.deep_view(),S::todo(&it),pending.deep_view()),
            pending.deep_view().to_set().subset_of(paths.deep_view().dom()),
        decreases S::todo(&it).len(),
    ))]
    loop {
        let Some(name) = S::next_target(&mut it) else {
            return Ok(pending);
        };
        let Some(path) = S::find(paths, name) else {
            return Err(S::missing_target(name));
        };
        if path.as_str() != S::path(name).as_str() {
            return Err(S::error("invalid target"));
        }
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(pending.deep_view()));
        pending.push(name.to_owned());
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(pending.deep_view(),prior@.push(name@));prior@.lemma_push_to_set_commute(name@);}
    }
}

use crate::lean_imports::resolved;

#[cfg(verus_keep_ghost)]
verus! {
trait Edges:Target{
    type Sorted;
    spec fn remaining(it:&Self::Sorted)->Seq<Text>;
    fn sorted(names:Names)->(it:Self::Sorted) ensures Self::remaining(&it)==Self::ordered(names.deep_view()),
        Self::remaining(&it).to_set()==names.deep_view(),Self::remaining(&it).no_duplicates();
    fn next_dep(it:&mut Self::Sorted)->(out:Option<String>) ensures match out{
        None=>Self::remaining(old(it)).len()==0,
        Some(n)=>Self::remaining(old(it)).len()>0 && n@==Self::remaining(old(it))[0]
            && Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
    };
    spec fn missing_edge(dep:Text,name:Text)->Self::Fault;
    fn unresolved(dep:&str,name:&str)->(e:Self::Fault) ensures e==Self::missing_edge(dep@,name@);
}
spec fn local(d:Text)->bool{
    d=="Trureturing"@ || prefix(d,"D5."@) || prefix(d,"Reg."@)
}
spec fn appended<S:Edges>(known:Set<Text>,name:Text,ds:Seq<Text>,reference:bool,stack:Seq<Text>)
    ->(Seq<Text>,ResultOf<S,()>) decreases ds.len()
{
    if ds.len()==0{(stack,Ok(()))}
    else{
        let d=ds[0];
        if !known.contains(d) && (reference || local(d)){(stack,Err(S::missing_edge(d,name)))}
        else{appended::<S>(known,name,ds.drop_first(),reference,if known.contains(d){stack.push(d)}else{stack})}
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Edges: Target {
    type Sorted;
    fn sorted(names: Names) -> Self::Sorted;
    fn next_dep(it: &mut Self::Sorted) -> Option<String>;
    fn unresolved(dep: &str, name: &str) -> Self::Fault;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(stack).deep_view(),out)==appended::<S>(paths.deep_view().dom(),name@,S::ordered(names.deep_view()),reference,old(stack).deep_view()),
    final(stack).deep_view().to_set().subset_of(old(stack).deep_view().to_set().union(paths.deep_view().dom())),
))]
fn append<S: Edges>(
    paths: &Index<'_>,
    name: &str,
    names: Names,
    reference: bool,
    stack: &mut Vec<String>,
) -> ResultOf<S, ()> {
    let mut it = S::sorted(names);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            appended::<S>(paths.deep_view().dom(),name@,S::ordered(names.deep_view()),reference,old(stack).deep_view())
              ==appended::<S>(paths.deep_view().dom(),name@,S::remaining(&it),reference,stack.deep_view()),
            stack.deep_view().to_set().subset_of(old(stack).deep_view().to_set().union(paths.deep_view().dom())),
        decreases S::remaining(&it).len(),
    ))]
    loop {
        let Some(dep) = S::next_dep(&mut it) else {
            return Ok(());
        };
        let d = dep.as_str();
        let owned = d == "Trureturing" || S::starts(d, "D5.") || S::starts(d, "Reg.");
        let present = S::find(paths, d).is_some();
        if !resolved(present, owned, reference) {
            return Err(S::unresolved(d, name));
        }
        if present {
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(stack.deep_view()));
            stack.push(dep);
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(stack.deep_view(),prior@.push(dep@));prior@.lemma_push_to_set_commute(dep@);}
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Header:Edges{
    spec fn references(text:Text,root:bool)->Set<Text>;
    fn refs(text:&str,root:bool)->(r:Names) ensures r.deep_view()==Self::references(text@,root);
    spec fn imported(text:Text)->ResultOf<Self,Seq<Text>>;
    fn imports(text:&str)->(r:ResultOf<Self,Vec<String>>)
        ensures Self::imported(text@)==match r{Err(e)=>Err(e),Ok(ns)=>Ok(ns.deep_view())};
    fn distinct(names:Vec<String>)->(r:Names) ensures r.deep_view()==names.deep_view().to_set();
}
spec fn dependencies<S:Header>(known:Set<Text>,name:Text,text:Text,root:bool,stack:Seq<Text>)->(Seq<Text>,ResultOf<S,()>){
    let refs=S::references(text,root);
    match S::imported(text){
        Err(e)=>(stack,Err(e)),
        Ok(ns)=>{
            let (pending,r)=appended::<S>(known,name,S::ordered(ns.to_set()),false,stack);
            match r{
                Err(e)=>(pending,Err(e)),
                Ok(())=>appended::<S>(known,name,S::ordered(refs),true,pending)
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Header: Edges {
    fn refs(text: &str, root: bool) -> Names;
    fn imports(text: &str) -> ResultOf<Self, Vec<String>>;
    fn distinct(names: Vec<String>) -> Names;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(stack).deep_view(),out)==dependencies::<S>(paths.deep_view().dom(),name@,text@,root,old(stack).deep_view()),
    old(stack).deep_view().to_set().subset_of(paths.deep_view().dom()) ==> final(stack).deep_view().to_set().subset_of(paths.deep_view().dom()),
))]
fn enqueue<S: Header>(
    paths: &Index<'_>,
    name: &str,
    text: &str,
    root: bool,
    stack: &mut Vec<String>,
) -> ResultOf<S, ()> {
    let refs = S::refs(text, root);
    let deps = S::distinct(S::imports(text)?);
    append::<S>(paths, name, deps, false, stack)?;
    append::<S>(paths, name, refs, true, stack)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn backed(paths:Table,files:Table)->bool{
    forall|k:Text| paths.contains_key(k) ==> files.contains_key(#[trigger] paths[k])
}
trait Traverse:Header{
    fn source<'a>(files:&'a Sources,paths:&Index<'_>,name:&String)->(text:&'a str)
        requires paths.deep_view().contains_key(name@),backed(paths.deep_view(),files.deep_view()),
        ensures text@==files.deep_view()[paths.deep_view()[name@]];
    fn root_name(roots:&Roots<'_>,name:&str)->(r:bool) ensures r==roots.deep_view().contains(name@);
}
spec fn walked<S:Traverse>(files:Table,paths:Table,roots:Set<Text>,pending:Seq<Text>,seen:Set<Text>)
    ->ResultOf<S,Set<Text>>
    decreases paths.dom().difference(seen).len(),pending.len()
    via smaller::<S>
{
    if pending.len()==0{Ok(seen)}
    else{
        let k=pending.last();
        let tail=pending.drop_last();
        if seen.contains(k){walked::<S>(files,paths,roots,tail,seen)}
        else if !paths.contains_key(k){Err(S::absent(k))}
        else{
            let (stack,r)=dependencies::<S>(paths.dom(),k,files[paths[k]],roots.contains(k),tail);
            match r{Err(e)=>Err(e),Ok(())=>walked::<S>(files,paths,roots,stack,seen.insert(k))}
        }
    }
}
proof fn advance(all:Set<Text>,seen:Set<Text>,k:Text)
    requires all.contains(k),!seen.contains(k),
    ensures all.difference(seen.insert(k)).len()<all.difference(seen).len()
{
    assert(all.difference(seen).contains(k));
    vstd::assert_sets_equal!(all.difference(seen.insert(k)),all.difference(seen).remove(k));
}
#[via_fn]
proof fn smaller<S:Traverse>(files:Table,paths:Table,roots:Set<Text>,pending:Seq<Text>,seen:Set<Text>){
    if pending.len()>0 && !seen.contains(pending.last()) && paths.contains_key(pending.last()){
        advance(paths.dom(),seen,pending.last());
    }
}
spec fn closure_view<S:Traverse>(r:ResultOf<S,Names>)->ResultOf<S,Set<Text>>{
    match r{Err(e)=>Err(e),Ok(names)=>Ok(names.deep_view())}
}
}
#[cfg(not(verus_keep_ghost))]
trait Traverse: Header {
    fn source<'a>(files: &'a Sources, paths: &Index<'_>, name: &String) -> &'a str;
    fn root_name(roots: &Roots<'_>, name: &str) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires backed(paths.deep_view(),files.deep_view()),pending.deep_view().to_set().subset_of(paths.deep_view().dom()),
    ensures closure_view::<S>(out)==walked::<S>(files.deep_view(),paths.deep_view(),roots.deep_view(),pending.deep_view(),Set::empty()),
))]
fn closure<S: Traverse>(
    files: &Sources,
    paths: &Index<'_>,
    roots: &Roots<'_>,
    pending: Vec<String>,
) -> ResultOf<S, Names> {
    let mut stack = pending;
    let mut seen = Names::new();
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_sets_equal!(seen.deep_view(),Set::<Text>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            backed(paths.deep_view(),files.deep_view()),
            stack.deep_view().to_set().subset_of(paths.deep_view().dom()),
            walked::<S>(files.deep_view(),paths.deep_view(),roots.deep_view(),stack.deep_view(),seen.deep_view())==
                walked::<S>(files.deep_view(),paths.deep_view(),roots.deep_view(),pending.deep_view(),Set::empty()),
        decreases paths.deep_view().dom().difference(seen.deep_view()).len(),stack.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<(Seq<Text>, Set<Text>)> =
            verus_exec_expr!(Ghost((stack.deep_view(), seen.deep_view())));
        let Some(name) = stack.pop() else {
            return Ok(seen);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(prior@.0,stack.deep_view().push(name@));
            stack.deep_view().lemma_push_to_set_commute(name@);
            assert(paths.deep_view().contains_key(name@));
            assert(prior@.0.last()==name@);
            assert(prior@.0.drop_last()==stack.deep_view());
        }
        if !S::remember(&mut seen, name.clone()) {
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_sets_equal!(seen.deep_view(),prior@.1);}
            continue;
        }
        #[cfg(verus_keep_ghost)]
        proof! {advance(paths.deep_view().dom(),prior@.1,name@);}
        let text = S::source(files, paths, &name);
        enqueue::<S>(
            paths,
            name.as_str(),
            text,
            S::root_name(roots, name.as_str()),
            &mut stack,
        )?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn indexed_paths(files:Table)->bool{
    forall|p:Text| #[trigger] files.contains_key(p) ==> stem(p).is_some()
}
spec fn reachable(p:Text,seen:Set<Text>)->bool{
    match stem(p){Some(n)=>seen.contains(dots(n)),None=>false}
}
spec fn selected(files:Table,seen:Set<Text>)->Table{
    files.restrict(files.dom().filter(|p:Text| reachable(p,seen)))
}
trait Filter:Traverse{
    fn contains(seen:&Names,key:&String)->(b:bool) ensures b==seen.deep_view().contains(key@);
    fn retain(files:&mut Sources,seen:&Names)
        requires indexed_paths(old(files).deep_view()),
        ensures final(files).deep_view()==selected(old(files).deep_view(),seen.deep_view());
}
spec fn targets_result<S:Filter>(files:Table,roots:Set<Text>)->ResultOf<S,(Table,Set<Text>)>{
    match module_paths::<S>(files){
        Err(e)=>Err(e),
        Ok(paths)=>match queued::<S>(paths,S::ordered(roots),Seq::empty()){
            Err(e)=>Err(e),
            Ok(stack)=>match walked::<S>(files,paths,roots,stack,Set::empty()){
                Err(e)=>Err(e),
                Ok(seen)=>Ok((selected(files,seen),seen)),
            }
        }
    }
}
spec fn scoped_result<S:Filter>(s:S,roots:Set<Text>)->(S,ResultOf<S,(Table,Set<Text>)>){
    let (s,r)=captured::<S>(s,true);
    (s,match r{Err(e)=>Err(e),Ok(files)=>targets_result::<S>(files,roots)})
}
spec fn scope_view<S:Filter>(r:ResultOf<S,(Sources,Names)>)->ResultOf<S,(Table,Set<Text>)>{
    match r{Err(e)=>Err(e),Ok((files,seen))=>Ok((files.deep_view(),seen.deep_view()))}
}
}
#[cfg(not(verus_keep_ghost))]
trait Filter: Traverse {
    fn contains(seen: &Names, key: &String) -> bool;
    fn retain(files: &mut Sources, seen: &Names);
}
#[cfg_attr(verus_keep_ghost,verus_spec(b=>requires stem(p@).is_some(),ensures b==reachable(p@,seen.deep_view())))]
fn keep<S: Filter>(p: &str, seen: &Names) -> bool {
    let key = S::dotted(S::strip(p).unwrap());
    S::contains(seen, &key)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),scope_view::<S>(out))==scoped_result::<S>(*old(s),roots.deep_view())))]
fn scoped<S: Filter>(s: &mut S, roots: &Roots<'_>) -> ResultOf<S, (Sources, Names)> {
    let mut files = capture(s, true)?;
    let seen = {
        let paths = module_index::<S>(&files)?;
        let pending = queue::<S>(&paths, roots)?;
        closure::<S>(&files, &paths, roots, pending)?
    };
    S::retain(&mut files, &seen);
    Ok((files, seen))
}

#[cfg(verus_keep_ghost)]
verus! {
// The standard library supplies UTF-16 encoding and sorting. Its ordering
// contract is on code units, including when a scalar needs a surrogate pair.
spec fn earlier(a:Seq<u16>,b:Seq<u16>)->bool{
    (a.len()<b.len() && b.take(a.len() as int)==a)
      || exists|i:int| 0<=i<a.len() && i<b.len() && a.take(i)==b.take(i) && a[i]<b[i]
}
trait Output:Filter{
    type Value;
    spec fn parsed(self,files:Table)->(Self,ResultOf<Self,Self::Value>);
    fn parse(&mut self,files:Sources)->(out:ResultOf<Self,Self::Value>) ensures (*final(self),out)==old(self).parsed(files.deep_view());
    spec fn units(s:Text)->Seq<u16>;
    spec fn module_order(self,seen:Set<Text>)->(Self,Seq<Text>);
    fn utf16(&mut self,seen:Names)->(v:Vec<String>) ensures
        (*final(self),v.deep_view())==old(self).module_order(seen.deep_view()),
        v.deep_view().no_duplicates(),v.deep_view().to_set()==seen.deep_view(),
        forall|i:int,j:int| 0<=i<j<v.len() ==> earlier(Self::units(v.deep_view()[i]),Self::units(v.deep_view()[j]));
    spec fn assigned(self,v:Self::Value,field:Text,modules:Seq<Text>)->(Self,Self::Value);
    fn assign(&mut self,v:Self::Value,field:&str,modules:Vec<String>)->(out:Self::Value)
        ensures (*final(self),out)==old(self).assigned(v,field@,modules.deep_view());
}
spec fn reported<S:Output>(s:S,files:Table,seen:Set<Text>)->(S,ResultOf<S,S::Value>){
    let (s,r)=s.parsed(files);
    match r{
        Err(e)=>(s,Err(e)),
        Ok(value)=>{
            let (s,modules)=s.module_order(seen);
            let (s,v)=s.assigned(value,"modules"@,modules);
            (s,Ok(v))
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Output: Filter {
    type Value;
    fn parse(&mut self, files: Sources) -> ResultOf<Self, Self::Value>;
    fn utf16(&mut self, seen: Names) -> Vec<String>;
    fn assign(&mut self, v: Self::Value, field: &str, modules: Vec<String>) -> Self::Value;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==reported::<S>(*old(s),files.deep_view(),seen.deep_view())))]
fn report<S: Output>(s: &mut S, files: Sources, seen: Names) -> ResultOf<S, S::Value> {
    let value = s.parse(files)?;
    let modules = s.utf16(seen);
    Ok(s.assign(value, "modules", modules))
}

const USAGE: &str = "usage: report-utility-workspace [--targets MODULES]";
#[cfg(verus_keep_ghost)]
verus! {
trait Arguments:Output{
    type Arg;
    spec fn utf(arg:&Self::Arg)->Option<&str>;
    fn matches(arg:&Self::Arg,expected:&str)->(b:bool)
        ensures b==match Self::utf(arg){Some(t)=>t@==expected@,None=>false};
    fn unicode(arg:&Self::Arg)->(r:Option<&str>) ensures r==Self::utf(arg);
    spec fn tokens(s:Text)->Set<Text>;
    fn roots(s:&str)->(r:Roots<'_>) ensures r.deep_view()==Self::tokens(s@);
    fn empty(roots:&Roots<'_>)->(b:bool) ensures b==(roots.deep_view()==Set::<Text>::empty());
}
spec fn workspace_result<S:Arguments>(s:S,args:Seq<S::Arg>)->(S,ResultOf<S,S::Value>){
    if args.len()==0{
        let (s,r)=captured::<S>(s,false);
        match r{Err(e)=>(s,Err(e)),Ok(files)=>s.parsed(files)}
    }else if args.len()!=2 || !(S::utf(&args[0]) matches Some(flag) && flag@=="--targets"@){
        (s,Err(S::failure(USAGE@)))
    }else{
        match S::utf(&args[1]){
            None=>(s,Err(S::failure("invalid targets"@))),
            Some(names)=>{
                let roots=S::tokens(names@);
                if roots==Set::<Text>::empty(){(s,Err(S::failure("no targets"@)))}
                else{
                    let (s,r)=scoped_result::<S>(s,roots);
                    match r{Err(e)=>(s,Err(e)),Ok((files,seen))=>reported::<S>(s,files,seen)}
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Arguments: Output {
    type Arg;
    fn matches(arg: &Self::Arg, expected: &str) -> bool;
    fn unicode(arg: &Self::Arg) -> Option<&str>;
    fn roots(s: &str) -> Roots<'_>;
    fn empty(roots: &Roots<'_>) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==workspace_result::<S>(*old(s),args@)))]
fn workspace<S: Arguments>(s: &mut S, args: &[S::Arg]) -> ResultOf<S, S::Value> {
    if args.is_empty() {
        let files = capture(s, false)?;
        return s.parse(files);
    }
    if args.len() != 2 || !S::matches(&args[0], "--targets") {
        return Err(S::error(USAGE));
    }
    let Some(names) = S::unicode(&args[1]) else {
        return Err(S::error("invalid targets"));
    };
    let roots = S::roots(names);
    if S::empty(&roots) {
        return Err(S::error("no targets"));
    }
    let (files, seen) = scoped(s, &roots)?;
    report(s, files, seen)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Console:Arguments{
    spec fn printed(self,v:Self::Value)->Self;
    fn stdout(&mut self,v:Self::Value) ensures *final(self)==old(self).printed(v);
    spec fn diagnostic(self,prefix:Text,e:Self::Fault)->Self;
    fn stderr(&mut self,prefix:&str,e:Self::Fault) ensures *final(self)==old(self).diagnostic(prefix@,e);
}
spec fn dispatched<S:Console>(s:S,args:Seq<S::Arg>)->(S,u8){
    let (s,r)=workspace_result::<S>(s,args);
    match r{
        Ok(v)=>(s.printed(v),0u8),
        Err(e)=>(s.diagnostic("utility workspace: "@,e),1u8)
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Console: Arguments {
    fn stdout(&mut self, v: Self::Value);
    fn stderr(&mut self, prefix: &str, e: Self::Fault);
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures (*final(s),code)==dispatched::<S>(*old(s),args@)))]
fn run<S: Console>(s: &mut S, args: &[S::Arg]) -> u8 {
    match workspace(s, args) {
        Ok(v) => {
            s.stdout(v);
            0
        }
        Err(e) => {
            s.stderr("utility workspace: ", e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::lean_imports::imports;
    use crate::{
        report_selection::runtime::directory,
        utility_inputs::runtime::{read, references},
    };
    use rustix::{
        fs::{self, AtFlags, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde_json::{Value, json};
    use std::{error::Error, ffi::OsString, fs::File, io::Read, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    struct Native;
    impl Checkout for Native {
        type Fault = Box<dyn Error>;
        type Paths = std::collections::btree_map::IntoKeys<String, Option<String>>;
        // verus-boundary 20fc13630b17b1005b8de56923f0bd5c7dc66d97de80d1deab61d35b607dc41c Forward the specified patterns and link mode to the shared Git reader, preserving its ordered keys and first error.
        fn list(&mut self, patterns: &[&str], links: bool) -> Result<Self::Paths> {
            Ok(crate::git_inventory::inventory(patterns, links)?.into_keys())
        }
    }

    impl Spelling for Native {
        // verus-boundary 5bd4cc660aeceb792669c1e008cac16e11d10ab62f98ba4c87435d49bb8cbf43 Match the native case-sensitive prefix on the borrowed text.
        fn starts(s: &str, p: &str) -> bool {
            s.starts_with(p)
        }
        // verus-boundary c923c85c1576d18c462932b2be8d3af5d0f8cf309372bbb14de5657158c239cf Match the native case-sensitive suffix on the borrowed text.
        fn ends(s: &str, p: &str) -> bool {
            s.ends_with(p)
        }
        // verus-boundary 0fe9c177d1da4761a0e44129097dcde593600e7ebc3e23dafa128d0912c1b109 Apply the original full Unicode uppercase mapping to the workspace path.
        fn upper(s: &str) -> String {
            s.to_uppercase()
        }
        // verus-boundary e7f089ef0af1d43b227c9efb95ea08f0e73e96da47be3b4e17dc7139f0c0969f Insert a native ordered-set key, returning whether it was new.
        fn remember(names: &mut Names, n: String) -> bool {
            names.insert(n)
        }
        // verus-boundary c15b10205ea002ad703073d1e6c74f4fdc30c45384bcc5a33d00434a88f351b4 Retain the original diagnostic and unmodified offending spelling.
        fn reject(path: &str) -> Self::Fault {
            format!("unsafe or duplicate workspace path: {path}").into()
        }
    }
    impl Directories for Native {
        type Handle = File;
        type Code = Errno;
        // verus-boundary 1f59c028abe00d86a8b19e61ff7de6e8e7775c7f74ada51ba1f44ee8c9fd2d8e Borrow both sides of the final native slash without normalizing.
        fn separate(p: &str) -> Option<(&str, &str)> {
            p.rsplit_once('/')
        }
        // verus-boundary 6d091de908898df67a16de7c456d03ee850d6745f8de1603ce3efb2b3bb2aaa4 Use the shared root-relative directory reader and its original missing-component behavior.
        fn lookup(&mut self, root: &File, p: &str) -> Result<Option<File>> {
            directory(root, p)
        }
        // verus-boundary 9e5bda7d73f3784b13f5fb952c1b1d8a5bd57b4b99134b44c3e4362611fc7002 Observe the native regular-file discriminant without following the final component.
        fn regular(&mut self, d: &File, n: &str) -> std::result::Result<bool, Errno> {
            fs::statat(d, n, AtFlags::SYMLINK_NOFOLLOW)
                .map(|st| FileType::from_raw_mode(st.st_mode) == FileType::RegularFile)
        }
        // verus-boundary 86112c0b8d15bbdc3f6132818f9cce94c6c83fae91b9396e6b6ee7789a345449 Compare the original rustix status with ENOENT.
        fn missing(code: &Errno) -> bool {
            *code == Errno::NOENT
        }
        // verus-boundary b277cad5050e3979791e5e5a41312591dd0178cc52087d63f4830ffcf78d84ba Preserve the original native error conversion.
        fn errno(code: Errno) -> Self::Fault {
            code.into()
        }
    }
    impl Reader for Native {
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Preserve the original error conversion for a static diagnostic.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary 06ba36bf010d32582c297ccc9b559abf60b0ea142356fcb476c52c3902e7b272 Open the original basename relative to the verified directory with no-follow nonblocking flags.
        fn open(&mut self, d: &File, n: &str) -> Result<File> {
            Ok(File::from(fs::openat(
                d,
                n,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )?))
        }
        // verus-boundary 02a998fcaab7a270766288c6d30be30dafb3082cee9dd7ef8429049432c43003 Read metadata from the descriptor actually opened to detect a type change.
        fn is_file(&mut self, h: &File) -> Result<bool> {
            Ok(h.metadata()?.is_file())
        }
        // verus-boundary 602d941fa33dd9ac86b01275adbfa7e2b3ef830e8a85820839aaafb3388a5d14 Read the whole file as UTF-8 without newline conversion or error suppression.
        fn text(&mut self, mut h: File) -> Result<String> {
            let mut text = String::new();
            h.read_to_string(&mut text)?;
            Ok(text)
        }
    }
    impl Workspace for Native {
        // verus-boundary 121c600f064399aa286b27550666fb7643815d9613165bb2a6fc5d524a330bf6 Open the current workspace root before the Git request.
        fn root(&mut self) -> Result<File> {
            Ok(File::open(".")?)
        }
        // verus-boundary 6fb275a43586ab405c70d6c543040f978db4cd39350270a97e319635373c7fc3 Consume one path from the original ordered Git inventory iterator.
        fn next(it: &mut Self::Paths) -> Option<String> {
            it.next()
        }
        // verus-boundary ccead89a2001f88ef4f570da3294d364d8b19b7bec6c45d3c11fff40db2b8542 Retain the original path and byte-preserving UTF-8 text in the native ordered table.
        fn store(files: &mut Sources, p: String, text: String) {
            files.insert(p, text);
        }
    }

    impl Modules for Native {
        // verus-boundary 25f6fe6f471d1790b52d94eb7d75c01cf1391c171c34c4a70ca32d4432b05e6c Borrow the native source table's path keys in their existing sorted order.
        fn keys(files: &Sources) -> Keys<'_> {
            files.keys()
        }
        // verus-boundary c86f4dfc669db65f9a9a8eb8a78b818a22521b32526dc609acc0b88835a9469d Advance the borrowed map iterator once.
        fn next_path<'a>(it: &mut Keys<'a>) -> Option<&'a String> {
            it.next()
        }
        // verus-boundary d306ee1f0fe256579fe409eb147a87f0b668eceee090b56c35aa60ea989ea109 Strip one exact case-sensitive suffix from a borrowed path.
        fn strip(p: &str) -> Option<&str> {
            p.strip_suffix(".lean")
        }
        // verus-boundary 7a6a7b163ed4fa98c2ab0fa14f3a8e2e4ef245d9c5cbbc4c12223537f77720cf Replace every native slash in the stem with a dot.
        fn dotted(n: &str) -> String {
            n.replace('/', ".")
        }
        // verus-boundary 2506d13c54a1c61428731a00f49dce19f889e666902fab5c49b413b75570d80d Insert a borrowed source key and observe whether it replaced an existing module.
        fn bind<'a>(paths: &mut Index<'a>, key: String, p: &'a String) -> bool {
            paths.insert(key, p).is_some()
        }
    }
    impl Target for Native {
        // verus-boundary dde583143aa399b8a8ce9e13572f20d4ab0edca4b1ae18798ff9a08b044efb16 Iterate distinct borrowed targets in the original sorted set order.
        fn targets<'a, 'b>(roots: &'b Roots<'a>) -> Targets<'a, 'b> {
            roots.iter()
        }
        // verus-boundary 7b5924eb4f7901fd36f5e97a52864cd23d0a7d4e689083b07a21555678196297 Copy the next borrowed target without allocation.
        fn next_target<'a, 'b>(it: &mut Targets<'a, 'b>) -> Option<&'a str> {
            it.next().copied()
        }
        // verus-boundary 78bd19c49d4244ad43c2ee3d0cede16502278acb6e99c47ff29252b5cac73700 Use the native module map to recover the original path key.
        fn find<'a>(paths: &Index<'a>, n: &str) -> Option<&'a String> {
            paths.get(n).copied()
        }
        // verus-boundary 62a13e7e8d6a12022010ceaa00b621fe29f19fe6b02b1f33e0b2dad5b902a23d Format the original missing-target diagnostic.
        fn missing_target(name: &str) -> Self::Fault {
            format!("missing target {name}").into()
        }
        // verus-boundary 02c019c090e29f9bc215ea25e3ee31c1173bb15e9e2e2420f2c3ec4ba13d99ee Replace dots by slashes and append the case-sensitive extension.
        fn path(name: &str) -> String {
            format!("{}.lean", name.replace('.', "/"))
        }
    }
    impl Edges for Native {
        type Sorted = std::collections::btree_set::IntoIter<String>;
        // verus-boundary 747dff98cad7437f0796ba5157b1371a651a3ae38f2cdbdc8cc5bece47ee90b1 Transfer ownership of the ordered string set to its native iterator.
        fn sorted(names: Names) -> Self::Sorted {
            names.into_iter()
        }
        // verus-boundary 1aa6594d6bd92b0746e5aecf1f0143aab0f94dd7854ae8568e72d323c915ac04 Consume one dependency from the ordered set.
        fn next_dep(it: &mut Self::Sorted) -> Option<String> {
            it.next()
        }
        // verus-boundary 73a08e34f72d76d6e9070271a50b8f64a00ee2a35852b46c744f1c85212280a5 Format the first unresolved dependency and its original referring module.
        fn unresolved(dep: &str, name: &str) -> Self::Fault {
            format!("missing dependency {dep} of {name}").into()
        }
    }
    impl Header for Native {
        // verus-boundary df8abd88f81e89de9a137236b13a5bd5f57ab228aa5f0c6431be889ee6f51675 Forward this module's exact source and root status to the existing utility declaration reader.
        fn refs(text: &str, root: bool) -> Names {
            references(text, root)
        }
        // verus-boundary 6e61850cebdddf3d61b4cd8c97ff5afc4e32786e3e02bf4e190b6756a96aa281 Read Lean header imports through the original shared parser with its original diagnostic.
        fn imports(text: &str) -> Result<Vec<String>> {
            imports(text)
        }
        // verus-boundary a22bba25d6c69b7da5b9c42fc4ab28bff74d08f27bdcb8aec7b06e273eeba0df Convert just the imports to the native sorted set, preserving overlap with references.
        fn distinct(names: Vec<String>) -> Names {
            names.into_iter().collect()
        }
    }
    impl Traverse for Native {
        // verus-boundary aa57fe2c5eeb21b43ecc824a99f778ea5f99dff537ef04a31a0ac845fb4b9f64 Borrow text by the proven-present module name and its original key in the unchanged source table.
        fn source<'a>(files: &'a Sources, paths: &Index<'_>, name: &String) -> &'a str {
            &files[paths[name]]
        }
        // verus-boundary f4315071ab56268e7fbe4f58e2c1ab8bc7ebdc123993df2a0b9efa7f53635bbb Query the original set of requested targets independently of the traversal stack.
        fn root_name(roots: &Roots<'_>, name: &str) -> bool {
            roots.contains(name)
        }
    }
    impl Filter for Native {
        // verus-boundary a973853e7a3741ffe0af45c7c63a34e0f9bc61b83cc67b341a75fc22598c59b2 Observe exact membership in the native BTreeSet.
        fn contains(seen: &Names, key: &String) -> bool {
            seen.contains(key)
        }
        // verus-boundary a553e058809e8a400998afe83e2695c314418ca3e96ab2f6f365f0c455a3c1a1 Apply the verified keep callback to each indexed source key once via native BTreeMap::retain, leaving values intact.
        fn retain(files: &mut Sources, seen: &Names) {
            files.retain(|path, _| keep::<Self>(path, seen));
        }
    }
    impl Output for Native {
        type Value = Value;
        // verus-boundary 39a52a567e72cfe7bd5b104e8555f39355f0ccdf5d4fab9c40377258f58fd02a Forward the selected map unchanged to utility_inputs::read, preserving its value or error.
        fn parse(&mut self, files: Sources) -> Result<Value> {
            read(files)
        }
        // verus-boundary 770539ff1f684b514bbd2aaa6b6d2adeb4fd8236cd2cff7b99c70d141222d4ec Collect distinct owned names from the native BTreeSet and use std sorting by lexicographic UTF-16 code units.
        fn utf16(&mut self, seen: Names) -> Vec<String> {
            let mut modules: Vec<_> = seen.into_iter().collect();
            modules.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
            modules
        }
        // verus-boundary b8babc0d5358d9b169700292ac3c4d5dfb17b165dcf1a141955aa97420a4e537 Set the supplied field in the object returned by read using serde_json, preserving array order.
        fn assign(&mut self, mut v: Value, field: &str, modules: Vec<String>) -> Value {
            v[field] = json!(modules);
            v
        }
    }
    impl Arguments for Native {
        type Arg = OsString;
        // verus-boundary 89bfd756f855875903b663be1f15ebcc84317c62f6bde71f4a81b7585547823d Compare an OS argument directly with the supplied UTF-8 flag using std equality.
        fn matches(arg: &Self::Arg, expected: &str) -> bool {
            arg == expected
        }
        // verus-boundary 7cb22f45d964870ecc0d3c077a1889baf84af09d34ab4d34208236d70cf1a636 Borrow the OS argument as UTF-8 via OsStr::to_str without lossy conversion.
        fn unicode(arg: &Self::Arg) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary 04ccee46efcd2f8099ac6dbf154808d6ab86f05f82883aed6c0410bab3fafde4 Use str::split_whitespace and the native BTreeSet to collect distinct borrowed words.
        fn roots(s: &str) -> Roots<'_> {
            s.split_whitespace().collect()
        }
        // verus-boundary 38a60aed32c1d41583ccac9f0c7577cd01289dd1d5b214ee2d3f84a4afdc14df Observe emptiness of the native set of borrowed roots.
        fn empty(roots: &Roots<'_>) -> bool {
            roots.is_empty()
        }
    }
    // verus-boundary 96d54880055bf7fb710c690cdf6caeabcc4be6c7914ca0396f2de8a5198a4d27 Forward the unchanged OS argument slice to the verified workspace implementation with native operations.
    pub(crate) fn workspace(args: &[OsString]) -> Result<Value> {
        super::workspace(&mut Native, args)
    }

    impl Console for Native {
        // verus-boundary 2fa45ab9dbf79d5db644ea31e97b8bb64407d06737974f16b17b1f9e415f7b43 Print the supplied JSON value on standard output followed by a newline.
        fn stdout(&mut self, v: Value) {
            println!("{v}");
        }
        // verus-boundary da9ff704872c6a8dc666e5a611494e4c4cce4108c22d0c07c4645d9f8b643a17 Print the supplied diagnostic prefix and original error on standard error followed by a newline.
        fn stderr(&mut self, prefix: &str, e: Self::Fault) {
            eprintln!("{prefix}{e}");
        }
    }
    // verus-boundary d222eda69b5245708980bee66ede6d6e01883876c85bb66a0c3f476e25b2f73d Pass the unchanged arguments to the verified CLI and convert its numeric status to std ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(super::run(&mut Native, args))
    }
    #[cfg(test)]
    mod tests {
        use super::super::workspace as request;
        use super::*;
        #[derive(Default)]
        struct Mock {
            calls: Vec<String>,
            paths: Vec<String>,
            fail: Option<&'static str>,
            texts: std::collections::VecDeque<&'static str>,
        }
        impl Checkout for Mock {
            type Fault = Box<dyn Error>;
            type Paths = std::vec::IntoIter<String>;
            fn list(&mut self, patterns: &[&str], links: bool) -> Result<Self::Paths> {
                self.calls
                    .push(format!("git {links} {}", patterns.join(" ")));
                if self.fail == Some("git") {
                    return Err("index unavailable".into());
                }
                Ok(std::mem::take(&mut self.paths).into_iter())
            }
        }
        #[test]
        fn inventory_limits_reg_to_scoped_requests_and_never_allows_links() {
            for (scoped, args) in [
                (false, "git false D5 Trureturing.lean :(glob)Meta/*"),
                (true, "git false D5 Trureturing.lean :(glob)Meta/* Reg"),
            ] {
                let mut s = Mock {
                    paths: vec!["D5/A.lean".into(), "Meta/B".into()],
                    ..Default::default()
                };
                let names = inventory(&mut s, scoped).unwrap().collect::<Vec<_>>();
                assert_eq!(names, ["D5/A.lean", "Meta/B"]);
                assert_eq!(s.calls, [args]);
            }
        }
        #[test]
        fn inventory_keeps_the_git_error_without_a_second_request() {
            let mut s = Mock {
                fail: Some("git"),
                ..Default::default()
            };
            assert_eq!(
                inventory(&mut s, true).unwrap_err().to_string(),
                "index unavailable"
            );
            assert_eq!(s.calls, ["git false D5 Trureturing.lean :(glob)Meta/* Reg"]);
        }
        impl Spelling for Mock {
            fn starts(s: &str, p: &str) -> bool {
                Native::starts(s, p)
            }
            fn ends(s: &str, p: &str) -> bool {
                Native::ends(s, p)
            }
            fn upper(s: &str) -> String {
                Native::upper(s)
            }
            fn remember(names: &mut Names, n: String) -> bool {
                Native::remember(names, n)
            }
            fn reject(path: &str) -> Self::Fault {
                Native::reject(path)
            }
        }
        #[test]
        fn unsafe_type_and_case_collisions_fail_even_for_unselected_paths() {
            let mut seen = Names::new();
            let err =
                admit::<Mock>(&mut seen, false, "D5/a.txt", "D5", "a.txt", false).unwrap_err();
            assert_eq!(
                err.to_string(),
                "unsafe or duplicate workspace path: D5/a.txt"
            );
            assert!(seen.is_empty());
            assert_eq!(
                admit::<Mock>(&mut seen, true, "D5/straße.txt", "D5", "straße.txt", false).unwrap(),
                (false, false)
            );
            let err = admit::<Mock>(
                &mut seen,
                true,
                "D5/STRASSE.txt",
                "D5",
                "STRASSE.txt",
                false,
            )
            .unwrap_err();
            assert_eq!(
                err.to_string(),
                "unsafe or duplicate workspace path: D5/STRASSE.txt"
            );
            assert_eq!(seen, Names::from(["D5/STRASSE.TXT".into()]));
        }
        #[test]
        fn managed_and_scoped_sources_are_distinct_from_exact_meta_policy_reads() {
            for (path, scoped, take, policy) in [
                ("Trureturing.lean", false, true, false),
                ("D5/A.lean", false, true, false),
                ("D5/B.LEAN", true, false, false),
                ("Reg/X.lean", false, false, false),
                ("Reg/X.lean", true, true, false),
                ("RegX/Y.lean", true, false, false),
                ("Meta/FILEMAP.X.toml", false, false, true),
                ("Meta/FILEMAP.toml", true, false, true),
                ("Meta/Sub/FILEMAP.X.toml", true, false, false),
                ("Meta/filemap.X.toml", true, false, false),
                ("Meta/FILEMAP.X.TOML", false, false, false),
            ] {
                let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
                assert_eq!(
                    admit::<Mock>(&mut Names::new(), true, path, dir, name, scoped).unwrap(),
                    (take, policy),
                    "{path}"
                );
            }
        }
        impl Directories for Mock {
            type Handle = usize;
            type Code = Errno;
            fn separate(p: &str) -> Option<(&str, &str)> {
                Native::separate(p)
            }
            fn lookup(&mut self, root: &usize, p: &str) -> Result<Option<usize>> {
                self.calls.push(format!("dir {root} {p}"));
                match p {
                    "absent" => Ok(None),
                    "broken" => Err("dir failed".into()),
                    _ => Ok(Some(*root + 1)),
                }
            }
            fn regular(&mut self, d: &usize, n: &str) -> std::result::Result<bool, Errno> {
                self.calls.push(format!("stat {d} {n}"));
                match n {
                    "gone" => Err(Errno::NOENT),
                    "denied" => Err(Errno::ACCESS),
                    "link" => Ok(false),
                    _ => Ok(true),
                }
            }
            fn missing(code: &Errno) -> bool {
                Native::missing(code)
            }
            fn errno(code: Errno) -> Self::Fault {
                Native::errno(code)
            }
        }
        #[test]
        fn cache_reuses_only_consecutive_identical_prefixes_including_absence() {
            let mut s = Mock::default();
            let mut cache = None;
            for p in ["a", "a", "A", "absent", "absent", "a"] {
                refresh(&mut s, &3, p, &mut cache).unwrap();
                assert_eq!(
                    cache,
                    Some((p.into(), if p == "absent" { None } else { Some(4) }))
                );
            }
            assert_eq!(s.calls, ["dir 3 a", "dir 3 A", "dir 3 absent", "dir 3 a"]);
            assert_eq!(
                refresh(&mut s, &3, "broken", &mut cache)
                    .unwrap_err()
                    .to_string(),
                "dir failed"
            );
            assert_eq!(cache, Some(("a".into(), Some(4))));
            assert_eq!(split::<Mock>("a/b/c"), ("a/b", "c"));
            assert_eq!(split::<Mock>("Trureturing.lean"), ("", "Trureturing.lean"));
        }
        #[test]
        fn inspect_distinguishes_disappeared_irregular_and_inaccessible_paths() {
            let mut s = Mock::default();
            assert_eq!(inspect(&mut s, &2, "gone").unwrap(), None);
            assert_eq!(inspect(&mut s, &2, "link").unwrap(), Some(false));
            assert_eq!(inspect(&mut s, &2, "item").unwrap(), Some(true));
            assert_eq!(
                inspect(&mut s, &2, "denied")
                    .unwrap_err()
                    .downcast_ref::<Errno>(),
                Some(&Errno::ACCESS)
            );
            assert_eq!(
                s.calls,
                ["stat 2 gone", "stat 2 link", "stat 2 item", "stat 2 denied"]
            );
        }
        impl Reader for Mock {
            fn error(msg: &'static str) -> Self::Fault {
                Native::error(msg)
            }
            fn open(&mut self, d: &usize, n: &str) -> Result<usize> {
                self.calls.push(format!("open {d} {n}"));
                if self.fail == Some("open") {
                    Err(Errno::NOENT.into())
                } else {
                    Ok(*d + 1)
                }
            }
            fn is_file(&mut self, h: &usize) -> Result<bool> {
                self.calls.push(format!("metadata {h}"));
                if self.fail == Some("metadata") {
                    Err("metadata failed".into())
                } else {
                    Ok(self.fail != Some("changed"))
                }
            }
            fn text(&mut self, h: usize) -> Result<String> {
                self.calls.push(format!("read {h}"));
                if self.fail == Some("read") {
                    Err("read failed".into())
                } else {
                    Ok(self.texts.pop_front().unwrap_or("text\r\n").into())
                }
            }
        }
        #[test]
        fn meta_policy_is_read_but_never_stored_and_ignored_files_are_not_opened() {
            let mut s = Mock::default();
            assert_eq!(
                selected_text(&mut s, &3, "other", false, false).unwrap(),
                None
            );
            assert!(s.calls.is_empty());
            assert_eq!(
                selected_text(&mut s, &3, "FILEMAP.x.toml", false, true).unwrap(),
                None
            );
            assert_eq!(s.calls, ["open 3 FILEMAP.x.toml", "metadata 4", "read 4"]);
            assert_eq!(
                selected_text(&mut s, &3, "A.lean", true, false)
                    .unwrap()
                    .as_deref(),
                Some("text\r\n")
            );
        }
        #[test]
        fn policy_and_source_share_first_open_metadata_and_read_failures() {
            for (stage, count, msg) in [
                ("open", 1, ""),
                ("metadata", 2, "metadata failed"),
                ("changed", 2, "invalid workspace source"),
                ("read", 3, "read failed"),
            ] {
                for take in [true, false] {
                    let mut s = Mock {
                        fail: Some(stage),
                        ..Default::default()
                    };
                    let e = selected_text(&mut s, &0, "path", take, !take).unwrap_err();
                    if stage == "open" {
                        assert_eq!(e.downcast_ref::<Errno>(), Some(&Errno::NOENT))
                    } else {
                        assert_eq!(e.to_string(), msg);
                    }
                    assert_eq!(s.calls, ["open 0 path", "metadata 1", "read 1"][..count]);
                }
            }
        }
        impl Workspace for Mock {
            fn root(&mut self) -> Result<usize> {
                self.calls.push("root".into());
                if self.fail == Some("root") {
                    return Err("root failed".into());
                }
                Ok(0)
            }
            fn next(it: &mut Self::Paths) -> Option<String> {
                it.next()
            }
            fn store(files: &mut Sources, p: String, text: String) {
                Native::store(files, p, text)
            }
        }
        fn checkout(paths: &[&str]) -> Mock {
            Mock {
                paths: paths.iter().map(|s| s.to_string()).collect(),
                ..Default::default()
            }
        }
        #[test]
        fn capture_retains_only_selected_text_and_reads_meta_in_inventory_order() {
            let mut s = checkout(&[
                "D5/A.lean",
                "D5/B.txt",
                "D5/gone",
                "Meta/FILEMAP.a.toml",
                "Reg/X.lean",
                "absent/a",
                "absent/b",
            ]);
            assert_eq!(
                capture(&mut s, true).unwrap(),
                Sources::from([
                    ("D5/A.lean".into(), "text\r\n".into()),
                    ("Reg/X.lean".into(), "text\r\n".into())
                ])
            );
            assert_eq!(
                s.calls,
                [
                    "root",
                    "git false D5 Trureturing.lean :(glob)Meta/* Reg",
                    "dir 0 D5",
                    "stat 1 A.lean",
                    "open 1 A.lean",
                    "metadata 2",
                    "read 2",
                    "stat 1 B.txt",
                    "stat 1 gone",
                    "dir 0 Meta",
                    "stat 1 FILEMAP.a.toml",
                    "open 1 FILEMAP.a.toml",
                    "metadata 2",
                    "read 2",
                    "dir 0 Reg",
                    "stat 1 X.lean",
                    "open 1 X.lean",
                    "metadata 2",
                    "read 2",
                    "dir 0 absent"
                ]
            );
        }
        #[test]
        fn capture_opens_root_before_inventory_and_preserves_the_first_io_failure() {
            for (stage, n, msg) in [
                ("root", 1, "root failed"),
                ("git", 2, "index unavailable"),
                ("read", 7, "read failed"),
            ] {
                let mut s = checkout(&["Meta/FILEMAP.a.toml", "broken/A"]);
                s.fail = Some(stage);
                assert_eq!(capture(&mut s, false).unwrap_err().to_string(), msg);
                assert_eq!(s.calls.len(), n);
            }
        }
        #[test]
        fn capture_rejects_unselected_duplicates_and_nonfiles_before_later_errors() {
            for (names, error) in [
                (
                    &["D5/Unused", "D5/unused", "broken/Z"][..],
                    "unsafe or duplicate workspace path: D5/unused",
                ),
                (
                    &["Meta/link", "broken/Z"],
                    "unsafe or duplicate workspace path: Meta/link",
                ),
            ] {
                let mut s = checkout(names);
                assert_eq!(capture(&mut s, false).unwrap_err().to_string(), error);
                assert!(
                    !s.calls
                        .iter()
                        .any(|c| c.starts_with("open ") || c == "dir 0 broken")
                );
            }
        }
        impl Modules for Mock {
            fn keys(files: &Sources) -> Keys<'_> {
                Native::keys(files)
            }
            fn next_path<'a>(it: &mut Keys<'a>) -> Option<&'a String> {
                Native::next_path(it)
            }
            fn strip(p: &str) -> Option<&str> {
                Native::strip(p)
            }
            fn dotted(n: &str) -> String {
                Native::dotted(n)
            }
            fn bind<'a>(paths: &mut Index<'a>, key: String, p: &'a String) -> bool {
                Native::bind(paths, key, p)
            }
        }
        fn table(paths: &[&str]) -> Sources {
            paths
                .iter()
                .map(|p| (p.to_string(), String::new()))
                .collect()
        }
        #[test]
        fn module_index_borrows_original_paths_and_removes_only_the_last_suffix() {
            let files = table(&["D5/A/β.lean", "Reg/X.lean.lean", "Trureturing.lean"]);
            let paths = module_index::<Native>(&files).unwrap();
            for (key, path) in [
                ("D5.A.β", "D5/A/β.lean"),
                ("Reg.X.lean", "Reg/X.lean.lean"),
                ("Trureturing", "Trureturing.lean"),
            ] {
                assert!(std::ptr::eq(
                    paths[key],
                    files.get_key_value(path).unwrap().0
                ));
            }
        }
        #[test]
        fn module_index_reports_the_first_invalid_or_duplicate_name_in_path_order() {
            for (bad, error) in [
                ("Z.txt", "duplicate module"),
                ("A.LEAN", "invalid module path"),
            ] {
                let files = table(&["D5/A/B.lean", "D5/A.B.lean", bad]);
                assert_eq!(
                    module_index::<Native>(&files).unwrap_err().to_string(),
                    error
                );
            }
        }
        impl Target for Mock {
            fn targets<'a, 'b>(roots: &'b Roots<'a>) -> Targets<'a, 'b> {
                Native::targets(roots)
            }
            fn next_target<'a, 'b>(it: &mut Targets<'a, 'b>) -> Option<&'a str> {
                Native::next_target(it)
            }
            fn find<'a>(paths: &Index<'a>, n: &str) -> Option<&'a String> {
                Native::find(paths, n)
            }
            fn missing_target(name: &str) -> Self::Fault {
                Native::missing_target(name)
            }
            fn path(name: &str) -> String {
                Native::path(name)
            }
        }
        #[test]
        fn queue_checks_round_trip_spelling_before_later_missing_targets() {
            let files = table(&["D5/A.B.lean"]);
            let paths = module_index::<Mock>(&files).unwrap();
            let roots = Roots::from(["Z", "D5.A.B"]);
            assert_eq!(
                queue::<Mock>(&paths, &roots).unwrap_err().to_string(),
                "invalid target"
            );
            let roots = Roots::from(["D5.A.B", "A"]);
            assert_eq!(
                queue::<Mock>(&paths, &roots).unwrap_err().to_string(),
                "missing target A"
            );
        }
        #[test]
        fn queue_deduplicates_requested_roots_and_preserves_the_sorted_stack() {
            let files = table(&["D5/A.lean", "Reg/Mod.lean"]);
            let paths = module_index::<Mock>(&files).unwrap();
            let roots = Roots::from(["Reg.Mod", "D5.A", "Reg.Mod"]);
            assert_eq!(queue::<Mock>(&paths, &roots).unwrap(), ["D5.A", "Reg.Mod"]);
        }
        impl Edges for Mock {
            type Sorted = <Native as Edges>::Sorted;
            fn sorted(names: Names) -> Self::Sorted {
                Native::sorted(names)
            }
            fn next_dep(it: &mut Self::Sorted) -> Option<String> {
                Native::next_dep(it)
            }
            fn unresolved(dep: &str, name: &str) -> Self::Fault {
                Native::unresolved(dep, name)
            }
        }
        fn names(xs: &[&str]) -> Names {
            xs.iter().map(|s| s.to_string()).collect()
        }
        #[test]
        fn imports_ignore_unknown_external_names_but_explicit_references_must_resolve() {
            let paths = Index::new();
            let mut stack = vec![];
            for name in [
                "Mathlib",
                "D5",
                "Reg",
                "Trureturing.Other",
                "D50.A",
                "reg.B",
            ] {
                append::<Mock>(&paths, "Root", names(&[name]), false, &mut stack).unwrap();
                assert_eq!(
                    append::<Mock>(&paths, "Root", names(&[name]), true, &mut stack)
                        .unwrap_err()
                        .to_string(),
                    format!("missing dependency {name} of Root")
                );
            }
            for name in ["Trureturing", "D5.A", "Reg.B"] {
                assert_eq!(
                    append::<Mock>(&paths, "Root", names(&[name]), false, &mut stack)
                        .unwrap_err()
                        .to_string(),
                    format!("missing dependency {name} of Root")
                );
            }
            assert!(stack.is_empty());
        }
        #[test]
        fn ordered_edge_checks_append_only_present_names_until_the_first_failure() {
            let files = table(&["D5/A.lean", "D5/B.lean", "Reg/Y.lean"]);
            let paths = module_index::<Mock>(&files).unwrap();
            let mut stack = vec!["before".into()];
            let deps = names(&["Reg.Y", "Reg.X", "D5.C", "D5.B", "D5.A", "D5.B"]);
            let e = append::<Mock>(&paths, "Root", deps, false, &mut stack).unwrap_err();
            assert_eq!(e.to_string(), "missing dependency D5.C of Root");
            assert_eq!(stack, ["before", "D5.A", "D5.B"]);
            append::<Mock>(&paths, "Root", names(&["D5.A"]), true, &mut stack).unwrap();
            assert_eq!(stack, ["before", "D5.A", "D5.B", "D5.A"]);
        }
        impl Header for Mock {
            fn refs(text: &str, root: bool) -> Names {
                if root && text == "overlap" {
                    return names(&["D5.A", "Reg.X"]);
                }
                if text == "conflict" || text == "broken" {
                    return names(&["Absent"]);
                }
                names(&[])
            }
            fn imports(text: &str) -> Result<Vec<String>> {
                match text {
                    "cycle A" => Ok(vec!["D5.B".into(), "D5.C".into()]),
                    "cycle B" => Ok(vec!["D5.A".into()]),
                    "cycle C" => Ok(vec!["D5.B".into()]),
                    "fail B" => Ok(vec!["D5.MissingB".into()]),
                    "fail C" => Ok(vec!["D5.MissingC".into()]),
                    "broken" => Err("broken import".into()),
                    "conflict" => Ok(vec!["Reg.Missing".into()]),
                    "overlap" => Ok(vec!["D5.B".into(), "D5.A".into(), "D5.B".into()]),
                    _ => Ok(vec![]),
                }
            }
            fn distinct(names: Vec<String>) -> Names {
                Native::distinct(names)
            }
        }
        #[test]
        fn import_parse_and_owned_import_failures_precede_missing_references() {
            let paths = Index::new();
            for (text, msg) in [
                ("broken", "broken import"),
                ("conflict", "missing dependency Reg.Missing of Root"),
            ] {
                let mut stack = vec![];
                assert_eq!(
                    enqueue::<Mock>(&paths, "Root", text, true, &mut stack)
                        .unwrap_err()
                        .to_string(),
                    msg
                );
                assert!(stack.is_empty());
            }
        }
        #[test]
        fn sorted_imports_precede_references_and_shared_names_remain_on_both_lists() {
            let files = table(&["D5/A.lean", "D5/B.lean", "Reg/X.lean"]);
            let paths = module_index::<Mock>(&files).unwrap();
            let mut stack = vec![];
            enqueue::<Mock>(&paths, "Root", "overlap", true, &mut stack).unwrap();
            assert_eq!(stack, ["D5.A", "D5.B", "D5.A", "Reg.X"]);
            stack.clear();
            enqueue::<Mock>(&paths, "Root", "overlap", false, &mut stack).unwrap();
            assert_eq!(stack, ["D5.A", "D5.B"]);
        }
        impl Traverse for Mock {
            fn source<'a>(files: &'a Sources, paths: &Index<'_>, name: &String) -> &'a str {
                Native::source(files, paths, name)
            }
            fn root_name(roots: &Roots<'_>, name: &str) -> bool {
                Native::root_name(roots, name)
            }
        }
        fn walk(files: &Sources, requested: &[&str]) -> Result<Names> {
            let roots = requested.iter().copied().collect();
            let paths = module_index::<Mock>(files)?;
            let pending = queue::<Mock>(&paths, &roots)?;
            closure::<Mock>(files, &paths, &roots, pending)
        }
        #[test]
        fn closure_stops_cycles_and_deduplicates_a_shared_dependency() {
            let files = Sources::from([
                ("D5/A.lean".into(), "cycle A".into()),
                ("D5/B.lean".into(), "cycle B".into()),
                ("D5/C.lean".into(), "cycle C".into()),
                ("D5/Never.lean".into(), "broken".into()),
            ]);
            assert_eq!(
                walk(&files, &["D5.A"]).unwrap(),
                names(&["D5.A", "D5.B", "D5.C"])
            );
        }
        #[test]
        fn closure_uses_lifo_error_order_and_only_requested_names_are_roots() {
            let mut files = Sources::from([
                ("D5/A.lean".into(), "cycle A".into()),
                ("D5/B.lean".into(), "fail B".into()),
                ("D5/C.lean".into(), "fail C".into()),
            ]);
            for roots in [&["D5.A"][..], &["D5.B", "D5.C"]] {
                assert_eq!(
                    walk(&files, roots).unwrap_err().to_string(),
                    "missing dependency D5.MissingC of D5.C"
                );
            }
            files.insert("D5/B.lean".into(), "".into());
            files.insert("D5/C.lean".into(), "overlap".into());
            assert_eq!(
                walk(&files, &["D5.A"]).unwrap(),
                names(&["D5.A", "D5.B", "D5.C"])
            );
            assert_eq!(
                walk(&files, &["D5.A", "D5.C"]).unwrap_err().to_string(),
                "missing dependency Reg.X of D5.C"
            );
        }
        impl Filter for Mock {
            fn contains(seen: &Names, key: &String) -> bool {
                Native::contains(seen, key)
            }
            fn retain(files: &mut Sources, seen: &Names) {
                Native::retain(files, seen)
            }
        }
        #[test]
        fn scoped_retains_only_reachable_sources_and_preserves_original_bytes() {
            let mut s = checkout(&[
                "D5/A.lean",
                "D5/B.lean",
                "D5/C.lean",
                "D5/Never.lean",
                "Reg/Q.lean",
            ]);
            s.texts = vec!["cycle A", "cycle B", "cycle C", "broken", "unused"]
                .into_iter()
                .collect();
            let (files, seen) = scoped(&mut s, &Roots::from(["D5.A"])).unwrap();
            assert_eq!(
                files,
                Sources::from([
                    ("D5/A.lean".into(), "cycle A".into()),
                    ("D5/B.lean".into(), "cycle B".into()),
                    ("D5/C.lean".into(), "cycle C".into())
                ])
            );
            assert_eq!(seen, names(&["D5.A", "D5.B", "D5.C"]));
            assert_eq!(
                s.calls[1],
                "git false D5 Trureturing.lean :(glob)Meta/* Reg"
            );
            assert!(s.texts.is_empty());
        }
        #[test]
        fn scoped_capture_and_module_collisions_precede_target_and_import_errors() {
            for (paths, err) in [
                (
                    &["D5/A.B.lean", "D5/A/B.lean", "broken/Z"][..],
                    "dir failed",
                ),
                (&["D5/A.B.lean", "D5/A/B.lean"], "duplicate module"),
                (&["D5/A.lean"], "missing target Z"),
            ] {
                let mut s = checkout(paths);
                s.texts.push_back("broken");
                assert_eq!(
                    scoped(&mut s, &Roots::from(["D5.A", "Z"]))
                        .unwrap_err()
                        .to_string(),
                    err
                );
            }
        }
        impl Output for Mock {
            type Value = Value;
            fn parse(&mut self, files: Sources) -> Result<Value> {
                self.calls.push("parse".into());
                if self.fail == Some("parse") {
                    return Err("missing claim".into());
                }
                Ok(json!({"files":files}))
            }
            fn utf16(&mut self, seen: Names) -> Vec<String> {
                self.calls.push("sort".into());
                Native.utf16(seen)
            }
            fn assign(&mut self, v: Value, field: &str, modules: Vec<String>) -> Value {
                self.calls.push(format!("assign {field}"));
                Native.assign(v, field, modules)
            }
        }
        #[test]
        fn report_preserves_the_input_and_orders_modules_by_utf16_code_units() {
            let mut s = Mock::default();
            let files = Sources::from([("Reg/Q.lean".into(), "body\r\n".into())]);
            let seen = names(&["D5.\u{e000}", "D5.\u{10000}", "D5.AA", "D5.A", "D5.A"]);
            let out = report(&mut s, files, seen).unwrap();
            assert_eq!(
                out,
                json!({"files":{"Reg/Q.lean":"body\r\n"},"modules":["D5.A","D5.AA","D5.\u{10000}","D5.\u{e000}"]})
            );
            assert_eq!(s.calls, ["parse", "sort", "assign modules"]);
        }
        #[test]
        fn report_keeps_reader_errors_without_sorting_or_overwriting_any_field() {
            let mut s = Mock {
                fail: Some("parse"),
                ..Default::default()
            };
            assert_eq!(
                report(&mut s, table(&["D5/Root.lean"]), names(&["D5.Root"]))
                    .unwrap_err()
                    .to_string(),
                "missing claim"
            );
            assert_eq!(s.calls, ["parse"]);
        }
        impl Arguments for Mock {
            type Arg = OsString;
            fn matches(arg: &Self::Arg, expected: &str) -> bool {
                Native::matches(arg, expected)
            }
            fn unicode(arg: &Self::Arg) -> Option<&str> {
                Native::unicode(arg)
            }
            fn roots(s: &str) -> Roots<'_> {
                Native::roots(s)
            }
            fn empty(roots: &Roots<'_>) -> bool {
                Native::empty(roots)
            }
        }
        #[test]
        fn workspace_without_arguments_reads_unscoped_sources_without_a_modules_field() {
            let mut s = checkout(&["D5/A.lean", "Reg/Q.lean", "Trureturing.lean"]);
            s.texts = vec!["broken", "source"].into_iter().collect();
            let value = request(&mut s, &[]).unwrap();
            assert_eq!(
                value,
                json!({"files":{"D5/A.lean":"broken","Trureturing.lean":"source"}})
            );
            assert_eq!(s.calls[1], "git false D5 Trureturing.lean :(glob)Meta/*");
            assert_eq!(s.calls.last().unwrap(), "parse");
            assert!(!s.calls.iter().any(|c| c == "sort" || c == "open 1 Q.lean"));
        }
        #[test]
        fn workspace_checks_arity_flag_utf8_and_empty_targets_before_opening_root() {
            use std::os::unix::ffi::OsStringExt;
            let bad = OsString::from_vec(vec![0xff]);
            let usage = "usage: report-utility-workspace [--targets MODULES]";
            for (args, msg) in [
                (vec!["--targets".into()], usage),
                (vec!["--targets".into(), bad.clone(), "extra".into()], usage),
                (vec!["--Targets".into(), bad.clone()], usage),
                (vec![bad.clone(), "Z".into()], usage),
                (vec!["--targets".into(), bad], "invalid targets"),
                (
                    vec!["--targets".into(), "\t \u{2003}\n".into()],
                    "no targets",
                ),
            ] {
                let mut s = Mock {
                    fail: Some("root"),
                    ..Default::default()
                };
                assert_eq!(request(&mut s, &args).unwrap_err().to_string(), msg);
                assert!(s.calls.is_empty());
            }
        }
        #[test]
        fn workspace_scopes_distinct_words_and_never_falls_back_on_target_failure() {
            let mut s = checkout(&["D5/A.lean", "D5/B.lean", "D5/C.lean", "Reg/Q.lean"]);
            let value = request(
                &mut s,
                &["--targets".into(), " Reg.Q\u{2003}D5.A\nReg.Q ".into()],
            )
            .unwrap();
            assert_eq!(
                value,
                json!({"files":{"D5/A.lean":"text\r\n","Reg/Q.lean":"text\r\n"},"modules":["D5.A","Reg.Q"]})
            );
            assert_eq!(
                &s.calls[s.calls.len() - 3..],
                ["parse", "sort", "assign modules"]
            );
            let mut s = checkout(&["D5/A.lean"]);
            s.fail = Some("parse");
            assert_eq!(
                request(&mut s, &["--targets".into(), "Z B".into()])
                    .unwrap_err()
                    .to_string(),
                "missing target B"
            );
            assert_eq!(s.calls.iter().filter(|c| *c == "root").count(), 1);
            assert!(!s.calls.iter().any(|c| c == "parse"));
        }
        impl Console for Mock {
            fn stdout(&mut self, v: Value) {
                self.calls.push(format!("stdout {v}\n"));
            }
            fn stderr(&mut self, prefix: &str, e: Self::Fault) {
                self.calls.push(format!("stderr {prefix}{e}\n"));
            }
        }
        #[test]
        fn run_prints_one_workspace_line_for_each_successful_mode() {
            for (args, line) in [
                (
                    vec![],
                    "stdout {\"files\":{\"D5/A.lean\":\"text\\r\\n\"}}\n",
                ),
                (
                    vec!["--targets".into(), "D5.A".into()],
                    "stdout {\"files\":{\"D5/A.lean\":\"text\\r\\n\"},\"modules\":[\"D5.A\"]}\n",
                ),
            ] {
                let mut s = checkout(&["D5/A.lean"]);
                assert_eq!(super::super::run(&mut s, &args), 0);
                let output = s
                    .calls
                    .iter()
                    .filter(|line| line.starts_with("std"))
                    .map(String::as_str)
                    .collect::<Vec<_>>();
                assert_eq!(output, [line]);
                assert_eq!(s.calls.last().unwrap(), line);
            }
        }
        #[test]
        fn run_reports_the_first_failure_only_on_stderr_and_exits_one() {
            for (stage, args, msg) in [
                ("root", vec!["--targets".into(), " ".into()], "no targets"),
                ("git", vec![], "index unavailable"),
                (
                    "parse",
                    vec!["--targets".into(), "D5.A".into()],
                    "missing claim",
                ),
            ] {
                let mut s = checkout(&["D5/A.lean"]);
                s.fail = Some(stage);
                assert_eq!(super::super::run(&mut s, &args), 1);
                let line = format!("stderr utility workspace: {msg}\n");
                assert_eq!(s.calls.last(), Some(&line));
                assert_eq!(s.calls.iter().filter(|l| l.starts_with("std")).count(), 1);
            }
        }
    }
}
