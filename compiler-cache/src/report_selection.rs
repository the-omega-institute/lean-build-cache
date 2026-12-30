//! Expand the authored module inventory before requesting utility inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (optional || count > 0)
))]
fn registration(optional: bool, count: usize) -> bool {
    optional || count > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (lean && !duplicate)
))]
fn unique_module(lean: bool, duplicate: bool) -> bool {
    lean && !duplicate
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Item {
    pattern: String,
    optional: bool,
}
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Paths {
    include: Vec<Item>,
    exclude: Vec<String>,
}

#[cfg(verus_keep_ghost)]
verus! {
type Name=Seq<char>;
spec fn wanted(xs:Seq<Item>,p:Name)->bool{
    exists|j:int| 0<=j<xs.len() && !(#[trigger] xs[j]).optional && xs[j].pattern@==p
}
spec fn member(xs:Seq<String>,k:Name)->bool{
    exists|j:int| 0<=j<xs.len() && (#[trigger] xs[j])@==k
}
spec fn same(xs:Seq<String>,expected:Seq<&str>)->bool{
    xs.len()==expected.len() && forall|i:int| 0<=i<expected.len() ==> member(xs,(#[trigger] expected[i])@)
}
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==wanted(self.include@,path@)))]
    fn required(&self, path: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.include.len(),
                forall|j:int| 0<=j<i ==> (#[trigger] self.include@[j]).optional || self.include@[j].pattern@!=path@,
            decreases self.include.len()-i,
        ))]
        while i < self.include.len() {
            let item = &self.include[i];
            if !item.optional && item.pattern.as_str() == path {
                return true;
            }
            i += 1;
        }
        false
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==member(values@,k@)))]
fn contains(values: &[String], k: &str) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant j<=values.len(),forall|i:int|0<=i<j ==> (#[trigger] values@[i])@!=k@,
        decreases values.len()-j,
    ))]
    while j < values.len() {
        if values[j].as_str() == k {
            return true;
        }
        j += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==same(values@,expected@)))]
fn exact(values: &[String], expected: &[&str]) -> bool {
    if values.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=expected.len(),forall|j:int|0<=j<i ==> member(values@,(#[trigger] expected@[j])@),
        decreases expected.len()-i,
    ))]
    while i < expected.len() {
        if !contains(values, expected[i]) {
            return false;
        }
        i += 1;
    }
    true
}

use std::collections::BTreeSet;
type Found = BTreeSet<String>;
type Read<S, T> = std::result::Result<T, <S as Rules>::Error>;

#[cfg(verus_keep_ghost)]
verus! {
trait Rules:Sized{
    type Error;
    type Kind;
    spec fn invalid(p:Name)->Self::Error;
    spec fn unsafe_input(p:Name)->Self::Error;
    spec fn is_file(k:Self::Kind)->bool;
    fn matches(p:&str,x:&str)->(r:Read<Self,bool>) ensures r==match crate::report_glob::recognized(vstd::utf8::encode_utf8(p@),vstd::utf8::encode_utf8(x@)){
        Some(b)=>Ok(b),None=>Err(Self::invalid(p@)),
    };
    fn regular(k:&Self::Kind)->(r:bool) ensures r==Self::is_file(*k);
    fn reject(p:&str)->(e:Self::Error) ensures e==Self::unsafe_input(p@);
    fn insert(set:&mut Found,p:String) ensures final(set).deep_view()==old(set).deep_view().insert(p@);
}
spec fn matched<S:Rules>(p:Name,x:Name)->Read<S,bool>{
    match crate::report_glob::recognized(vstd::utf8::encode_utf8(p),vstd::utf8::encode_utf8(x)){
        Some(b)=>Ok(b),None=>Err(S::invalid(p)),
    }
}
spec fn checked<S:Rules>(inc:Seq<Item>,exc:Seq<String>)->Read<S,()>
    decreases inc.len()+exc.len()
{
    if inc.len()>0{
        match matched::<S>(inc[0].pattern@,""@){Err(e)=>Err(e),Ok(_)=>checked::<S>(inc.drop_first(),exc)}
    }else if exc.len()>0{
        match matched::<S>(exc[0]@,""@){Err(e)=>Err(e),Ok(_)=>checked::<S>(inc,exc.drop_first())}
    }else{Ok(())}
}
spec fn excluded_by<S:Rules>(ps:Seq<String>,name:Name)->Read<S,bool>
    decreases ps.len()
{
    if ps.len()==0{Ok(false)}else{
        match matched::<S>(ps[0]@,name){
            Ok(false)=>excluded_by::<S>(ps.drop_first(),name),
            r=>r,
        }
    }
}
spec fn added<S:Rules>(names:Set<Name>,path:Name,kind:S::Kind)->(Set<Name>,Read<S,()>){
    match matched::<S>(path,""@){
        Err(e)=>(names,Err(e)),
        Ok(_)=>if S::is_file(kind){(names.insert(path),Ok(()))}else{(names,Err(S::unsafe_input(path)))},
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Rules: Sized {
    type Error;
    type Kind;
    fn matches(p: &str, x: &str) -> Read<Self, bool>;
    fn regular(k: &Self::Kind) -> bool;
    fn reject(p: &str) -> Self::Error;
    fn insert(set: &mut Found, p: String);
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==checked::<S>(self.include@,self.exclude@)))]
    fn check<S: Rules>(&self) -> Read<S, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.include@.skip(0)==self.include@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.include.len(),checked::<S>(self.include@,self.exclude@)==checked::<S>(self.include@.skip(i as int),self.exclude@),
            decreases self.include.len()-i,
        ))]
        while i < self.include.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.include@.skip(i as int).drop_first()==self.include@.skip(i+1));}
            S::matches(self.include[i].pattern.as_str(), "")?;
            i += 1;
        }
        let mut j = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.include@.skip(i as int)==Seq::<Item>::empty());assert(self.exclude@.skip(0)==self.exclude@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant j<=self.exclude.len(),checked::<S>(self.include@,self.exclude@)==checked::<S>(Seq::empty(),self.exclude@.skip(j as int)),
            decreases self.exclude.len()-j,
        ))]
        while j < self.exclude.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.exclude@.skip(j as int).drop_first()==self.exclude@.skip(j+1));}
            S::matches(self.exclude[j].as_str(), "")?;
            j += 1;
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==excluded_by::<S>(self.exclude@,path@)))]
    fn excluded<S: Rules>(&self, path: &str) -> Read<S, bool> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.exclude@.skip(0)==self.exclude@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.exclude.len(),excluded_by::<S>(self.exclude@,path@)==excluded_by::<S>(self.exclude@.skip(i as int),path@),
            decreases self.exclude.len()-i,
        ))]
        while i < self.exclude.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.exclude@.skip(i as int).drop_first()==self.exclude@.skip(i+1));}
            if S::matches(self.exclude[i].as_str(), path)? {
                return Ok(true);
            }
            i += 1;
        }
        Ok(false)
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (final(found).deep_view(),r)==added::<S>(old(found).deep_view(),path@,kind),
))]
fn add<S: Rules>(found: &mut Found, path: String, kind: S::Kind) -> Read<S, ()> {
    S::matches(path.as_str(), "")?;
    if !S::regular(&kind) {
        return Err(S::reject(path.as_str()));
    }
    S::insert(found, path);
    Ok(())
}

// A lookup may race a removal. Only ENOENT from openat/statat means absence.
// A clone failure, including a clone error with the same code, is a hard error.
#[cfg(verus_keep_ghost)]
verus! {
trait Directory:Rules{
    type Handle;
    type Code;
    // Offset of the first slash in characters, or the length of an unsplit component.
    spec fn slash(p:Name)->nat;
    fn split(p:&str)->(r:Option<(&str,&str)>)
        ensures match r {
            Some((part,tail))=>Self::slash(p@)<p@.len() && part@==p@.take(Self::slash(p@) as int)
                && tail@==p@.skip(Self::slash(p@) as int+1) && !part@.contains('/') && p@[Self::slash(p@) as int]=='/',
            None=>Self::slash(p@)==p@.len() && !p@.contains('/'),
        };
    spec fn noent()->Self::Code;
    fn missing(code:&Self::Code)->(b:bool) ensures b==(*code==Self::noent());
    spec fn boxed(code:Self::Code)->Self::Error;
    fn errno(code:Self::Code)->(e:Self::Error) ensures e==Self::boxed(code);
    // Finite native enumeration across all nested cursors. Metadata and opening
    // a handle do not increase the remaining number of successful next calls.
    spec fn remaining(self)->nat;
    spec fn duplicate(self,root:Self::Handle)->(Self,Read<Self,Self::Handle>);
    fn copy_root(&mut self,root:&Self::Handle)->(r:Read<Self,Self::Handle>)
        ensures (*final(self),r)==old(self).duplicate(*root);
    spec fn opened(self,d:Self::Handle,n:Name)->(Self,Result<Self::Handle,Self::Code>);
    fn open_dir(&mut self,d:&Self::Handle,n:&str)->(r:Result<Self::Handle,Self::Code>)
        ensures (*final(self),r)==old(self).opened(*d,n@),final(self).remaining()<=old(self).remaining();
    spec fn observed(self,d:Self::Handle,n:Name)->(Self,Result<Self::Kind,Self::Code>);
    fn stat(&mut self,d:&Self::Handle,n:&str)->(r:Result<Self::Kind,Self::Code>)
        ensures (*final(self),r)==old(self).observed(*d,n@),final(self).remaining()<=old(self).remaining();
}
spec fn lookup<S:Directory,T>(r:Result<T,S::Code>)->Read<S,Option<T>>{
    match r{
        Ok(v)=>Ok(Some(v)),
        Err(e)=>if e==S::noent(){Ok(None)}else{Err(S::boxed(e))},
    }
}
spec fn descend<S:Directory>(s:S,d:S::Handle,p:Name)->(S,Read<S,Option<S::Handle>>)
    decreases p.len()
{
    if p.len()==0{(s,Ok(Some(d)))}
    else{
        let i=S::slash(p);
        let (part,tail)=if i<p.len(){(p.take(i as int),p.skip(i as int+1))}else{(p,Seq::empty())};
        if part.len()==0{descend::<S>(s,d,tail)}
        else{
            let (s,r)=s.opened(d,part);
            match lookup::<S,S::Handle>(r){
                Ok(Some(next))=>descend::<S>(s,next,tail),
                other=>(s,other),
            }
        }
    }
}
spec fn resolved<S:Directory>(s:S,root:S::Handle,p:Name)->(S,Read<S,Option<S::Handle>>){
    let (s,r)=s.duplicate(root);
    match r{Err(e)=>(s,Err(e)),Ok(d)=>descend::<S>(s,d,p)}
}
spec fn inspected<S:Directory>(s:S,d:S::Handle,n:Name)->(S,Read<S,Option<S::Kind>>){
    let (s,r)=s.observed(d,n);
    (s,lookup::<S,S::Kind>(r))
}
}
#[cfg(not(verus_keep_ghost))]
trait Directory: Rules {
    type Handle;
    type Code;
    fn split(p: &str) -> Option<(&str, &str)>;
    fn missing(code: &Self::Code) -> bool;
    fn errno(code: Self::Code) -> Self::Error;
    fn copy_root(&mut self, root: &Self::Handle) -> Result<Self::Handle, Self::Error>;
    fn open_dir(&mut self, d: &Self::Handle, n: &str) -> Result<Self::Handle, Self::Code>;
    fn stat(&mut self, d: &Self::Handle, n: &str) -> Result<Self::Kind, Self::Code>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==lookup::<S,T>(raw)))]
fn optional<S: Directory, T>(raw: Result<T, S::Code>) -> Read<S, Option<T>> {
    match raw {
        Ok(v) => Ok(Some(v)),
        Err(e) => {
            if S::missing(&e) {
                Ok(None)
            } else {
                Err(S::errno(e))
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==resolved::<S>(*old(s),*root,prefix@)))]
fn resolve<S: Directory>(s: &mut S, root: &S::Handle, prefix: &str) -> Read<S, Option<S::Handle>> {
    let mut dir = s.copy_root(root)?;
    let mut rest = prefix;
    #[cfg(verus_keep_ghost)]
    proof! {reveal_strlit("");vstd::assert_seqs_equal!(""@,Seq::<char>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ""@==Seq::<char>::empty(),resolved::<S>(*old(s),*root,prefix@)==descend::<S>(*s,dir,rest@),
        decreases rest@.len(),
    ))]
    while rest != "" {
        let (part, tail) = match S::split(rest) {
            Some(pair) => pair,
            None => (rest, ""),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if rest@.len()==0 {assert(rest@==Seq::<char>::empty());}
            if part@.len()==0 {assert(part@==Seq::<char>::empty());}
        }
        rest = tail;
        if part != "" {
            match optional::<S, S::Handle>(s.open_dir(&dir, part))? {
                None => return Ok(None),
                Some(next) => dir = next,
            }
        }
    }
    Ok(Some(dir))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==inspected::<S>(*old(s),*dir,name@),final(s).remaining()<=old(s).remaining()))]
fn inspect<S: Directory>(s: &mut S, dir: &S::Handle, name: &str) -> Read<S, Option<S::Kind>> {
    optional::<S, S::Kind>(s.stat(dir, name))
}

type Child<S> = Option<(<S as Directory>::Handle, String)>;

#[cfg(verus_keep_ghost)]
verus! {
trait Entry:Directory{
    spec fn directory(kind:Self::Kind)->bool;
    fn join(prefix:&str,name:&str)->(path:String) ensures path@==prefix@+"/"@+name@;
    fn is_dir(k:&Self::Kind)->(b:bool) ensures b==Self::directory(*k);
}
type Next<S>=Read<S,Option<(<S as Directory>::Handle,Name)>>;
type Step<S>=(S,Set<Name>,Next<S>);
spec fn child_view<S:Entry>(r:Read<S,Child<S>>)->Next<S>{
    match r{Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some((h,p)))=>Ok(Some((h,p@)))}
}
spec fn entry_path(prefix:Name,name:Name)->Name{
    if prefix==""@{name}else{prefix+"/"@+name}
}
spec fn candidate<S:Entry>(names:Set<Name>,path:Name,k:S::Kind,p:Name,exclude:Seq<String>)->(Set<Name>,Read<S,()>){
    match matched::<S>(p,path){
        Err(e)=>(names,Err(e)),
        Ok(false)=>(names,Ok(())),
        Ok(true)=>match excluded_by::<S>(exclude,path){
            Err(e)=>(names,Err(e)),
            Ok(true)=>(names,Ok(())),
            Ok(false)=>added::<S>(names,path,k),
        }
    }
}
spec fn visited<S:Entry>(s:S,d:S::Handle,name:Name,prefix:Name,p:Name,exc:Seq<String>,names:Set<Name>)->Step<S>{
    if name=="."@ || name==".."@{(s,names,Ok(None))}
    else{
        let path=entry_path(prefix,name);
        let (s,r)=inspected::<S>(s,d,name);
        match r{
            Err(e)=>(s,names,Err(e)),
            Ok(None)=>(s,names,Ok(None)),
            Ok(Some(k))=>if S::directory(k){
                match excluded_by::<S>(exc,path+"/"@){
                    Err(e)=>(s,names,Err(e)),
                    Ok(true)=>(s,names,Ok(None)),
                    Ok(false)=>{
                        let (s,r)=s.opened(d,name);
                        (s,names,match r{
                            Err(e)=>Err(S::boxed(e)),
                            Ok(child)=>Ok(Some((child,path))),
                        })
                    }
                }
            }else{
                let (names,r)=candidate::<S>(names,path,k,p,exc);
                (s,names,match r{Err(e)=>Err(e),Ok(())=>Ok(None)})
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Entry: Directory {
    fn join(prefix: &str, name: &str) -> String;
    fn is_dir(k: &Self::Kind) -> bool;
}

impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (final(found).deep_view(),r)==candidate::<S>(old(found).deep_view(),path@,kind,pattern@,self.exclude@)))]
    fn consider<S: Entry>(
        &self,
        found: &mut Found,
        path: String,
        kind: S::Kind,
        pattern: &str,
    ) -> Read<S, ()> {
        if S::matches(pattern, path.as_str())? && !self.excluded::<S>(path.as_str())? {
            add::<S>(found, path, kind)?;
        }
        Ok(())
    }
    // Unlike a missing stat entry, failure to open an observed child is fatal.
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(s),final(found).deep_view(),child_view::<S>(r))==visited::<S>(*old(s),*dir,name@,prefix@,pattern@,self.exclude@,old(found).deep_view()),
        final(s).remaining()<=old(s).remaining(),
    ))]
    fn visit<S: Entry>(
        &self,
        s: &mut S,
        dir: &S::Handle,
        name: &str,
        prefix: &str,
        pattern: &str,
        found: &mut Found,
    ) -> Read<S, Child<S>> {
        if name == "." || name == ".." {
            return Ok(None);
        }
        let path = if prefix == "" {
            name.to_owned()
        } else {
            S::join(prefix, name)
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(path@==entry_path(prefix@,name@));
        }
        let Some(kind) = inspect(s, dir, name)? else {
            return Ok(None);
        };
        if S::is_dir(&kind) {
            let nested = S::join(path.as_str(), "");
            #[cfg(verus_keep_ghost)]
            proof! {reveal_strlit(""); vstd::assert_seqs_equal!(nested@,path@+"/"@);}
            if !self.excluded::<S>(nested.as_str())? {
                let child = match s.open_dir(dir, name) {
                    Ok(d) => d,
                    Err(e) => return Err(S::errno(e)),
                };
                return Ok(Some((child, path)));
            }
        } else {
            self.consider::<S>(found, path, kind, pattern)?;
        }
        Ok(None)
    }
}

// The directory stream stays live across recursive calls. Its finite trace
// (including children) is a native premise, not an entry limit on the reader.
#[cfg(verus_keep_ghost)]
verus! {
trait Tree:Entry{
    type Cursor;
    type Row;
    spec fn listed(self,d:Self::Handle)->(Self,Read<Self,Self::Cursor>);
    fn list(&mut self,d:&Self::Handle)->(r:Read<Self,Self::Cursor>)
        ensures (*final(self),r)==old(self).listed(*d),final(self).remaining()<=old(self).remaining();
    spec fn advanced(self,it:Self::Cursor)->(Self,Self::Cursor,Read<Self,Option<Self::Row>>);
    fn advance(&mut self,it:&mut Self::Cursor)->(r:Read<Self,Option<Self::Row>>)
        ensures (*final(self),*final(it),r)==old(self).advanced(*old(it)),
            final(self).remaining()<=old(self).remaining(),
            r matches Ok(Some(_)) ==> final(self).remaining()<old(self).remaining();
    spec fn decoded(entry:Self::Row)->Read<Self,Name>;
    fn name(entry:&Self::Row)->(r:Read<Self,&str>)
        ensures Self::decoded(*entry)==match r{Ok(n)=>Ok(n@),Err(e)=>Err(e)};
}
type Scan<S>=(S,Set<Name>,Read<S,()>);
spec fn listed_entry<S:Tree>(s:S,dir:S::Handle,row:S::Row,prefix:Name,p:Name,exc:Seq<String>,names:Set<Name>)->Step<S>{
    match S::decoded(row){
        Err(e)=>(s,names,Err(e)),
        Ok(n)=>visited::<S>(s,dir,n,prefix,p,exc,names),
    }
}
// None rules out a non-decreasing observation trace. It is never a runtime result.
spec fn scan<S:Tree>(s:S,d:S::Handle,prefix:Name,p:Name,exc:Seq<String>,names:Set<Name>,cursor:Option<S::Cursor>)->Option<Scan<S>>
    decreases s.remaining(),if cursor.is_none(){1nat}else{0nat}
{
    match cursor{
        None=>{
            let (t,r)=s.listed(d);
            match r{
                Err(e)=>Some((t,names,Err(e))),
                Ok(it)=>if t.remaining()<=s.remaining(){scan::<S>(t,d,prefix,p,exc,names,Some(it))}else{None}
            }
        },
        Some(it)=>{
            let (t,next,r)=s.advanced(it);
            match r{
                Err(e)=>Some((t,names,Err(e))),
                Ok(None)=>Some((t,names,Ok(()))),
                Ok(Some(row))=>{
                    let (u,seen,choice)=listed_entry::<S>(t,d,row,prefix,p,exc,names);
                    let child=match choice{
                        Err(e)=>Some((u,seen,Err(e))),
                        Ok(None)=>Some((u,seen,Ok(()))),
                        Ok(Some((h,path)))=>if u.remaining()<s.remaining(){scan::<S>(u,h,path,p,exc,seen,None)}else{None},
                    };
                    match child{
                        Some((v,found,Ok(())))=>if v.remaining()<s.remaining(){scan::<S>(v,d,prefix,p,exc,found,Some(next))}else{None},
                        _=>child,
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Tree: Entry {
    type Cursor;
    type Row;
    fn list(&mut self, d: &Self::Handle) -> Read<Self, Self::Cursor>;
    fn advance(&mut self, it: &mut Self::Cursor) -> Read<Self, Option<Self::Row>>;
    fn name(entry: &Self::Row) -> Read<Self, &str>;
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        Some((*final(s),final(found).deep_view(),r))==scan::<S>(*old(s),*dir,prefix@,pattern@,self.exclude@,old(found).deep_view(),None),
        final(s).remaining()<=old(s).remaining(),
        decreases old(s).remaining(),
    ))]
    fn walk<S: Tree>(
        &self,
        s: &mut S,
        dir: &S::Handle,
        prefix: &str,
        pattern: &str,
        found: &mut Found,
    ) -> Read<S, ()> {
        let mut it = s.list(dir)?;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                s.remaining()<=old(s).remaining(),
                scan::<S>(*old(s),*dir,prefix@,pattern@,self.exclude@,old(found).deep_view(),None)
                    ==scan::<S>(*s,*dir,prefix@,pattern@,self.exclude@,found.deep_view(),Some(it)),
            decreases s.remaining(),
        ))]
        loop {
            let Some(row) = s.advance(&mut it)? else {
                return Ok(());
            };
            let name = S::name(&row)?;
            if let Some((next, path)) = self.visit(s, dir, name, prefix, pattern, found)? {
                self.walk(s, &next, path.as_str(), pattern, found)?;
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Pattern:Tree{
    spec fn literal(p:Name)->Option<Name>;
    fn first_star(p:&str)->(head:Option<&str>)
        ensures Self::literal(p@)==match head{Some(h)=>Some(h@),None=>None};
    spec fn last(p:Name)->Option<(Name,Name)>;
    fn separate(p:&str)->(r:Option<(&str,&str)>)
        ensures Self::last(p@)==match r{Some((d,n))=>Some((d@,n@)),None=>None};
}
spec fn split_path<S:Pattern>(p:Name)->(Name,Name){
    match S::last(p){Some(pair)=>pair,None=>(""@,p)}
}
spec fn from_literal<S:Pattern>(s:S,root:S::Handle,p:Name,exclude:Seq<String>)->Scan<S>{
    match excluded_by::<S>(exclude,p){
        Err(e)=>(s,Set::empty(),Err(e)),
        Ok(true)=>(s,Set::empty(),Ok(())),
        Ok(false)=>{
            let (prefix,name)=split_path::<S>(p);
            let (s,found)=resolved::<S>(s,root,prefix);
            match found{
                Err(e)=>(s,Set::empty(),Err(e)),
                Ok(None)=>(s,Set::empty(),Ok(())),
                Ok(Some(dir))=>{
                    let (s,r)=inspected::<S>(s,dir,name);
                    match r{
                        Err(e)=>(s,Set::empty(),Err(e)),
                        Ok(None)=>(s,Set::empty(),Ok(())),
                        Ok(Some(k))=>{
                            let (names,out)=added::<S>(Set::empty(),p,k);
                            (s,names,out)
                        }
                    }
                }
            }
        }
    }
}
spec fn searched<S:Pattern>(s:S,root:S::Handle,p:Name,exc:Seq<String>)->Option<Scan<S>>{
    match S::literal(p){
        None=>Some(from_literal::<S>(s,root,p,exc)),
        Some(head)=>{
            let prefix=split_path::<S>(head).0;
            let (s,r)=resolved::<S>(s,root,prefix);
            match r{
                Err(e)=>Some((s,Set::empty(),Err(e))),
                Ok(None)=>Some((s,Set::empty(),Ok(()))),
                Ok(Some(dir))=>scan::<S>(s,dir,prefix,p,exc,Set::empty(),None),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Pattern: Tree {
    fn first_star(p: &str) -> Option<&str>;
    fn separate(p: &str) -> Option<(&str, &str)>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (r.0@,r.1@)==split_path::<S>(p@)))]
fn split_path_at_end<S: Pattern>(p: &str) -> (&str, &str) {
    match S::separate(p) {
        Some(pair) => pair,
        None => ("", p),
    }
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>requires old(found).deep_view()==Set::<Name>::empty(),
        ensures Some((*final(s),final(found).deep_view(),r))==searched::<S>(*old(s),*root,pattern@,self.exclude@),
    ))]
    fn search<S: Pattern>(
        &self,
        s: &mut S,
        root: &S::Handle,
        pattern: &String,
        found: &mut Found,
    ) -> Read<S, ()> {
        if let Some(head) = S::first_star(pattern.as_str()) {
            let (prefix, _) = split_path_at_end::<S>(head);
            if let Some(dir) = resolve(s, root, prefix)? {
                self.walk(s, &dir, prefix, pattern.as_str(), found)?;
            }
        } else if !self.excluded::<S>(pattern.as_str())? {
            let (prefix, name) = split_path_at_end::<S>(pattern.as_str());
            if let Some(dir) = resolve(s, root, prefix)? {
                if let Some(kind) = inspect(s, &dir, name)? {
                    add::<S>(found, pattern.clone(), kind)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Inventory:Pattern{
    spec fn absent(pattern:Name)->Self::Error;
    fn unregistered(pattern:&str)->(e:Self::Error) ensures e==Self::absent(pattern@);
    fn count(names:&Found)->(n:usize) ensures n==names.deep_view().len(),(n>0)==(names.deep_view()!=Set::<Name>::empty());
    fn extend(names:&mut Found,more:Found) ensures final(names).deep_view()==old(names).deep_view().union(more.deep_view());
}
type InventoryResult<S>=(S,Read<S,Set<Name>>);
spec fn expanded<S:Inventory>(s:S,root:S::Handle,items:Seq<Item>,exc:Seq<String>,names:Set<Name>)->Option<InventoryResult<S>>
    decreases items.len()
{
    if items.len()==0{Some((s,Ok(names)))}
    else{
        let item=items[0];
        match searched::<S>(s,root,item.pattern@,exc){
            None=>None,
            Some((t,_,Err(e)))=>Some((t,Err(e))),
            Some((t,found,Ok(())))=>if !item.optional && found==Set::<Name>::empty(){
                Some((t,Err(S::absent(item.pattern@))))
            }else{expanded::<S>(t,root,items.drop_first(),exc,names.union(found))}
        }
    }
}
spec fn expansion<S:Inventory>(s:S,root:S::Handle,paths:Paths)->Option<InventoryResult<S>>{
    expanded::<S>(s,root,paths.include@,paths.exclude@,Set::empty())
}
spec fn inventory_view<S:Inventory>(r:Read<S,Found>)->Read<S,Set<Name>>{
    match r{Err(e)=>Err(e),Ok(names)=>Ok(names.deep_view())}
}
}
#[cfg(not(verus_keep_ghost))]
trait Inventory: Pattern {
    fn unregistered(pattern: &str) -> Self::Error;
    fn count(names: &Found) -> usize;
    fn extend(names: &mut Found, more: Found);
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        Some((*final(s),inventory_view::<S>(r)))==expansion::<S>(*old(s),*root,*self)
    ))]
    fn expand<S: Inventory>(&self, s: &mut S, root: &S::Handle) -> Read<S, Found> {
        let mut result = Found::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(result.deep_view(),Set::<Name>::empty());
        assert(self.include@.skip(0)==self.include@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.include.len(),expansion::<S>(*old(s),*root,*self)==expanded::<S>(*s,*root,self.include@.skip(i as int),self.exclude@,result.deep_view()),
            decreases self.include.len()-i,
        ))]
        while i < self.include.len() {
            let item = &self.include[i];
            let mut found = Found::new();
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.include@.skip(i as int).drop_first()==self.include@.skip(i+1));}
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_sets_equal!(found.deep_view(),Set::<Name>::empty());}
            self.search(s, root, &item.pattern, &mut found)?;
            if !registration(item.optional, S::count(&found)) {
                return Err(S::unregistered(item.pattern.as_str()));
            }
            S::extend(&mut result, found);
            i += 1;
        }
        Ok(result)
    }
}

const MANIFEST: &str = "lean-report-inputs.json";
const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(
    not(verus_keep_ghost),
    serde(deny_unknown_fields, rename_all = "kebab-case")
)]
struct Scopes {
    lean_report: Paths,
    scribe_content: Paths,
}
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Execution {
    toolchain: String,
    tools: Vec<String>,
    platform: Vec<String>,
    environment: Vec<String>,
}
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Manifest {
    schema_version: u64,
    report_modules: Paths,
    inspector_sources: Paths,
    config_inputs: Paths,
    producer_scopes: Scopes,
    #[cfg_attr(
        not(verus_keep_ghost),
        serde(default, deserialize_with = "runtime::present")
    )]
    dependency_sources: Option<Paths>,
    #[cfg_attr(
        not(verus_keep_ghost),
        serde(default, deserialize_with = "runtime::present")
    )]
    report_execution: Option<Execution>,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Declaration:Inventory{
    spec fn failure(msg:Name)->Self::Error;
    fn error(msg:&'static str)->(e:Self::Error) ensures e==Self::failure(msg@);
    spec fn rooted(self)->(Self,Read<Self,Self::Handle>);
    fn root(&mut self)->(r:Read<Self,Self::Handle>) ensures (*final(self),r)==old(self).rooted();
    spec fn declaration(self,d:Self::Handle,path:Name)->(Self,Read<Self,Self::Handle>);
    fn open_file(&mut self,d:&Self::Handle,path:&str)->(r:Read<Self,Self::Handle>)
        ensures (*final(self),r)==old(self).declaration(*d,path@);
    spec fn metadata(self,h:Self::Handle)->(Self,Read<Self,bool>);
    fn is_file_handle(&mut self,h:&Self::Handle)->(r:Read<Self,bool>) ensures (*final(self),r)==old(self).metadata(*h);
    spec fn parsed(self,h:Self::Handle)->(Self,Read<Self,Manifest>);
    fn decode(&mut self,h:Self::Handle)->(r:Read<Self,Manifest>) ensures (*final(self),r)==old(self).parsed(h);
}
spec fn loaded<S:Declaration>(s:S,root:S::Handle)->(S,Read<S,Option<Manifest>>){
    let (s,r)=inspected::<S>(s,root,MANIFEST@);
    match r{
        Err(e)=>(s,Err(e)),
        Ok(None)=>(s,Ok(None)),
        Ok(Some(kind))=>if !S::is_file(kind){(s,Err(S::failure("unsafe report declaration"@)))}
        else{
            let (s,r)=s.declaration(root,MANIFEST@);
            match r{
                Err(e)=>(s,Err(e)),
                Ok(h)=>{
                    let (s,r)=s.metadata(h);
                    match r{
                        Err(e)=>(s,Err(e)),
                        Ok(false)=>(s,Err(S::failure("invalid declaration file"@))),
                        Ok(true)=>{
                            let (s,r)=s.parsed(h);
                            (s,match r{Err(e)=>Err(e),Ok(m)=>Ok(Some(m))})
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Declaration: Inventory {
    fn error(msg: &'static str) -> Self::Error;
    fn root(&mut self) -> Read<Self, Self::Handle>;
    fn open_file(&mut self, d: &Self::Handle, path: &str) -> Read<Self, Self::Handle>;
    fn is_file_handle(&mut self, h: &Self::Handle) -> Read<Self, bool>;
    fn decode(&mut self, h: Self::Handle) -> Read<Self, Manifest>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==loaded::<S>(*old(s),*root)))]
fn load<S: Declaration>(s: &mut S, root: &S::Handle) -> Read<S, Option<Manifest>> {
    let Some(kind) = inspect(s, root, MANIFEST)? else {
        return Ok(None);
    };
    if !S::regular(&kind) {
        return Err(S::error("unsafe report declaration"));
    }
    let file = s.open_file(root, MANIFEST)?;
    if !s.is_file_handle(&file)? {
        return Err(S::error("invalid declaration file"));
    }
    Ok(Some(s.decode(file)?))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn path_check<S:Rules>(paths:Paths)->Read<S,()>{
    checked::<S>(paths.include@,paths.exclude@)
}
spec fn first_error<E>(a:Result<(),E>,b:Result<(),E>)->Result<(),E>{
    match a{Err(e)=>Err(e),Ok(())=>b}
}
spec fn validated<S:Declaration>(m:Manifest)->Read<S,()>{
    let report=m.producer_scopes.lean_report;
    if m.schema_version!=1 || !wanted(report.include@,MANIFEST@) || !wanted(report.include@,LOADER@){
        Err(S::failure("invalid report declaration or producer registrations"@))
    }else{
        let a=path_check::<S>(m.report_modules);
        let b=first_error(a,path_check::<S>(m.inspector_sources));
        let c=first_error(b,path_check::<S>(m.config_inputs));
        let d=first_error(c,path_check::<S>(report));
        let e=first_error(d,path_check::<S>(m.producer_scopes.scribe_content));
        match m.dependency_sources{Some(paths)=>first_error(e,path_check::<S>(paths)),None=>e}
    }
}
}
impl Manifest {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==validated::<S>(*self)))]
    fn validate<S: Declaration>(&self) -> Read<S, ()> {
        let report = &self.producer_scopes.lean_report;
        if self.schema_version != 1 || !report.required(MANIFEST) || !report.required(LOADER) {
            return Err(S::error(
                "invalid report declaration or producer registrations",
            ));
        }
        self.report_modules.check::<S>()?;
        self.inspector_sources.check::<S>()?;
        self.config_inputs.check::<S>()?;
        report.check::<S>()?;
        self.producer_scopes.scribe_content.check::<S>()?;
        if let Some(paths) = &self.dependency_sources {
            paths.check::<S>()?;
        }
        Ok(())
    }
}

const TOOLCHAIN: &str = "lean-toolchain";
const UNSUPPORTED: &str = "unsupported report execution contract";

#[cfg(verus_keep_ghost)]
verus! {
trait Config:Declaration{
    fn includes(paths:&Found,name:&str)->(r:bool) ensures r==paths.deep_view().contains(name@);
}
type Validation<S>=Option<(S,Read<S,()>)>;
spec fn supported(x:Execution)->bool{
    same(x.tools@,seq!["lake","lean"]) && same(x.platform@,seq!["system","machine"])
    && same(x.environment@,seq!["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"])
}
spec fn configured<S:Config>(s:S,root:S::Handle,m:Manifest,required:bool)->Validation<S>{
    match m.report_execution{
        None=>Some((s,if required{Err(S::failure("missing report execution contract"@))}else{Ok(())})),
        Some(x)=>if x.toolchain@!=TOOLCHAIN@ || !wanted(m.config_inputs.include@,TOOLCHAIN@){
            Some((s,Err(S::failure(UNSUPPORTED@))))
        }else{
            match expansion::<S>(s,root,m.config_inputs){
                None=>None,
                Some((t,Err(e)))=>Some((t,Err(e))),
                Some((t,Ok(paths)))=>Some((t,if paths.contains(TOOLCHAIN@) && supported(x){Ok(())}else{Err(S::failure(UNSUPPORTED@))})),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Config: Declaration {
    fn includes(paths: &Found, name: &str) -> bool;
}
impl Execution {
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==supported(*self)))]
    fn supported(&self) -> bool {
        exact(&self.tools, &["lake", "lean"])
            && exact(&self.platform, &["system", "machine"])
            && exact(
                &self.environment,
                &[
                    "LEAN_PATH",
                    "LEAN_SRC_PATH",
                    "LEAN_SYSROOT",
                    "ELAN_TOOLCHAIN",
                    "LEAN_OPTS",
                ],
            )
    }
}
impl Manifest {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures Some((*final(s),out))==configured::<S>(*old(s),*root,*self,required)))]
    fn configure<S: Config>(&self, s: &mut S, root: &S::Handle, required: bool) -> Read<S, ()> {
        if let Some(execution) = &self.report_execution {
            if execution.toolchain.as_str() != TOOLCHAIN
                || !self.config_inputs.required(TOOLCHAIN)
                || !S::includes(&self.config_inputs.expand(s, root)?, TOOLCHAIN)
                || !execution.supported()
            {
                return Err(S::error(UNSUPPORTED));
            }
        } else if required {
            return Err(S::error("missing report execution contract"));
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Inputs:Config{
    type Files;
    spec fn ordered(paths:Set<Name>)->Seq<Name>;
    spec fn rest(it:&Self::Files)->Seq<Name>;
    fn files(paths:Found)->(it:Self::Files)
        ensures Self::rest(&it)==Self::ordered(paths.deep_view()),Self::rest(&it).to_set()==paths.deep_view(),Self::rest(&it).no_duplicates();
    fn next(it:&mut Self::Files)->(out:Option<String>) ensures match out{
        None=>Self::rest(old(it)).len()==0,
        Some(path)=>Self::rest(old(it)).len()>0 && path@==Self::rest(old(it))[0] && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
    };
    fn strip(path:&str)->(stem:Option<&str>)
        ensures lean_stem(path@)==match stem{None=>None,Some(n)=>Some(n@)};
}
spec fn lean_stem(p:Name)->Option<Name>{
    let n=p.len()-".lean"@.len();
    if n>=0 && p.skip(n)==".lean"@{Some(p.take(n))}else{None}
}
spec fn sources<S:Inputs>(ps:Seq<Name>)->Read<S,()> decreases ps.len(){
    if ps.len()==0{Ok(())}
    else if lean_stem(ps[0]).is_none(){Err(S::failure("non-Lean dependency source"@))}
    else{sources::<S>(ps.drop_first())}
}
spec fn dependencies<S:Inputs>(s:S,root:S::Handle,m:Manifest)->Validation<S>{
    match m.dependency_sources{
        None=>Some((s,Ok(()))),
        Some(ps)=>match expansion::<S>(s,root,ps){
            None=>None,
            Some((t,Err(e)))=>Some((t,Err(e))),
            Some((t,Ok(names)))=>Some((t,sources::<S>(S::ordered(names)))),
        }
    }
}
spec fn inputs<S:Inputs>(s:S,root:S::Handle,m:Manifest,required:bool)->Validation<S>{
    if !required{Some((s,Ok(())))}
    else{match expansion::<S>(s,root,m.producer_scopes.lean_report){
        None=>None,
        Some((t,Err(e)))=>Some((t,Err(e))),
        Some((t,Ok(_)))=>match expansion::<S>(t,root,m.inspector_sources){
            None=>None,
            Some((u,Err(e)))=>Some((u,Err(e))),
            Some((u,Ok(_)))=>dependencies::<S>(u,root,m),
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Inputs: Config {
    type Files;
    fn files(paths: Found) -> Self::Files;
    fn next(it: &mut Self::Files) -> Option<String>;
    fn strip(path: &str) -> Option<&str>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==sources::<S>(S::ordered(paths.deep_view()))))]
fn check_dependencies<S: Inputs>(paths: Found) -> Read<S, ()> {
    let mut it = S::files(paths);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant sources::<S>(S::ordered(paths.deep_view()))==sources::<S>(S::rest(&it)),
        decreases S::rest(&it).len(),
    ))]
    loop {
        let Some(path) = S::next(&mut it) else {
            return Ok(());
        };
        if S::strip(path.as_str()).is_none() {
            return Err(S::error("non-Lean dependency source"));
        }
    }
}
impl Manifest {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures Some((*final(s),r))==inputs::<S>(*old(s),*root,*self,required)))]
    fn inputs<S: Inputs>(&self, s: &mut S, root: &S::Handle, required: bool) -> Read<S, ()> {
        if required {
            self.producer_scopes.lean_report.expand(s, root)?;
            self.inspector_sources.expand(s, root)?;
            if let Some(paths) = &self.dependency_sources {
                check_dependencies::<S>(paths.expand(s, root)?)?;
            }
        }
        Ok(())
    }
}

use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::map::assert_maps_equal_internal;
type Modules = BTreeMap<String, String>;

#[cfg(verus_keep_ghost)]
verus! {
type Table=Map<Name,Name>;
spec fn dotted(p:Name)->Name{
    Seq::new(p.len(),|i:int| if p[i]=='/'{'.'}else{p[i]})
}
trait Index:Inputs{
    fn dots(stem:&str)->(name:String) ensures name@==dotted(stem@);
    fn known(modules:&Modules,name:&String)->(b:bool) ensures b==modules.deep_view().contains_key(name@);
    fn store(modules:&mut Modules,name:String,path:String)
        ensures final(modules).deep_view()==old(modules).deep_view().insert(name@,path@);
    spec fn conflict(path:Name)->Self::Error;
    fn invalid_module(path:&str)->(e:Self::Error) ensures e==Self::conflict(path@);
}
spec fn indexed<S:Index>(ps:Seq<Name>,table:Table)->Read<S,Table>
    decreases ps.len()
{
    if ps.len()==0{Ok(table)}
    else{
        let p=ps[0];
        match lean_stem(p){
            None=>Err(S::conflict(p)),
            Some(stem)=>if table.contains_key(dotted(stem)){Err(S::conflict(p))}
                else{indexed::<S>(ps.drop_first(),table.insert(dotted(stem),p))},
        }
    }
}
spec fn index_view<S:Index>(r:Read<S,Modules>)->Read<S,Table>{
    match r{Err(e)=>Err(e),Ok(m)=>Ok(m.deep_view())}
}
}
#[cfg(not(verus_keep_ghost))]
trait Index: Inputs {
    fn dots(stem: &str) -> String;
    fn known(modules: &Modules, name: &String) -> bool;
    fn store(modules: &mut Modules, name: String, path: String);
    fn invalid_module(path: &str) -> Self::Error;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures index_view::<S>(out)==indexed::<S>(S::ordered(paths.deep_view()),Map::empty())))]
fn index<S: Index>(paths: Found) -> Read<S, Modules> {
    let mut modules = Modules::new();
    let mut it = S::files(paths);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(modules);
        vstd::assert_maps_equal!(modules.deep_view(),Table::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant indexed::<S>(S::rest(&it),modules.deep_view())==indexed::<S>(S::ordered(paths.deep_view()),Map::empty()),
        decreases S::rest(&it).len(),
    ))]
    loop {
        let Some(path) = S::next(&mut it) else {
            return Ok(modules);
        };
        let stem = S::strip(path.as_str());
        let name = S::dots(match stem {
            Some(v) => v,
            None => "",
        });
        if !unique_module(stem.is_some(), S::known(&modules, &name)) {
            return Err(S::invalid_module(path.as_str()));
        }
        S::store(&mut modules, name, path);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Selection<S>=Option<(S,Read<S,Option<Table>>)>;
spec fn as_selection<S:Index>(r:Read<S,Option<Modules>>)->Read<S,Option<Table>>{
    match r{Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some(m))=>Ok(Some(m.deep_view()))}
}
spec fn projected<S:Index>(s:S,root:S::Handle,m:Manifest)->Selection<S>{
    match expansion::<S>(s,root,m.report_modules){
        None=>None,
        Some((t,Err(e)))=>Some((t,Err(e))),
        Some((t,Ok(paths)))=>Some((t,match indexed::<S>(S::ordered(paths),Map::empty()){
            Err(e)=>Err(e),Ok(rows)=>Ok(Some(rows))
        })),
    }
}
spec fn selected<S:Index>(s:S,root:S::Handle,m:Manifest,required:bool)->Selection<S>{
    match validated::<S>(m){
        Err(e)=>Some((s,Err(e))),
        Ok(())=>match configured::<S>(s,root,m,required){
            None=>None,
            Some((t,Err(e)))=>Some((t,Err(e))),
            Some((t,Ok(())))=>match inputs::<S>(t,root,m,required){
                None=>None,
                Some((u,Err(e)))=>Some((u,Err(e))),
                Some((u,Ok(())))=>projected::<S>(u,root,m),
            }
        }
    }
}
spec fn registration_result<S:Index>(s:S,required:bool)->Selection<S>{
    let (t,r)=s.rooted();
    match r{
        Err(e)=>Some((t,Err(e))),
        Ok(root)=>{
            let (u,r)=loaded::<S>(t,root);
            match r{
                Err(e)=>Some((u,Err(e))),
                Ok(None)=>Some((u,Ok(None))),
                Ok(Some(m))=>selected::<S>(u,root,m,required),
            }
        }
    }
}
spec fn execution_result<S:Index>(s:S)->Validation<S>{
    match registration_result::<S>(s,true){
        None=>None,
        Some((t,r))=>Some((t,match r{
            Err(e)=>Err(e),
            Ok(None)=>Err(S::failure("missing report registration"@)),
            Ok(Some(_))=>Ok(()),
        }))
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    Some((*final(s),as_selection::<S>(r)))==registration_result::<S>(*old(s),require_execution)
))]
fn registered<S: Index>(s: &mut S, require_execution: bool) -> Read<S, Option<Modules>> {
    let root = s.root()?;
    let Some(data) = load(s, &root)? else {
        return Ok(None);
    };
    data.validate::<S>()?;
    data.configure(s, &root, require_execution)?;
    data.inputs(s, &root, require_execution)?;
    Ok(Some(index::<S>(data.report_modules.expand(s, &root)?)?))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures Some((*final(s),as_selection::<S>(r)))==registration_result::<S>(*old(s),false)))]
fn read_modules<S: Index>(s: &mut S) -> Read<S, Option<Modules>> {
    registered(s, false)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures Some((*final(s),r))==execution_result::<S>(*old(s))))]
fn require<S: Index>(s: &mut S) -> Read<S, ()> {
    match registered(s, true)? {
        None => Err(S::error("missing report registration")),
        Some(_) => Ok(()),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Output:Index{
    type Status;
    spec fn encoded(self,modules:Option<Table>)->(Self,Read<Self,Seq<u8>>);
    fn encode(&mut self,modules:&Option<Modules>)->(r:Read<Self,Vec<u8>>)
        ensures old(self).encoded(match *modules{None=>None,Some(m)=>Some(m.deep_view())})
            ==(*final(self),match r{Err(e)=>Err(e),Ok(bytes)=>Ok(bytes@)});
    spec fn written(self,bytes:Seq<u8>)->(Self,Read<Self,()>);
    fn write(&mut self,bytes:&[u8])->(r:Read<Self,()>) ensures (*final(self),r)==old(self).written(bytes@);
    spec fn reported(self,prefix:Name,e:Self::Error)->Self;
    fn report(&mut self,prefix:&str,e:Self::Error) ensures *final(self)==old(self).reported(prefix@,e);
    spec fn code(ok:bool)->Self::Status;
    fn success()->(r:Self::Status) ensures r==Self::code(true);
    fn failure_code()->(r:Self::Status) ensures r==Self::code(false);
}
spec fn emitted<S:Output>(s:S)->Validation<S>{
    match registration_result::<S>(s,false){
        None=>None,
        Some((s,Err(e)))=>Some((s,Err(e))),
        Some((s,Ok(m)))=>{
            let (s,r)=s.encoded(m);
            match r{Err(e)=>Some((s,Err(e))),Ok(bytes)=>Some(s.written(bytes))}
        }
    }
}
spec fn exit<S:Output>(s:S)->Option<(S,S::Status)>{
    match emitted::<S>(s){
        None=>None,
        Some((t,Err(e)))=>Some((t.reported("report selection: "@,e),S::code(false))),
        Some((t,Ok(())))=>Some((t,S::code(true))),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Output: Index {
    type Status;
    fn encode(&mut self, modules: &Option<Modules>) -> Read<Self, Vec<u8>>;
    fn write(&mut self, bytes: &[u8]) -> Read<Self, ()>;
    fn report(&mut self, prefix: &str, e: Self::Error);
    fn success() -> Self::Status;
    fn failure_code() -> Self::Status;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures Some((*final(s),r))==emitted::<S>(*old(s))))]
fn emit<S: Output>(s: &mut S) -> Read<S, ()> {
    let bytes = {
        let modules = read_modules(s)?;
        s.encode(&modules)?
    };
    s.write(&bytes)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures Some((*final(s),r))==exit::<S>(*old(s))))]
fn execute<S: Output>(s: &mut S) -> S::Status {
    match emit(s) {
        Ok(()) => S::success(),
        Err(e) => {
            s.report("report selection: ", e);
            S::failure_code()
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::report_glob::matches_glob;
    use rustix::{
        fs::{self, AtFlags, Dir, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde::{Deserialize, Deserializer};
    use std::{error::Error, fs::File, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::CLOEXEC);

    // Optional fields may be omitted, but explicit null is not a declaration.
    // verus-boundary 57685431b1405cf5bdc4693e614f5c11f834a6710ad07a67d72068e53ea6e768 Decode the declared field directly as T through serde before wrapping in Some, retaining the original null and type errors.
    pub(super) fn present<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
        d: D,
    ) -> std::result::Result<Option<T>, D::Error> {
        T::deserialize(d).map(Some)
    }
    // verus-boundary f1c89bbac0d7def722dc79bbdae5da49ba491f963a5030d1dae610809b6cfe6f Preserve the public root-relative lookup used by the workspace inventory and report expansion.
    pub(crate) fn directory(root: &File, prefix: &str) -> Result<Option<File>> {
        resolve(&mut Native, root, prefix)
    }
    impl Directory for Native {
        type Handle = File;
        type Code = Errno;
        // verus-boundary 6ebc4002308650e73174c22163cb582a12fbdb9d136a7fd7d87a175f49ad1ee3 Split once at the first ASCII slash without normalizing, allocating or decoding again.
        fn split(p: &str) -> Option<(&str, &str)> {
            p.split_once('/')
        }
        // verus-boundary 86112c0b8d15bbdc3f6132818f9cce94c6c83fae91b9396e6b6ee7789a345449 Read the native rustix ENOENT discriminant.
        fn missing(code: &Errno) -> bool {
            *code == Errno::NOENT
        }
        // verus-boundary ccdd98ed8eca9baabeb17d2011916b30c936f7d21a2d4d8769c38a84fec6e3a5 Preserve the original boxed errno and native diagnostic.
        fn errno(code: Errno) -> Self::Error {
            code.into()
        }
        // verus-boundary 5dc98f8243f9f5fe9ea5a1cbbbc7ad1c3c193a4077aad305050c0060a2fbacdc Duplicate the input descriptor with the original IO error conversion.
        fn copy_root(&mut self, root: &File) -> Result<File> {
            Ok(root.try_clone()?)
        }
        // verus-boundary 87fd64ad9129506c555a93e753269666c23981cec4026899498de476b8acc400 Open one relative directory component with DIRECTORY, NOFOLLOW and CLOEXEC.
        fn open_dir(&mut self, d: &File, n: &str) -> std::result::Result<File, Errno> {
            fs::openat(d, n, DIRECTORY, Mode::empty()).map(File::from)
        }
        // verus-boundary 3a43228e04b30af1172bfd7313138cc212f8e385e4b214f9c68206a2f81c7db9 Read the directory entry mode without following links, preserving errno.
        fn stat(&mut self, d: &File, n: &str) -> std::result::Result<FileType, Errno> {
            fs::statat(d, n, AtFlags::SYMLINK_NOFOLLOW)
                .map(|st| FileType::from_raw_mode(st.st_mode))
        }
    }

    struct Native;
    impl Rules for Native {
        type Error = Box<dyn Error>;
        type Kind = FileType;
        // verus-boundary a89e458e812c9872060e79387aff98f928321e1ffd5e3a7b77517923c0f6761d Forward native string slices to the shared verified report glob reader, retaining its quoted diagnostic.
        fn matches(p: &str, x: &str) -> Result<bool> {
            matches_glob(p, x)
        }
        // verus-boundary 6191ebd8afedf472b44c63d67d09ec98c83863401067e5bd9447b85346970a9e Compare the observed rustix file type to its regular-file discriminant.
        fn regular(k: &FileType) -> bool {
            *k == FileType::RegularFile
        }
        // verus-boundary 56e96679045c876cade291fda65d773cf4753c3134d6b1e9c3d088c939e3d525 Format the original registered input diagnostic.
        fn reject(p: &str) -> Self::Error {
            format!("unsafe registered input {p}").into()
        }
        // verus-boundary df18301cd005c2d2a050049ce3e5e1f338f4fe633f38063518482f0ab0d9364f Insert the owned path in the native ordered set.
        fn insert(set: &mut Found, p: String) {
            set.insert(p);
        }
    }

    impl Entry for Native {
        // verus-boundary 992b8f8034fef3ed9801a3a69920114ac50a863e2713a266b90320e45009235c Compare the observed no-follow file type with the rustix directory discriminant.
        fn is_dir(k: &FileType) -> bool {
            *k == FileType::Directory
        }
        // verus-boundary fc00495e718d0250ea536db7117a4ecacaaf142efbd74309803f4dca280e9bce Format the relative path with the original slash, including the trailing directory marker.
        fn join(prefix: &str, name: &str) -> String {
            format!("{prefix}/{name}")
        }
    }

    impl Tree for Native {
        type Cursor = Dir;
        type Row = fs::DirEntry;
        // verus-boundary 99c90dd0b4e66b10905bd89623f3e81667bb2031c1d6e899ca197b4b02e98dfd Start the original rustix stream on the borrowed directory descriptor.
        fn list(&mut self, d: &File) -> Result<Dir> {
            Ok(Dir::read_from(d)?)
        }
        // verus-boundary 9452596d5418b3ea95cec1f9d5f9a2d973a8a91710ee681abf2aa7c242da3b5d Consume a single rustix directory entry with its own errno, without buffering later entries.
        fn advance(&mut self, it: &mut Dir) -> Result<Option<Self::Row>> {
            Ok(it.next().transpose()?)
        }
        // verus-boundary 86c7e041dd2c2bc41a5ea5ec29497c50a438ae3eae48941e286dbd2df9e84995 Borrow the native directory entry name, preserving UTF-8 decoding errors.
        fn name(entry: &Self::Row) -> Result<&str> {
            Ok(entry.file_name().to_str()?)
        }
    }
    impl Pattern for Native {
        // verus-boundary 356299170cc082288e31211088986d3dcf0992367cd4ac35f3f82b1fe37d3439 Borrow the literal prefix preceding the first asterisk in the authored pattern.
        fn first_star(p: &str) -> Option<&str> {
            p.split_once('*').map(|(head, _)| head)
        }
        // verus-boundary 1f59c028abe00d86a8b19e61ff7de6e8e7775c7f74ada51ba1f44ee8c9fd2d8e Split the final slash once without trimming or normalizing either side.
        fn separate(p: &str) -> Option<(&str, &str)> {
            p.rsplit_once('/')
        }
    }
    impl Index for Native {
        // verus-boundary 2bfdca4491fcfa208745b0896ee27ac2045ba0834088a6f6e5fe2dcedce169eb Replace each slash in the stripped stem with one dot, preserving the other characters.
        fn dots(stem: &str) -> String {
            stem.replace('/', ".")
        }
        // verus-boundary 86a4e698ea677c9203c9c118a43a8b730e705911fcbe73dc9eae87c968d113fe Query the exact native BTreeMap key without case folding.
        fn known(modules: &Modules, name: &String) -> bool {
            modules.contains_key(name)
        }
        // verus-boundary de80f862c1b47e2ccf97db44cb9c74b757d835468505066c9ecfb8c23e46cb5b Transfer ownership of the name and original path into the ordered map.
        fn store(modules: &mut Modules, name: String, path: String) {
            modules.insert(name, path);
        }
        // verus-boundary f5222d1f318882de2f412688907097d572a44c5083cda5e16d52f55c591fdb2c Preserve the failing path in the original module diagnostic.
        fn invalid_module(path: &str) -> Self::Error {
            format!("invalid or duplicate Lean module {path}").into()
        }
    }
    impl Inputs for Native {
        type Files = std::collections::btree_set::IntoIter<String>;
        // verus-boundary 8263bc5bfca2a2d620c897c682147989e746a3decfb46bd9f07d24d29fffae7d Transfer the ordered paths directly to the standard set iterator in ascending string order.
        fn files(paths: Found) -> Self::Files {
            paths.into_iter()
        }
        // verus-boundary b1fb520b483f24fe422074011308cf50d3d544a1fcfc0ddfb9308011d025a1de Consume the next ordered string from this iterator.
        fn next(it: &mut Self::Files) -> Option<String> {
            it.next()
        }
        // verus-boundary b90a09dcee4fffa6e250e9b309dce9c5f87766278ebaa3ade55dcd69212b26b5 Borrow the stem after removing one exact case-sensitive Lean suffix.
        fn strip(path: &str) -> Option<&str> {
            path.strip_suffix(".lean")
        }
    }
    impl Config for Native {
        // verus-boundary 08f8b037bb42238960ecd9300c05002e4b248da4093280bc4b95ec6c53b8fecc Look up an exact borrowed string in the expanded native set.
        fn includes(paths: &Found, name: &str) -> bool {
            paths.contains(name)
        }
    }
    impl Declaration for Native {
        // verus-boundary 9bda894caad0949409d67ff16ddfe2f3692bca032e31145b9290d2f5b1b9abbf Convert the original static diagnostic to the native boxed error.
        fn error(msg: &'static str) -> Self::Error {
            msg.into()
        }
        // verus-boundary 121c600f064399aa286b27550666fb7643815d9613165bb2a6fc5d524a330bf6 Retain the existing current working directory open.
        fn root(&mut self) -> Result<File> {
            Ok(File::open(".")?)
        }
        // verus-boundary fc573e937e043712757f6d113815239f06a59741ec141ad0ab8b9daf7b69d09d Open the declaration relative to the root with the original no-follow nonblocking flags.
        fn open_file(&mut self, d: &File, path: &str) -> Result<File> {
            Ok(File::from(fs::openat(
                d,
                path,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )?))
        }
        // verus-boundary 49e75c22db227715120d21839e7df20f9f85c020f443a5227bc4d8c087f4acfe Query the actual opened file descriptor independently of the earlier no-follow stat.
        fn is_file_handle(&mut self, h: &File) -> Result<bool> {
            Ok(h.metadata()?.is_file())
        }
        // verus-boundary fa286bfc87ec04b0c04229df3284da2bf4d1db97ff1e8e813d39214c1fbf90ad Decode the owned buffered file using the original strict serde schema and diagnostic.
        fn decode(&mut self, h: File) -> Result<Manifest> {
            Ok(serde_json::from_reader(std::io::BufReader::new(h))?)
        }
    }
    impl Inventory for Native {
        // verus-boundary 3386133e1b25723fa4538e20369266b5670c541fb8e81f4158df7b7c6b479249 Format the missing authored pattern in the original registration diagnostic.
        fn unregistered(pattern: &str) -> Self::Error {
            format!("missing required registration {pattern}").into()
        }
        // verus-boundary 545c0c51382bcc9dc2db5903ac140277e27c2221fa9feacbb532b2d8ac80ac2e Read the cardinality of this native ordered set.
        fn count(names: &Found) -> usize {
            names.len()
        }
        // verus-boundary 4360e762d132c32f878be7eb72b95a63488b024bc4352e12f1c9c939e7773c07 Merge the current match set using the original BTreeSet ownership transfer.
        fn extend(names: &mut Found, more: Found) {
            names.extend(more);
        }
    }

    // verus-boundary 45272b66d1f12f96738014b876c79f65036972a4e4074fe686deb99216c47ffe Forward the publication and compiler key request to the verified optional module reader.
    pub(crate) fn modules() -> Result<Option<BTreeMap<String, String>>> {
        read_modules(&mut Native)
    }
    // verus-boundary 61d7ceaafa70fa03ffa10b0b057d2c91c5e6c57ebf504d96e64c6cb8424033bf Forward the historical checkpoint key request to the verified execution mode.
    pub(crate) fn require_execution() -> Result<()> {
        require(&mut Native)
    }
    impl Output for Native {
        type Status = ExitCode;
        // verus-boundary 40c0a73cea473af2582e7a01130ceb0a1e185b8790e1474c8621dad9ed9af8b1 Serialize the optional ordered module map directly to the original compact JSON representation.
        fn encode(&mut self, modules: &Option<Modules>) -> Result<Vec<u8>> {
            Ok(serde_json::to_vec(modules)?)
        }
        // verus-boundary e53624410ce5f3729f4884452fcf0475d2ee2955d9a84197d58ddd149ee6749f Write the supplied bytes to the locked standard output with no delimiter.
        fn write(&mut self, bytes: &[u8]) -> Result<()> {
            use std::io::Write;
            Ok(std::io::stdout().lock().write_all(bytes)?)
        }
        // verus-boundary f7a92f4defa0a5895dbb9ad693bf2004e16480eadfbb51609f4c61d0dbf318f6 Emit the original report selection diagnostic on standard error.
        fn report(&mut self, prefix: &str, e: Self::Error) {
            eprintln!("{prefix}{e}");
        }
        // verus-boundary c06762880a0d2f1a93718ae1aaf29fe1a8289d22177d33c86f347b7be6b97411 Expose the native process success code.
        fn success() -> ExitCode {
            ExitCode::SUCCESS
        }
        // verus-boundary b576b1772e3fb3b2a729f09f8020a1fb069740102dbea39a45ccb4f02379a850 Expose the native process failure code.
        fn failure_code() -> ExitCode {
            ExitCode::FAILURE
        }
    }
    // verus-boundary dec1caa483d8aafa80b3d2d3961f5ba0d07db8d9d6ae6f10df8a375109057948 Pass the native stream adapter to the verified report selection entry.
    pub fn run() -> ExitCode {
        execute(&mut Native)
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        fn paths(include: &[(&str, bool)], exclude: &[&str]) -> Paths {
            Paths {
                include: include
                    .iter()
                    .map(|(p, b)| Item {
                        pattern: (*p).into(),
                        optional: *b,
                    })
                    .collect(),
                exclude: exclude.iter().map(|s| (*s).into()).collect(),
            }
        }
        #[test]
        fn required_is_literal_nonoptional_and_independent_of_exclusions() {
            let p = paths(
                &[("x.*", false), ("a", true), ("a", false), ("b", true)],
                &["a"],
            );
            assert!(p.required("a"));
            assert!(p.required("x.*"));
            for path in ["A", "b", "x.lean", ""] {
                assert!(!p.required(path));
            }
            assert!(!paths(&[], &[]).required("a"));
        }
        #[test]
        fn exact_matches_declared_length_and_each_expected_name() {
            let a = ["lean", "lake"].map(String::from);
            assert!(exact(&a, &["lake", "lean"]));
            assert!(exact(&[], &[]));
            assert!(!exact(&a, &["lean"]));
            assert!(!exact(&a, &["Lean", "lake"]));
            assert!(!exact(
                &["lean", "lean"].map(String::from),
                &["lake", "lean"]
            ));
            // This private helper tests membership for each expected item, not multiplicities.
            assert!(exact(&a, &["lean", "lean"]));
        }
        #[test]
        fn optional_manifest_fields_allow_absence_but_reject_null_and_unknown_keys() {
            let p = json!({"include":[],"exclude":[]});
            let mut v = json!({"schema_version":1,"report_modules":p,"inspector_sources":p,"config_inputs":p,
            "producer_scopes":{"lean-report":p,"scribe-content":p}});
            let data: Manifest = serde_json::from_value(v.clone()).unwrap();
            assert!(data.dependency_sources.is_none() && data.report_execution.is_none());
            for k in ["dependency_sources", "report_execution", "unknown"] {
                let mut bad = v.clone();
                bad[k] = json!(null);
                assert!(serde_json::from_value::<Manifest>(bad).is_err());
            }
            v["dependency_sources"] = p;
            assert!(
                serde_json::from_value::<Manifest>(v)
                    .unwrap()
                    .dependency_sources
                    .is_some()
            );
        }
        #[test]
        fn check_visits_includes_before_excludes_and_rejects_bad_optional_patterns() {
            let p = paths(&[("**", false), ("../optional", true)], &["excluded?"]);
            assert_eq!(
                p.check::<Native>().unwrap_err().to_string(),
                "unsafe report_modules pattern \"../optional\""
            );
            let p = paths(&[("ok", true)], &["**", "excluded?"]);
            assert_eq!(
                p.check::<Native>().unwrap_err().to_string(),
                "unsafe report_modules pattern \"excluded?\""
            );
            assert!(p.excluded::<Native>("ok").unwrap());
            let p = paths(&[], &["a/**", "?"]);
            assert!(p.excluded::<Native>("a/").unwrap());
            assert!(p.excluded::<Native>("A/").is_err());
            assert!(!paths(&[], &[]).excluded::<Native>("a").unwrap());
        }
        #[test]
        fn add_checks_path_before_kind_and_preserves_prior_inputs_on_failure() {
            let mut set = Found::from(["old".to_owned()]);
            for (path, kind, error) in [
                (
                    "../a",
                    FileType::Symlink,
                    "unsafe report_modules pattern \"../a\"",
                ),
                ("a", FileType::Symlink, "unsafe registered input a"),
                ("b", FileType::Directory, "unsafe registered input b"),
            ] {
                assert_eq!(
                    add::<Native>(&mut set, path.into(), kind)
                        .unwrap_err()
                        .to_string(),
                    error
                );
                assert_eq!(set.len(), 1);
            }
            for _ in 0..2 {
                add::<Native>(&mut set, "X".into(), FileType::RegularFile).unwrap();
            }
            assert_eq!(set, Found::from(["old".to_owned(), "X".to_owned()]));
        }
        #[derive(Default)]
        struct Disk {
            stdout: Vec<u8>,
            fail: Option<&'static str>,
            data: Option<serde_json::Value>,
            rows: std::collections::VecDeque<std::result::Result<Listing, Errno>>,
            kinds: BTreeMap<(usize, String), std::result::Result<FileType, Errno>>,
            calls: Vec<String>,
            fail_copy: bool,
            open_error: Option<Errno>,
            kind: Option<std::result::Result<FileType, Errno>>,
        }
        impl Rules for Disk {
            type Error = Box<dyn Error>;
            type Kind = FileType;
            fn matches(p: &str, x: &str) -> Result<bool> {
                Native::matches(p, x)
            }
            fn regular(k: &FileType) -> bool {
                Native::regular(k)
            }
            fn reject(p: &str) -> Self::Error {
                Native::reject(p)
            }
            fn insert(set: &mut Found, p: String) {
                Native::insert(set, p)
            }
        }
        impl Directory for Disk {
            type Handle = usize;
            type Code = Errno;
            fn split(p: &str) -> Option<(&str, &str)> {
                Native::split(p)
            }
            fn missing(code: &Errno) -> bool {
                Native::missing(code)
            }
            fn errno(code: Errno) -> Self::Error {
                Native::errno(code)
            }
            fn copy_root(&mut self, root: &usize) -> Result<usize> {
                self.calls.push(format!("clone {root}"));
                if self.fail_copy {
                    Err(Errno::NOENT.into())
                } else {
                    Ok(*root + 1)
                }
            }
            fn open_dir(&mut self, d: &usize, n: &str) -> std::result::Result<usize, Errno> {
                self.calls.push(format!("open {d} {n}"));
                if n == "bad" {
                    return Err(self.open_error.unwrap());
                }
                Ok(*d + 1)
            }
            fn stat(&mut self, d: &usize, n: &str) -> std::result::Result<FileType, Errno> {
                self.calls.push(format!("stat {d} {n}"));
                self.kinds
                    .get(&(*d, n.into()))
                    .copied()
                    .or(self.kind)
                    .unwrap()
            }
        }
        #[test]
        fn directory_clones_before_any_lookup_and_skips_only_empty_parts() {
            let mut s = Disk::default();
            assert_eq!(resolve(&mut s, &5, "").unwrap(), Some(6));
            assert_eq!(resolve(&mut s, &2, "///").unwrap(), Some(3));
            assert_eq!(resolve(&mut s, &0, "/A//β/./B/").unwrap(), Some(5));
            assert_eq!(
                s.calls,
                [
                    "clone 5",
                    "clone 2",
                    "clone 0",
                    "open 1 A",
                    "open 2 β",
                    "open 3 .",
                    "open 4 B"
                ]
            );
            assert!(DIRECTORY.contains(OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC));
        }
        #[test]
        fn directory_only_treats_open_noent_as_absent_and_stops_at_first_error() {
            for code in [Errno::NOENT, Errno::LOOP, Errno::ACCESS, Errno::NOTDIR] {
                let mut s = Disk {
                    open_error: Some(code),
                    ..Default::default()
                };
                let result = resolve(&mut s, &0, "a/bad/never");
                if code == Errno::NOENT {
                    assert_eq!(result.unwrap(), None)
                } else {
                    assert_eq!(result.unwrap_err().downcast_ref::<Errno>(), Some(&code))
                }
                assert_eq!(s.calls, ["clone 0", "open 1 a", "open 2 bad"]);
            }
            let mut s = Disk {
                fail_copy: true,
                ..Default::default()
            };
            assert_eq!(
                resolve(&mut s, &0, "bad")
                    .unwrap_err()
                    .downcast_ref::<Errno>(),
                Some(&Errno::NOENT)
            );
            assert_eq!(s.calls, ["clone 0"]);
        }
        #[test]
        fn file_type_preserves_symlinks_disappearance_and_stat_errors() {
            let mut s = Disk::default();
            for kind in [
                FileType::RegularFile,
                FileType::Directory,
                FileType::Symlink,
            ] {
                s.kind = Some(Ok(kind));
                assert_eq!(inspect(&mut s, &4, "entry").unwrap(), Some(kind));
            }
            s.kind = Some(Err(Errno::NOENT));
            assert_eq!(inspect(&mut s, &4, "entry").unwrap(), None);
            s.kind = Some(Err(Errno::ACCESS));
            assert_eq!(
                inspect(&mut s, &4, "entry")
                    .unwrap_err()
                    .downcast_ref::<Errno>(),
                Some(&Errno::ACCESS)
            );
            assert_eq!(s.calls, ["stat 4 entry"; 5]);
        }
        impl Entry for Disk {
            fn is_dir(k: &FileType) -> bool {
                Native::is_dir(k)
            }
            fn join(prefix: &str, name: &str) -> String {
                Native::join(prefix, name)
            }
        }
        #[test]
        fn visited_directory_checks_trailing_slash_and_propagates_open_noent() {
            let mut s = Disk {
                kind: Some(Ok(FileType::Directory)),
                open_error: Some(Errno::NOENT),
                ..Default::default()
            };
            let mut found = Found::new();
            let paths = paths(&[], &["A/omit/**", "A/skip"]);
            assert_eq!(
                paths
                    .visit(&mut s, &5, "omit", "A", "?", &mut found)
                    .unwrap(),
                None
            );
            assert_eq!(
                paths
                    .visit(&mut s, &5, "skip", "A", "?", &mut found)
                    .unwrap(),
                Some((6, "A/skip".into()))
            );
            let e = paths
                .visit(&mut s, &5, "bad", "A", "?", &mut found)
                .unwrap_err();
            assert_eq!(e.downcast_ref::<Errno>(), Some(&Errno::NOENT));
            assert_eq!(
                s.calls,
                [
                    "stat 5 omit",
                    "stat 5 skip",
                    "open 5 skip",
                    "stat 5 bad",
                    "open 5 bad"
                ]
            );
            assert!(found.is_empty());
        }
        #[test]
        fn visited_files_skip_dots_and_disappeared_entries_before_glob_matching() {
            let mut s = Disk::default();
            let p = paths(&[], &[]);
            let mut found = Found::new();
            for name in [".", ".."] {
                assert_eq!(
                    p.visit(&mut s, &2, name, "", "?", &mut found).unwrap(),
                    None
                );
            }
            assert!(s.calls.is_empty());
            s.kind = Some(Err(Errno::NOENT));
            assert_eq!(
                p.visit(&mut s, &2, "gone", "", "?", &mut found).unwrap(),
                None
            );
            s.kind = Some(Ok(FileType::RegularFile));
            for (prefix, pattern) in [("", "*.lean"), ("X", "**/*.lean")] {
                assert_eq!(
                    p.visit(&mut s, &2, "A.lean", prefix, pattern, &mut found)
                        .unwrap(),
                    None
                );
            }
            assert_eq!(found, Found::from(["A.lean".into(), "X/A.lean".into()]));
        }
        #[test]
        fn visited_symlink_is_rejected_only_after_match_and_exclusion() {
            let mut s = Disk {
                kind: Some(Ok(FileType::Symlink)),
                ..Default::default()
            };
            let mut found = Found::new();
            for (pattern, exclude) in [("B", &["?"][..]), ("**", &["A"]), ("**", &[])] {
                let r = paths(&[], exclude).visit(&mut s, &1, "A", "", pattern, &mut found);
                if exclude.is_empty() {
                    assert_eq!(r.unwrap_err().to_string(), "unsafe registered input A")
                } else {
                    assert_eq!(r.unwrap(), None);
                }
            }
            assert_eq!(s.calls, ["stat 1 A"; 3]);
            assert!(found.is_empty());
        }
        type Listing = Vec<std::result::Result<Vec<u8>, Errno>>;
        impl Tree for Disk {
            type Cursor = std::vec::IntoIter<std::result::Result<Vec<u8>, Errno>>;
            type Row = Vec<u8>;
            fn list(&mut self, d: &usize) -> Result<Self::Cursor> {
                self.calls.push(format!("list {d}"));
                Ok(self
                    .rows
                    .pop_front()
                    .expect("unexpected listing")?
                    .into_iter())
            }
            fn advance(&mut self, it: &mut Self::Cursor) -> Result<Option<Self::Row>> {
                self.calls.push("next".into());
                Ok(it.next().transpose()?)
            }
            fn name(entry: &Self::Row) -> Result<&str> {
                Ok(std::str::from_utf8(entry)?)
            }
        }
        #[test]
        fn walk_finishes_each_child_before_resuming_the_parent() {
            let mut s = Disk::default();
            s.rows
                .push_back(Ok(vec![Ok(b"lib".to_vec()), Ok(b"Other.lean".to_vec())]));
            s.rows
                .push_back(Ok(vec![Ok(b".".to_vec()), Ok(b"Core.lean".to_vec())]));
            s.kinds.insert((2, "lib".into()), Ok(FileType::Directory));
            s.kind = Some(Ok(FileType::RegularFile));
            let mut found = Found::new();
            paths(&[], &[])
                .walk(&mut s, &2, "", "**/*.lean", &mut found)
                .unwrap();
            assert_eq!(
                found,
                Found::from(["lib/Core.lean".into(), "Other.lean".into()])
            );
            assert_eq!(
                s.calls,
                [
                    "list 2",
                    "next",
                    "stat 2 lib",
                    "open 2 lib",
                    "list 3",
                    "next",
                    "next",
                    "stat 3 Core.lean",
                    "next",
                    "next",
                    "stat 2 Other.lean",
                    "next"
                ]
            );
        }
        #[test]
        fn walk_stops_on_child_open_read_or_decode_errors_without_reading_siblings() {
            for rows in [
                Err(Errno::ACCESS),
                Ok(vec![Err(Errno::ACCESS)]),
                Ok(vec![Ok(vec![0xff])]),
            ] {
                let mut s = Disk {
                    kind: Some(Ok(FileType::Directory)),
                    ..Default::default()
                };
                s.rows
                    .push_back(Ok(vec![Ok(b"lib".to_vec()), Err(Errno::LOOP)]));
                let has_next = rows.is_ok();
                let invalid = matches!(&rows,Ok(v) if v[0].is_ok());
                s.rows.push_back(rows);
                let mut found = Found::from(["prior".to_owned()]);
                let e = paths(&[], &[])
                    .walk(&mut s, &0, "", "**", &mut found)
                    .unwrap_err();
                if invalid {
                    assert!(e.is::<std::str::Utf8Error>())
                } else {
                    assert_eq!(e.downcast_ref::<Errno>(), Some(&Errno::ACCESS))
                }
                let mut expected = vec!["list 0", "next", "stat 0 lib", "open 0 lib", "list 1"];
                if has_next {
                    expected.push("next");
                }
                assert_eq!(s.calls, expected);
                assert_eq!(found, Found::from(["prior".to_owned()]));
            }
        }
        impl Pattern for Disk {
            fn first_star(p: &str) -> Option<&str> {
                Native::first_star(p)
            }
            fn separate(p: &str) -> Option<(&str, &str)> {
                Native::separate(p)
            }
        }
        #[test]
        fn literal_exclusion_precedes_lookup_and_preserves_the_supplied_path() {
            let p = paths(&[], &["skip/**"]);
            let mut s = Disk {
                kind: Some(Ok(FileType::RegularFile)),
                ..Default::default()
            };
            let mut found = Found::new();
            p.search(&mut s, &0, &"skip/R.lean".into(), &mut found)
                .unwrap();
            assert!(s.calls.is_empty());
            p.search(&mut s, &0, &"P/Q/M.lean".into(), &mut found)
                .unwrap();
            assert_eq!(
                s.calls,
                ["clone 0", "open 1 P", "open 2 Q", "stat 3 M.lean"]
            );
            assert_eq!(found, Found::from(["P/Q/M.lean".into()]));
            let mut found = Found::new();
            s.kind = Some(Err(Errno::NOENT));
            p.search(&mut s, &0, &"M.lean".into(), &mut found).unwrap();
            assert!(found.is_empty());
            assert_eq!(&s.calls[4..], ["clone 0", "stat 1 M.lean"]);
        }
        #[test]
        fn search_walks_only_the_complete_directory_prefix_before_the_first_star() {
            let p = paths(&[], &[]);
            let mut s = Disk {
                kind: Some(Ok(FileType::RegularFile)),
                open_error: Some(Errno::NOENT),
                ..Default::default()
            };
            let mut found = Found::new();
            s.rows.push_back(Ok(vec![
                Ok(b"Lambda.lean".to_vec()),
                Ok(b"Other.lean".to_vec()),
            ]));
            p.search(&mut s, &0, &"Lib/L*.lean".into(), &mut found)
                .unwrap();
            assert_eq!(found, Found::from(["Lib/Lambda.lean".into()]));
            assert_eq!(&s.calls[..3], ["clone 0", "open 1 Lib", "list 2"]);
            s.calls.clear();
            let mut found = Found::new();
            p.search(&mut s, &0, &"a/bad/**/*.lean".into(), &mut found)
                .unwrap();
            assert!(found.is_empty());
            assert_eq!(s.calls, ["clone 0", "open 1 a", "open 2 bad"]);
            s.calls.clear();
            s.rows.push_back(Ok(vec![]));
            p.search(&mut s, &0, &"D*/A/*.lean".into(), &mut found)
                .unwrap();
            assert_eq!(s.calls, ["clone 0", "list 1", "next"]);
        }
        impl Inventory for Disk {
            fn unregistered(pattern: &str) -> Self::Error {
                Native::unregistered(pattern)
            }
            fn count(names: &Found) -> usize {
                Native::count(names)
            }
            fn extend(names: &mut Found, more: Found) {
                Native::extend(names, more)
            }
        }
        #[test]
        fn expansion_requires_each_nonoptional_pattern_even_after_prior_matches() {
            let mut s = Disk {
                kind: Some(Ok(FileType::RegularFile)),
                ..Default::default()
            };
            let p = paths(
                &[("A", false), ("B", true), ("B", false), ("C", false)],
                &["B"],
            );
            assert_eq!(
                p.expand(&mut s, &0).unwrap_err().to_string(),
                "missing required registration B"
            );
            assert_eq!(s.calls, ["clone 0", "stat 1 A"]);
            s.calls.clear();
            s.kind = Some(Err(Errno::NOENT));
            let p = paths(&[("A", true), ("B", false), ("C", false)], &[]);
            assert_eq!(
                p.expand(&mut s, &0).unwrap_err().to_string(),
                "missing required registration B"
            );
            assert_eq!(s.calls, ["clone 0", "stat 1 A", "clone 0", "stat 1 B"]);
        }
        #[test]
        fn expansion_unions_overlaps_and_propagates_optional_lookup_errors() {
            let mut s = Disk::default();
            assert!(paths(&[], &[]).expand(&mut s, &0).unwrap().is_empty());
            s.kind = Some(Ok(FileType::RegularFile));
            s.rows
                .push_back(Ok(vec![Ok(b"B".to_vec()), Ok(b"A".to_vec())]));
            let p = paths(&[("A", false), ("*", false), ("B", false)], &[]);
            let found = p.expand(&mut s, &0).unwrap();
            assert_eq!(found.into_iter().collect::<Vec<_>>(), ["A", "B"]);
            s.kind = Some(Err(Errno::ACCESS));
            let p = paths(&[("X", true), ("Y", false)], &[]);
            assert_eq!(
                p.expand(&mut s, &0).unwrap_err().downcast_ref::<Errno>(),
                Some(&Errno::ACCESS)
            );
            assert_eq!(s.calls.last().unwrap(), "stat 1 X");
        }
        impl Declaration for Disk {
            fn error(msg: &'static str) -> Self::Error {
                Native::error(msg)
            }
            fn root(&mut self) -> Result<usize> {
                self.calls.push("root".into());
                if self.fail == Some("root") {
                    Err("root failed".into())
                } else {
                    Ok(0)
                }
            }
            fn open_file(&mut self, d: &usize, path: &str) -> Result<usize> {
                assert_eq!((*d, path), (0, "lean-report-inputs.json"));
                self.calls.push("declaration".into());
                if self.fail == Some("open") {
                    Err(Errno::NOENT.into())
                } else {
                    Ok(42)
                }
            }
            fn is_file_handle(&mut self, h: &usize) -> Result<bool> {
                assert_eq!(*h, 42);
                self.calls.push("metadata".into());
                if self.fail == Some("metadata") {
                    Err("metadata failed".into())
                } else {
                    Ok(self.fail != Some("changed"))
                }
            }
            fn decode(&mut self, h: usize) -> Result<Manifest> {
                assert_eq!(h, 42);
                self.calls.push("decode".into());
                Ok(serde_json::from_value(self.data.take().unwrap())?)
            }
        }
        fn manifest() -> serde_json::Value {
            let p = json!({"include":[],"exclude":[]});
            let report = json!({"include":[{"pattern":MANIFEST,"optional":false},{"pattern":LOADER,"optional":false}],"exclude":[]});
            json!({"schema_version":1,"report_modules":p,"inspector_sources":p,"config_inputs":p,
                "producer_scopes":{"lean-report":report,"scribe-content":p}})
        }
        #[test]
        fn declaration_stat_absence_and_unsafe_type_never_open_the_file() {
            for k in [
                Err(Errno::NOENT),
                Ok(FileType::Symlink),
                Ok(FileType::Directory),
                Err(Errno::ACCESS),
            ] {
                let mut s = Disk {
                    kind: Some(k),
                    ..Default::default()
                };
                let r = load(&mut s, &0);
                match k {
                    Err(Errno::NOENT) => assert!(r.unwrap().is_none()),
                    Err(e) => assert_eq!(r.err().unwrap().downcast_ref::<Errno>(), Some(&e)),
                    _ => assert_eq!(r.err().unwrap().to_string(), "unsafe report declaration"),
                }
                assert_eq!(s.calls, ["stat 0 lean-report-inputs.json"]);
            }
        }
        #[test]
        fn declaration_rechecks_the_open_descriptor_before_decoding_and_keeps_first_error() {
            for (fail, n) in [
                ("open", 2),
                ("metadata", 3),
                ("changed", 3),
                ("json", 4),
                ("ok", 4),
            ] {
                let data = if fail == "json" {
                    json!(null)
                } else {
                    manifest()
                };
                let mut s = Disk {
                    kind: Some(Ok(FileType::RegularFile)),
                    fail: Some(fail),
                    data: Some(data),
                    ..Default::default()
                };
                let r = load(&mut s, &0);
                match fail {
                    "open" => assert_eq!(
                        r.err().unwrap().downcast_ref::<Errno>(),
                        Some(&Errno::NOENT)
                    ),
                    "metadata" => assert_eq!(r.err().unwrap().to_string(), "metadata failed"),
                    "changed" => {
                        assert_eq!(r.err().unwrap().to_string(), "invalid declaration file")
                    }
                    "json" => assert!(r.err().unwrap().is::<serde_json::Error>()),
                    _ => assert_eq!(r.unwrap().unwrap().schema_version, 1),
                }
                assert_eq!(
                    s.calls,
                    [
                        "stat 0 lean-report-inputs.json",
                        "declaration",
                        "metadata",
                        "decode"
                    ][..n]
                );
            }
        }
        fn declared() -> Manifest {
            serde_json::from_value(manifest()).unwrap()
        }
        #[test]
        fn producer_must_register_both_exact_names_before_any_glob_validation() {
            let mut m = declared();
            m.report_modules = paths(&[("?", false)], &[]);
            for report in [
                paths(&[(MANIFEST, false), (LOADER, true)], &[]),
                paths(&[(MANIFEST, true), (LOADER, false)], &[]),
                paths(&[("**", false)], &[]),
            ] {
                m.producer_scopes.lean_report = report;
                assert_eq!(
                    m.validate::<Native>().unwrap_err().to_string(),
                    "invalid report declaration or producer registrations"
                );
            }
            m.producer_scopes.lean_report = declared().producer_scopes.lean_report;
            m.schema_version = 2;
            assert_eq!(
                m.validate::<Native>().unwrap_err().to_string(),
                "invalid report declaration or producer registrations"
            );
        }
        #[test]
        fn declaration_checks_all_six_sections_in_authored_priority_order() {
            let mut m = declared();
            assert!(m.validate::<Native>().is_ok());
            m.report_modules.exclude.push("modules?".into());
            m.inspector_sources.exclude.push("inspector?".into());
            m.config_inputs.exclude.push("config?".into());
            m.producer_scopes.lean_report.exclude.push("report?".into());
            m.producer_scopes
                .scribe_content
                .exclude
                .push("scribe?".into());
            m.dependency_sources = Some(paths(&[], &["dependency?"]));
            for field in [
                "modules",
                "inspector",
                "config",
                "report",
                "scribe",
                "dependency",
            ] {
                assert_eq!(
                    m.validate::<Native>().unwrap_err().to_string(),
                    format!("unsafe report_modules pattern \"{field}?\"")
                );
                match field {
                    "modules" => m.report_modules.exclude.clear(),
                    "inspector" => m.inspector_sources.exclude.clear(),
                    "config" => m.config_inputs.exclude.clear(),
                    "report" => m.producer_scopes.lean_report.exclude.clear(),
                    "scribe" => m.producer_scopes.scribe_content.exclude.clear(),
                    _ => m.dependency_sources = Some(paths(&[], &[])),
                }
            }
            assert!(m.validate::<Native>().is_ok());
        }
        impl Config for Disk {
            fn includes(paths: &Found, name: &str) -> bool {
                Native::includes(paths, name)
            }
        }
        fn configured_manifest() -> Manifest {
            let mut m = declared();
            m.config_inputs = paths(&[("lean-toolchain", false)], &[]);
            m.report_execution = Some(Execution {
                toolchain: "lean-toolchain".into(),
                tools: vec!["lean".into(), "lake".into()],
                platform: vec!["machine".into(), "system".into()],
                environment: [
                    "LEAN_OPTS",
                    "ELAN_TOOLCHAIN",
                    "LEAN_SYSROOT",
                    "LEAN_PATH",
                    "LEAN_SRC_PATH",
                ]
                .map(String::from)
                .to_vec(),
            });
            m
        }
        #[test]
        fn execution_requirements_reject_missing_or_wrong_toolchain_before_expansion() {
            let mut s = Disk::default();
            let m = declared();
            m.configure(&mut s, &0, false).unwrap();
            assert_eq!(
                m.configure(&mut s, &0, true).unwrap_err().to_string(),
                "missing report execution contract"
            );
            let mut m = configured_manifest();
            m.report_execution.as_mut().unwrap().toolchain = "other".into();
            assert_eq!(
                m.configure(&mut s, &0, false).unwrap_err().to_string(),
                "unsupported report execution contract"
            );
            let mut m = configured_manifest();
            m.config_inputs = paths(&[("lean-toolchain", true), ("*", false)], &[]);
            assert_eq!(
                m.configure(&mut s, &0, true).unwrap_err().to_string(),
                "unsupported report execution contract"
            );
            assert!(s.calls.is_empty());
        }
        #[test]
        fn execution_expands_all_config_inputs_before_checking_tool_lists() {
            let mut m = configured_manifest();
            let mut s = Disk {
                kind: Some(Ok(FileType::RegularFile)),
                ..Default::default()
            };
            m.configure(&mut s, &0, false).unwrap();
            m.configure(&mut s, &0, true).unwrap();
            m.config_inputs = paths(&[("lean-toolchain", false), ("other", false)], &[]);
            m.report_execution.as_mut().unwrap().tools.clear();
            s.kinds.insert((1, "other".into()), Err(Errno::NOENT));
            assert_eq!(
                m.configure(&mut s, &0, false).unwrap_err().to_string(),
                "missing required registration other"
            );
            s.kinds.clear();
            assert_eq!(
                m.configure(&mut s, &0, false).unwrap_err().to_string(),
                "unsupported report execution contract"
            );
            m.config_inputs = paths(&[("lean-toolchain", false)], &["lean-toolchain"]);
            assert_eq!(
                m.configure(&mut s, &0, true).unwrap_err().to_string(),
                "missing required registration lean-toolchain"
            );
        }
        #[test]
        fn execution_lists_reject_duplicate_or_missing_entries_despite_matching_length() {
            for i in 0..3 {
                let mut x = configured_manifest().report_execution.unwrap();
                assert!(x.supported());
                let field = match i {
                    0 => &mut x.tools,
                    1 => &mut x.platform,
                    _ => &mut x.environment,
                };
                field[0] = field[1].clone();
                assert!(!x.supported());
            }
        }
        impl Inputs for Disk {
            type Files = <Native as Inputs>::Files;
            fn files(paths: Found) -> Self::Files {
                Native::files(paths)
            }
            fn next(it: &mut Self::Files) -> Option<String> {
                Native::next(it)
            }
            fn strip(path: &str) -> Option<&str> {
                Native::strip(path)
            }
        }
        #[test]
        fn input_expansion_is_execution_only_and_stops_at_first_missing_group() {
            let mut m = declared();
            m.producer_scopes.lean_report = paths(&[("report", false)], &[]);
            m.inspector_sources = paths(&[("inspector", false)], &[]);
            m.dependency_sources = Some(paths(&[("dependency", false)], &[]));
            let mut s = Disk {
                kind: Some(Err(Errno::NOENT)),
                ..Default::default()
            };
            m.inputs(&mut s, &0, false).unwrap();
            assert!(s.calls.is_empty());
            for name in ["report", "inspector", "dependency"] {
                assert_eq!(
                    m.inputs(&mut s, &0, true).unwrap_err().to_string(),
                    format!("missing required registration {name}")
                );
                assert_eq!(s.calls.last().unwrap(), &format!("stat 1 {name}"));
                s.kinds.insert((1, name.into()), Ok(FileType::RegularFile));
            }
            assert_eq!(
                m.inputs(&mut s, &0, true).unwrap_err().to_string(),
                "non-Lean dependency source"
            );
            m.dependency_sources = None;
            m.inputs(&mut s, &0, true).unwrap();
        }
        #[test]
        fn dependency_suffix_is_case_sensitive_and_checked_after_complete_expansion() {
            for k in ["a.LEAN", "a.lean.json", "lean"] {
                assert_eq!(
                    check_dependencies::<Native>(Found::from([k.to_owned()]))
                        .unwrap_err()
                        .to_string(),
                    "non-Lean dependency source"
                );
            }
            check_dependencies::<Native>(Found::from(["A.lean".into(), ".lean".into()])).unwrap();
            let mut m = declared();
            m.producer_scopes.lean_report = paths(&[], &[]);
            m.dependency_sources = Some(paths(&[("A.txt", false), ("Z.lean", false)], &[]));
            let mut s = Disk {
                kind: Some(Ok(FileType::RegularFile)),
                ..Default::default()
            };
            s.kinds.insert((1, "Z.lean".into()), Err(Errno::NOENT));
            assert_eq!(
                m.inputs(&mut s, &0, true).unwrap_err().to_string(),
                "missing required registration Z.lean"
            );
        }
        impl Index for Disk {
            fn dots(stem: &str) -> String {
                Native::dots(stem)
            }
            fn known(modules: &Modules, name: &String) -> bool {
                Native::known(modules, name)
            }
            fn store(modules: &mut Modules, name: String, path: String) {
                Native::store(modules, name, path)
            }
            fn invalid_module(path: &str) -> Self::Error {
                Native::invalid_module(path)
            }
        }
        #[test]
        fn module_projection_strips_one_exact_suffix_and_keeps_case_and_original_paths() {
            let input = ["A/β/M.lean", "a/β/M.lean", "N.lean.lean", ".lean"].map(String::from);
            assert_eq!(
                index::<Disk>(Found::from(input)).unwrap(),
                Modules::from([
                    ("A.β.M".into(), "A/β/M.lean".into()),
                    ("a.β.M".into(), "a/β/M.lean".into()),
                    ("N.lean".into(), "N.lean.lean".into()),
                    ("".into(), ".lean".into()),
                ])
            );
            assert!(index::<Disk>(Found::new()).unwrap().is_empty());
        }
        #[test]
        fn module_collision_or_wrong_suffix_reports_first_path_in_set_order() {
            for (last, want) in [("z.txt", "A/B.lean"), ("0.LEAN", "0.LEAN")] {
                let set = Found::from(["A/B.lean", "A.B.lean", last].map(String::from));
                assert_eq!(
                    index::<Disk>(set).unwrap_err().to_string(),
                    format!("invalid or duplicate Lean module {want}")
                );
            }
        }
        fn reader(data: serde_json::Value) -> Disk {
            Disk {
                kind: Some(Ok(FileType::RegularFile)),
                data: Some(data),
                ..Default::default()
            }
        }
        fn complete() -> serde_json::Value {
            let mut v = manifest();
            v["config_inputs"]["include"] = json!([{"pattern":"lean-toolchain","optional":false}]);
            v["report_execution"] = json!({"toolchain":"lean-toolchain","tools":["lake","lean"],"platform":["system","machine"],
                "environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"]});
            v["report_modules"]["include"] = json!([{"pattern":"X/A.lean","optional":false}]);
            v["inspector_sources"]["include"] =
                json!([{"pattern":"Inspect.lean","optional":false}]);
            v["dependency_sources"] =
                json!({"include":[{"pattern":"Dep.lean","optional":false}],"exclude":[]});
            v
        }
        #[test]
        fn registered_readers_distinguish_missing_registration_from_an_empty_inventory() {
            let mut s = Disk {
                kind: Some(Err(Errno::NOENT)),
                ..Default::default()
            };
            assert_eq!(read_modules(&mut s).unwrap(), None);
            assert_eq!(
                require(&mut s).unwrap_err().to_string(),
                "missing report registration"
            );
            assert_eq!(
                read_modules(&mut reader(manifest())).unwrap(),
                Some(Modules::new())
            );
            assert_eq!(
                require(&mut reader(manifest())).unwrap_err().to_string(),
                "missing report execution contract"
            );
            let mut s = Disk {
                fail: Some("root"),
                ..Default::default()
            };
            assert_eq!(read_modules(&mut s).unwrap_err().to_string(), "root failed");
            assert_eq!(s.calls, ["root"]);
        }
        #[test]
        fn registered_execution_checks_inputs_before_modules_while_keys_skip_extra_reads() {
            let mut basic = reader(complete());
            let selected = read_modules(&mut basic).unwrap().unwrap();
            assert_eq!(selected, Modules::from([("X.A".into(), "X/A.lean".into())]));
            assert_eq!(
                basic.calls,
                [
                    "root",
                    "stat 0 lean-report-inputs.json",
                    "declaration",
                    "metadata",
                    "decode",
                    "clone 0",
                    "stat 1 lean-toolchain",
                    "clone 0",
                    "open 1 X",
                    "stat 2 A.lean"
                ]
            );
            let mut all = reader(complete());
            require(&mut all).unwrap();
            assert_eq!(
                all.calls
                    .iter()
                    .filter(|s| s.starts_with("stat "))
                    .map(String::as_str)
                    .collect::<Vec<_>>(),
                [
                    "stat 0 lean-report-inputs.json",
                    "stat 1 lean-toolchain",
                    "stat 1 lean-report-inputs.json",
                    "stat 4 lean-report-selection.py",
                    "stat 1 Inspect.lean",
                    "stat 1 Dep.lean",
                    "stat 2 A.lean"
                ]
            );
            let mut fail = reader(complete());
            fail.kinds
                .insert((1, "Inspect.lean".into()), Err(Errno::NOENT));
            assert_eq!(
                require(&mut fail).unwrap_err().to_string(),
                "missing required registration Inspect.lean"
            );
            assert_eq!(fail.calls.last().unwrap(), "stat 1 Inspect.lean");
        }
        #[test]
        fn registered_validation_precedes_configuration_and_both_modes_check_the_modules() {
            let mut data = complete();
            data["producer_scopes"]["scribe-content"]["exclude"] = json!(["?"]);
            data["report_execution"]["toolchain"] = json!("wrong");
            assert_eq!(
                require(&mut reader(data)).unwrap_err().to_string(),
                "unsafe report_modules pattern \"?\""
            );
            let mut data = complete();
            data["report_modules"]["include"][0]["pattern"] = json!("bad.txt");
            let err = "invalid or duplicate Lean module bad.txt";
            assert_eq!(
                read_modules(&mut reader(data.clone()))
                    .unwrap_err()
                    .to_string(),
                err
            );
            assert_eq!(require(&mut reader(data)).unwrap_err().to_string(), err);
        }
        impl Output for Disk {
            type Status = ExitCode;
            fn encode(&mut self, modules: &Option<Modules>) -> Result<Vec<u8>> {
                self.calls.push("encode".into());
                if self.fail == Some("encode") {
                    return Err("encode failed".into());
                }
                Native.encode(modules)
            }
            fn write(&mut self, bytes: &[u8]) -> Result<()> {
                self.calls.push("write".into());
                self.stdout.extend_from_slice(bytes);
                if self.fail == Some("write") {
                    return Err("write failed".into());
                }
                Ok(())
            }
            fn report(&mut self, prefix: &str, e: Self::Error) {
                self.calls.push(format!("{prefix}{e}"));
            }
            fn success() -> ExitCode {
                Native::success()
            }
            fn failure_code() -> ExitCode {
                Native::failure_code()
            }
        }
        #[test]
        fn command_writes_compact_json_without_line_feed_including_null_and_empty_map() {
            for (mut s, bytes) in [
                (
                    Disk {
                        kind: Some(Err(Errno::NOENT)),
                        ..Default::default()
                    },
                    &b"null"[..],
                ),
                (reader(manifest()), &b"{}"[..]),
                (reader(complete()), &br#"{"X.A":"X/A.lean"}"#[..]),
            ] {
                assert_eq!(execute(&mut s), ExitCode::SUCCESS);
                assert_eq!(s.stdout, bytes);
                assert_eq!(&s.calls[s.calls.len() - 2..], ["encode", "write"]);
            }
        }
        #[test]
        fn command_reports_the_first_failure_once_and_does_not_retry_output() {
            for (stage, tail) in [
                ("root", &["root", "report selection: root failed"][..]),
                ("encode", &["encode", "report selection: encode failed"]),
                (
                    "write",
                    &["encode", "write", "report selection: write failed"],
                ),
            ] {
                let mut s = reader(manifest());
                s.fail = Some(stage);
                assert_eq!(execute(&mut s), ExitCode::FAILURE);
                let calls = s
                    .calls
                    .iter()
                    .filter(|c| {
                        c.starts_with("report ")
                            || c.as_str() == "encode"
                            || c.as_str() == "write"
                            || (stage == "root" && c.as_str() == "root")
                    })
                    .map(String::as_str)
                    .collect::<Vec<_>>();
                assert_eq!(calls, tail);
                assert_eq!(s.stdout, if stage == "write" { &b"{}"[..] } else { &[] });
            }
        }
    }
}
