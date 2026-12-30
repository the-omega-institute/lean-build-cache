//! Reuse interrupted compiler outputs after unit identities have been fixed.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (id@ == sha@ && digest_bytes(id@) && 0<size<=134217728)
))]
fn catalog_address(id: &[u8], sha: &[u8], size: u64) -> bool {
    size > 0 && size <= 134217728 && lowercase_hex(id, 64) && equal_bytes(id, sha)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!taken && wanted@ == input@ && (!previous || coherent))
))]
fn eligible(wanted: &[u8], input: &[u8], taken: bool, previous: bool, coherent: bool) -> bool {
    !taken && (!previous || coherent) && equal_bytes(wanted, input)
}

#[cfg_attr(verus_keep_ghost,verus_spec(save => ensures
    save == (accepted && previous && coherent)
))]
fn fallback(accepted: bool, previous: bool, coherent: bool) -> bool {
    accepted && previous && coherent
}

enum ReadError<E> {
    Malformed(E),
    Duplicate,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Fields<'de,V,E> {
    type Table;
    spec fn remaining(&self)->Seq<Result<(String,V),E>>;
    spec fn content(values:&Self::Table)->Map<Seq<char>,V>;
    fn empty()->(v:Self::Table) ensures Self::content(&v)==Map::<Seq<char>,V>::empty();
    fn next_field(&mut self)->(r:Result<Option<(String,V)>,E>)
        ensures
            if old(self).remaining().len()==0 {r is Ok && r->Ok_0 is None} else {
                final(self).remaining()==old(self).remaining().drop_first() &&
                match old(self).remaining()[0]{
                    Err(e)=>r==Err::<Option<(String,V)>,E>(e),
                    Ok(pair)=>r==Ok::<Option<(String,V)>,E>(Some(pair)),
                }
            };
    fn replace(values:&mut Self::Table,key:String,value:V)->(old_key:bool)
        ensures old_key==Self::content(old(values)).dom().contains(key@),
            Self::content(final(values))==Self::content(old(values)).insert(key@,value);
}
spec fn object<V,E>(items:Seq<Result<(String,V),E>>,values:Map<Seq<char>,V>)->Result<Map<Seq<char>,V>,ReadError<E>>
    decreases items.len()
{
    if items.len()==0 {Ok(values)}
    else {match items[0] {
        Err(e)=>Err(ReadError::Malformed(e)),
        Ok((k,v))=>if values.dom().contains(k@) {Err(ReadError::Duplicate)}
            else {object(items.drop_first(),values.insert(k@,v))}
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Fields<'de, V, E> {
    type Table;
    fn empty() -> Self::Table;
    fn next_field(&mut self) -> Result<Option<(String, V)>, E>;
    fn replace(values: &mut Self::Table, key: String, value: V) -> bool;
}

// Do not read beyond the first duplicate. A later decoder error must not
// mask the earlier collision, even when both values are equal.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    object(old(src).remaining(),Map::empty())==match out {
        Err(e)=>Err(e),Ok(values)=>Ok(A::content(&values)),
    },
))]
fn read_fields<'de, V, E, A: Fields<'de, V, E>>(src: &mut A) -> Result<A::Table, ReadError<E>> {
    let mut values = A::empty();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant object(src.remaining(),A::content(&values))==object(old(src).remaining(),Map::empty()),
        decreases src.remaining().len(),
    ))]
    loop {
        match src.next_field() {
            Ok(None) => return Ok(values),
            Err(e) => return Err(ReadError::Malformed(e)),
            Ok(Some((k, v))) => {
                if A::replace(&mut values, k, v) {
                    return Err(ReadError::Duplicate);
                }
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Elements<'de,V,E>{
    spec fn tail(&self)->Seq<Result<V,E>>;
    fn element(&mut self)->(out:Result<Option<V>,E>)
        ensures if old(self).tail().len()==0 {out is Ok && out->Ok_0 is None}
        else {
            final(self).tail()==old(self).tail().drop_first() &&
            match old(self).tail()[0]{
                Err(e)=>out==Err::<Option<V>,E>(e),
                Ok(v)=>out==Ok::<Option<V>,E>(Some(v)),
            }
        };
}

spec fn array<V,E>(items:Seq<Result<V,E>>,acc:Seq<V>)->Result<Seq<V>,E>
    decreases items.len()
{
    if items.len()==0 {Ok(acc)}
    else {match items[0]{
        Err(e)=>Err(e),
        Ok(v)=>array(items.drop_first(),acc.push(v))
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Elements<'de, V, E> {
    fn element(&mut self) -> Result<Option<V>, E>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    array(old(src).tail(),Seq::empty())==match out {Ok(v)=>Ok(v@),Err(e)=>Err(e)},
))]
fn read_elements<'de, V, E, A: Elements<'de, V, E>>(src: &mut A) -> Result<Vec<V>, E> {
    let mut values = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant array(src.tail(),values@)==array(old(src).tail(),Seq::empty()),
        decreases src.tail().len(),
    ))]
    loop {
        match src.element() {
            Ok(None) => return Ok(values),
            Err(e) => return Err(e),
            Ok(Some(v)) => values.push(v),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn digest_bytes(bytes:Seq<u8>)->bool{
    bytes.len()==64 && forall|i:int|0<=i<bytes.len() ==> ('0' as u8)<=(#[trigger] bytes[i])<=('9' as u8) || ('a' as u8)<=bytes[i]<=('f' as u8)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Some)==(
        name.len()==prefix.len()+64+suffix.len() &&
        name@.take(prefix.len() as int)==prefix@ &&
        name@.skip(prefix.len()+64)==suffix@ &&
        digest_bytes(name@.subrange(prefix.len() as int,prefix.len()+64))),
    out is Some ==> out.unwrap()@==name@.subrange(prefix.len() as int,prefix.len()+64),
))]
fn address_bytes<'a>(name: &'a [u8], prefix: &[u8], suffix: &[u8]) -> Option<&'a [u8]> {
    let start = prefix.len();
    if start > name.len() || name.len() - start < 64 || name.len() - start - 64 != suffix.len() {
        return None;
    }
    let end = start + 64;
    if !equal_bytes(&name[0..start], prefix) || !equal_bytes(&name[end..name.len()], suffix) {
        return None;
    }
    let id = &name[start..end];
    if lowercase_hex(id, 64) {
        Some(id)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

enum Asset<'a, T> {
    Unrelated,
    BadCatalog,
    Catalog(T),
    Unit(&'a str),
}

// A failed catalog must not fall through to a unit or trigger another read.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires load.requires(()),
    ensures match out {
        Asset::Unrelated=>catalog is None && archive is None,
        Asset::BadCatalog=>catalog is Some && !(catalog.unwrap().spec_bytes()==sha.spec_bytes() &&
            digest_bytes(catalog.unwrap().spec_bytes()) && 0<bytes<=134217728),
        Asset::Catalog(v)=>catalog is Some && catalog.unwrap().spec_bytes()==sha.spec_bytes() &&
            digest_bytes(catalog.unwrap().spec_bytes()) && 0<bytes<=134217728 && load.ensures((),v),
        Asset::Unit(id)=>catalog is None && archive==Some(id),
    },
))]
fn asset<'a, T, F: FnOnce() -> T>(
    catalog: Option<&str>,
    archive: Option<&'a str>,
    sha: &str,
    bytes: u64,
    load: F,
) -> Asset<'a, T> {
    if let Some(id) = catalog {
        if !catalog_address(id.as_bytes(), sha.as_bytes(), bytes) {
            return Asset::BadCatalog;
        }
        return Asset::Catalog(load());
    }
    match archive {
        Some(id) => Asset::Unit(id),
        None => Asset::Unrelated,
    }
}

type Catalogs<'a> = Vec<(&'a str, u64)>;
type Seen<'a> = std::collections::BTreeSet<&'a str>;

#[cfg(verus_keep_ghost)]
verus! {
trait Listing:Sized{
    spec fn identifier(&self)->Option<&str>;
    spec fn checksum(&self)->Option<&str>;
    spec fn length(&self)->u64;
    spec fn keys(seen:&Seen)->Set<Seq<char>>;
    fn fields(&self)->(out:(Option<&str>,Option<&str>,u64)) ensures out==(self.identifier(),self.checksum(),self.length());
    fn start<'a>()->(out:Seen<'a>) ensures Self::keys(&out)==Set::<Seq<char>>::empty();
    fn mark<'a>(seen:&mut Seen<'a>,id:&'a str)->(out:bool)
        ensures out==!Self::keys(old(seen)).contains(id@),Self::keys(final(seen))==Self::keys(old(seen)).insert(id@);
}
spec fn ordered<T:Listing>(rows:Seq<T>,seen:Set<Seq<char>>,out:Seq<(&str,u64)>)->Result<Seq<(&str,u64)>,&'static str>
    decreases rows.len()
{
    if rows.len()==0 {Ok(out)}
    else{
        let item=rows[0];
        if item.identifier() is None {Err("invalid catalog id")}
        else if item.checksum() is None {Err("invalid catalog digest")}
        else{
            let id=item.identifier().unwrap();
            let sha=item.checksum().unwrap();
            if !digest_bytes(id.spec_bytes()) || id.spec_bytes()!=sha.spec_bytes() || !(0<item.length()<=134217728){
                Err("invalid compiler cache catalog")
            } else {
                ordered(rows.drop_first(),seen.insert(id@),if seen.contains(id@){out}else{out.push((id,item.length()))})
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Listing: Sized {
    fn fields(&self) -> (Option<&str>, Option<&str>, u64);
    fn start<'a>() -> Seen<'a>;
    fn mark<'a>(seen: &mut Seen<'a>, id: &'a str) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    ordered(rows@,Set::empty(),Seq::empty())==match out{Err(e)=>Err(e),Ok(v)=>Ok(v@)},
))]
fn catalog_order<T: Listing>(rows: &[T]) -> Result<Catalogs<'_>, &'static str> {
    let mut seen = T::start();
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),
         ordered(rows@.skip(i as int),T::keys(&seen),out@)==ordered(rows@,Set::empty(),Seq::empty()),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let (id, sha, size) = rows[i].fields();
        let Some(id) = id else {
            return Err("invalid catalog id");
        };
        let Some(sha) = sha else {
            return Err("invalid catalog digest");
        };
        if !catalog_address(id.as_bytes(), sha.as_bytes(), size) {
            return Err("invalid compiler cache catalog");
        }
        if T::mark(&mut seen, id) {
            out.push((id, size));
        }
        i += 1;
    }
    Ok(out)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Reader<T,E>{
    spec fn calls(&self)->Seq<(Seq<char>,u64,Result<Option<T>,E>)>;
    fn read(&mut self,id:&str,size:u64)->(out:Result<Option<T>,E>)
        ensures final(self).calls()==old(self).calls().push((id@,size,out));
}

spec fn fetched<T,E>(items:Seq<(&str,u64)>,calls:Seq<(Seq<char>,u64,Result<Option<T>,E>)>,values:Seq<T>,initial:Seq<T>)->bool
    decreases items.len()
{
    if items.len()==0 {calls.len()==0 && values==initial}
    else {
        let request=items[0];
        calls.len()>0 && calls.last().0==request.0@ && calls.last().1==request.1 &&
        match calls.last().2{
            Err(_)=>false,
            Ok(None)=>fetched(items.drop_first(),calls.drop_last(),values,initial),
            Ok(Some(value))=>values.len()>0 && values.last()==value && fetched(items.drop_first(),calls.drop_last(),values.drop_last(),initial),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Reader<T, E> {
    fn read(&mut self, id: &str, size: u64) -> Result<Option<T>, E>;
}

// Catalogs are read newest first. Eviction skips just that entry, while
// transport or decoding errors stop at the original failing read.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(reader).calls().take(old(reader).calls().len() as int)==old(reader).calls(),
    ({
        let calls=final(reader).calls().skip(old(reader).calls().len() as int);
        match out {
            Ok(())=>calls.len()==items.len() && fetched(items@,calls,final(values)@,old(values)@),
            Err(e)=>exists |i:int| #![auto] 0<=i<items.len() && calls.len()==items.len()-i &&
                calls.last()==(items@[i].0@,items@[i].1,Err::<Option<T>,E>(e)) &&
                fetched(items@.skip(i+1),calls.drop_last(),final(values)@,old(values)@),
        }
    }),
))]
fn download<T, E, R: Reader<T, E>>(
    reader: &mut R,
    items: &[(&str, u64)],
    values: &mut Vec<T>,
) -> Result<(), E> {
    let mut i = items.len();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(items@.skip(i as int)==Seq::<(&str,u64)>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),
            reader.calls().len()==old(reader).calls().len()+items.len()-i,
            reader.calls().take(old(reader).calls().len() as int)==old(reader).calls(),
            fetched(items@.skip(i as int),reader.calls().skip(old(reader).calls().len() as int),values@,old(values)@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let (id, size) = items[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(items@.skip(i as int)[0]==items@[i as int]);
            assert(items@.skip(i as int).drop_first()==items@.skip(i+1));
        }
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<(Seq<char>, u64, Result<Option<T>, E>)>> =
            verus_exec_expr!(Ghost(reader.calls()));
        let response = reader.read(id, size);
        #[cfg(verus_keep_ghost)]
        proof! {
            let calls=reader.calls().skip(old(reader).calls().len() as int);
            assert(calls.drop_last()==prior@.skip(old(reader).calls().len() as int));
            assert(calls.last()==(id@,size,response));
            assert(reader.calls().take(old(reader).calls().len() as int)==old(reader).calls());
        }
        match response {
            Ok(Some(v)) => {
                #[cfg(verus_keep_ghost)]
                let prev: Ghost<Seq<T>> = verus_exec_expr!(Ghost(values@));
                values.push(v);
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(values@.drop_last(),prev@);assert(values@.last()==v);}
            }
            Ok(None) => {}
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let calls=reader.calls().skip(old(reader).calls().len() as int);
                    assert(calls.last()==(items@[i as int].0@,items@[i as int].1,Err::<Option<T>,E>(e)));
                }
                return Err(e);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(items@.skip(0)==items@);}
    Ok(())
}

type Archives<V> = std::collections::BTreeMap<String, V>;

#[cfg(verus_keep_ghost)]
verus! {
trait Checkpoint:Listing{
    spec fn map(archives:&Archives<Self>)->Map<Seq<char>,Self>;
    spec fn row(&self)->Self;
    fn empty(archives:&Archives<Self>)->(out:bool)
        ensures out==(Self::map(archives).dom()==Set::<Seq<char>>::empty());
    fn record(&self,archives:&mut Archives<Self>,id:&str)
        ensures Self::map(final(archives))==if Self::map(old(archives)).dom().contains(id@){
            Self::map(old(archives))
        } else {Self::map(old(archives)).insert(id@,self.row())};
}

spec fn accumulated<V:Checkpoint>(rows:Seq<V>,m:Map<Seq<char>,V>)->(Map<Seq<char>,V>,bool)
    decreases rows.len()
{
    if rows.len()==0 {(m,true)}
    else if rows[0].identifier() is None {(m,false)}
    else{
        let id=rows[0].identifier().unwrap()@;
        accumulated(rows.drop_first(),if m.dom().contains(id){m}else{m.insert(id,rows[0].row())})
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Checkpoint: Listing {
    fn empty(archives: &Archives<Self>) -> bool;
    fn record(&self, archives: &mut Archives<Self>, id: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    ({
        let expected=accumulated(units@,V::map(old(archives)));
        V::map(final(archives))==expected.0 &&
        match out{
            Err(e)=>!expected.1 && e@=="invalid compiler unit"@,
            Ok(load)=>expected.1 && load==(expected.0.dom()!=Set::<Seq<char>>::empty()),
        }
    }),
))]
fn record_units<V: Checkpoint>(
    units: &[V],
    archives: &mut Archives<V>,
) -> Result<bool, &'static str> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(units@.skip(0)==units@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=units.len(),accumulated(units@.skip(i as int),V::map(archives))==accumulated(units@,V::map(old(archives))),
        decreases units.len()-i,
    ))]
    while i < units.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(units@.skip(i as int)[0]==units@[i as int]);
            assert(units@.skip(i as int).drop_first()==units@.skip(i+1));
        }
        let row = &units[i];
        let Some(id) = row.fields().0 else {
            return Err("invalid compiler unit");
        };
        row.record(archives, id);
        i += 1;
    }
    Ok(!V::empty(archives))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires load.requires(()),
    ensures match out {None=>!present,Some(v)=>present && load.ensures((),v)},
))]
fn catalog_if_needed<T, F: FnOnce() -> T>(present: bool, load: F) -> Option<T> {
    if present { Some(load()) } else { None }
}

type Pairs<'a, V> = Vec<(&'a String, &'a V)>;
type Decoded<V, T> = Result<T, <V as Catalog>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Entries<'a,V> = Seq<(&'a String,&'a V)>;

pub(crate) trait Catalog:Sized {
    type Fault;
    type Table;
    spec fn message(reason:Seq<char>)->Self::Fault;
    spec fn field(&self,name:Seq<char>)->&Self;
    spec fn text(&self)->Option<&str>;
    spec fn sorted(&self)->Option<Entries<'_,Self>>;
    spec fn plain(&self,tag:Seq<char>,inputs:Entries<Self>)->Decoded<Self,String>;
    spec fn linked(&self,tag:Seq<char>,inputs:Entries<Self>,ctx:Seq<char>)->Decoded<Self,String>;
    spec fn row(inputs:Entries<Self>)->Self;
    spec fn dependent(inputs:Entries<Self>,ctx:Seq<char>,deps:&Self)->Self;
    spec fn view_map(rows:&Self::Table)->Map<Seq<char>,Self>;

    fn error(reason:&'static str)->(e:Self::Fault) ensures e==Self::message(reason@);
    fn get_field<'a>(&'a self,name:&str)->(v:&'a Self) ensures v==self.field(name@);
    fn string(&self)->(s:Option<&str>) ensures s==self.text();
    fn pairs(&self)->(p:Option<Pairs<'_,Self>>) ensures self.sorted()==match p {None=>None,Some(xs)=>Some(xs@)};
    fn legacy_key(&self,tag:&str,pairs:&Pairs<Self>)->(k:Decoded<Self,String>)
        ensures k==self.plain(tag@,pairs@);
    fn coherent_key(&self,tag:&str,pairs:&Pairs<Self>,ctx:&str)->(k:Decoded<Self,String>)
        ensures k==self.linked(tag@,pairs@,ctx@);
    fn members(pairs:&Pairs<Self>)->(v:Self) ensures v==Self::row(pairs@);
    fn with_deps(pairs:&Pairs<Self>,ctx:&str,deps:&Self)->(v:Self) ensures v==Self::dependent(pairs@,ctx@,deps);
    fn new_rows()->(rows:Self::Table) ensures Self::view_map(&rows)==Map::<Seq<char>,Self>::empty();
    fn write(rows:&mut Self::Table,key:&String,v:Self)
        ensures Self::view_map(final(rows))==Self::view_map(old(rows)).insert(key@,v);
}

pub(crate) trait CatalogIter<'a>:Catalog+'a {
    type Iter;
    spec fn entries(&'a self)->Option<Entries<'a,Self>>;
    spec fn remaining(it:&Self::Iter)->Entries<'a,Self>;
    fn iter_rows(&'a self)->(it:Option<Self::Iter>)
        ensures self.entries()==match it{None=>None,Some(i)=>Some(Self::remaining(&i))};
    fn next(it:&mut Self::Iter)->(p:Option<(&'a String,&'a Self)>)
        ensures match p{
            None=>Self::remaining(old(it)).len()==0,
            Some(pair)=>Self::remaining(old(it)).len()>0 && Self::remaining(old(it))[0]==pair &&
                Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
        };
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait Catalog: Sized {
    type Fault;
    type Table;
    fn error(reason: &'static str) -> Self::Fault;
    fn get_field<'a>(&'a self, name: &str) -> &'a Self;
    fn string(&self) -> Option<&str>;
    fn pairs(&self) -> Option<Pairs<'_, Self>>;
    fn legacy_key(&self, tag: &str, pairs: &Pairs<Self>) -> Decoded<Self, String>;
    fn coherent_key(&self, tag: &str, pairs: &Pairs<Self>, ctx: &str) -> Decoded<Self, String>;
    fn members(pairs: &Pairs<Self>) -> Self;
    fn with_deps(pairs: &Pairs<Self>, ctx: &str, deps: &Self) -> Self;
    fn new_rows() -> Self::Table;
    fn write(rows: &mut Self::Table, key: &String, v: Self);
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait CatalogIter<'a>: Catalog + 'a {
    type Iter;
    fn iter_rows(&'a self) -> Option<Self::Iter>;
    fn next(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn identity<V:Catalog>(mathlib:&V,key:&String,row:&V,coherent:bool)->Decoded<V,Option<V>> {
    let inputs=if coherent {row.field("inputs"@)}else{row};
    match inputs.sorted(){
        None=>Err(V::message("invalid checkpoint inputs"@)),
        Some(pairs)=>if coherent {
            match row.field("context"@).text(){
                None=>Err(V::message("missing checkpoint context"@)),
                Some(ctx)=>if !digest_bytes(ctx.spec_bytes()){Err(V::message("invalid checkpoint context"@))}
                else{match mathlib.linked("lean-compiler-unit-v3"@,pairs,ctx@){
                    Err(e)=>Err(e),
                    Ok(hash)=>if hash@==key@ {Ok(Some(V::dependent(pairs,ctx@,row.field("deps"@))))}
                        else {Err(V::message("compiler unit inputs differ from catalog"@))}
                }}
            }
        } else {
            match mathlib.plain("lean-compiler-unit-v2"@,pairs){
                Err(e)=>Err(e),
                Ok(hash)=>if hash@==key@ {Ok(Some(V::row(pairs)))}
                else{match mathlib.plain("lean-compiler-unit-v1"@,pairs){
                    Err(e)=>Err(e),
                    Ok(old_key)=>if old_key@==key@ {Ok(None)}
                        else {Err(V::message("compiler unit inputs differ from catalog"@))}
                }}
            }
        }
    }
}

pub(crate) closed spec fn normalize<V:Catalog>(mathlib:&V,items:Entries<V>,coherent:bool,rows:Map<Seq<char>,V>)->Decoded<V,Map<Seq<char>,V>>
    decreases items.len()
{
    if items.len()==0 {Ok(rows)}
    else {
        let (key,row)=items[0];
        match identity(mathlib,key,row,coherent) {
            Err(e)=>Err(e),
            Ok(value)=>normalize(mathlib,items.drop_first(),coherent,match value{
                None=>rows, Some(v)=>rows.insert(key@,v)
            })
        }
    }
}
}

// A v1 input can be recognized but has no compatible archive. Never try
// this fallback for a v3 catalog or a failed v2 serialization.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==identity(mathlib,key,row,coherent)))]
fn checked_unit<V: Catalog>(
    mathlib: &V,
    key: &String,
    row: &V,
    coherent: bool,
) -> Decoded<V, Option<V>> {
    let inputs = if coherent {
        row.get_field("inputs")
    } else {
        row
    };
    let Some(pairs) = inputs.pairs() else {
        return Err(V::error("invalid checkpoint inputs"));
    };
    if coherent {
        let Some(ctx) = row.get_field("context").string() else {
            return Err(V::error("missing checkpoint context"));
        };
        if !lowercase_hex(ctx.as_bytes(), 64) {
            return Err(V::error("invalid checkpoint context"));
        }
        if &mathlib.coherent_key("lean-compiler-unit-v3", &pairs, ctx)? == key {
            return Ok(Some(V::with_deps(&pairs, ctx, row.get_field("deps"))));
        }
    } else if &mathlib.legacy_key("lean-compiler-unit-v2", &pairs)? == key {
        return Ok(Some(V::members(&pairs)));
    } else if &mathlib.legacy_key("lean-compiler-unit-v1", &pairs)? == key {
        return Ok(None);
    }
    Err(V::error("compiler unit inputs differ from catalog"))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out {Err(e)=>Err(e), Ok(rows)=>Ok(V::view_map(&rows))})==
    match catalog.field("units"@).entries(){
        None=>Err(V::message("invalid checkpoint units"@)),
        Some(items)=>normalize(catalog.field("mathlib"@),items,coherent,Map::empty())
    },
))]
pub(crate) fn units<'a, V: CatalogIter<'a>>(
    catalog: &'a V,
    coherent: bool,
) -> Decoded<V, V::Table> {
    let mut result = V::new_rows();
    let mathlib = catalog.get_field("mathlib");
    let Some(mut it) = catalog.get_field("units").iter_rows() else {
        return Err(V::error("invalid checkpoint units"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant catalog.field("units"@).entries() is Some, mathlib==catalog.field("mathlib"@),
            normalize(mathlib,V::remaining(&it),coherent,V::view_map(&result))==
            normalize(mathlib,catalog.field("units"@).entries().unwrap(),coherent,Map::empty()),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((key, row)) = V::next(&mut it) else {
            return Ok(result);
        };
        if let Some(value) = checked_unit(mathlib, key, row, coherent)? {
            V::write(&mut result, key, value);
        }
    }
}

type Cold<'a> = std::collections::BTreeMap<String, &'a str>;

#[cfg(verus_keep_ghost)]
verus! {
type Targets = Map<Seq<char>,Seq<u8>>;

trait Inputs:Catalog {
    spec fn object(&self)->bool;
    fn is_map(&self)->(out:bool) ensures out==self.object();
    fn none(cold:&Cold)->(yes:bool) ensures yes==(Self::targets(cold).dom()==Set::<Seq<char>>::empty());
    spec fn list(&self)->Option<&[Self]>;
    spec fn targets(cold:&Cold)->Targets;
    fn array(&self)->(xs:Option<&[Self]>) ensures xs==self.list();
    fn start_cold<'a>()->(cold:Cold<'a>) ensures Self::targets(&cold)==Targets::empty();
    fn add<'a>(cold:&mut Cold<'a>,name:&str,key:&'a str)->(duplicate:bool)
        ensures duplicate==Self::targets(old(cold)).contains_key(name@),
            Self::targets(final(cold))==Self::targets(old(cold)).insert(name@,key.spec_bytes());
}
spec fn requested<V:Inputs>(plan:&V, members:Seq<V>,cold:Targets)->(Targets,Decoded<V,()>)
    decreases members.len()
{
    if members.len()==0 {(cold,Ok(()))}
    else {
        match members[0].text() {
            None=>(cold,Err(V::message("invalid compiler member"@))),
            Some(name)=>match plan.field("targets"@).field(name@).field("key"@).text() {
                None=>(cold,Err(V::message("missing compiler input"@))),
                Some(key)=>{
                    let next=cold.insert(name@,key.spec_bytes());
                    if cold.contains_key(name@) {(next,Err(V::message("duplicate compiler member"@)))}
                    else {requested(plan,members.drop_first(),next)}
                }
            }
        }
    }
}
spec fn requested_units<V:Inputs>(plan:&V,units:Entries<V>,cold:Targets)->Decoded<V,Targets>
    decreases units.len()
{
    if units.len()==0 {Ok(cold)}
    else {
        match units[0].1.field("members"@).list(){
            None=>Err(V::message("invalid compiler members"@)),
            Some(members)=>match requested(plan,members@,cold){
                (_,Err(e))=>Err(e),
                (next,Ok(()))=>requested_units(plan,units.drop_first(),next)
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Inputs: Catalog {
    fn is_map(&self) -> bool;
    fn none(cold: &Cold) -> bool;
    fn array(&self) -> Option<&[Self]>;
    fn start_cold<'a>() -> Cold<'a>;
    fn add<'a>(cold: &mut Cold<'a>, name: &str, key: &'a str) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::targets(final(cold)),out)==requested(plan,members@,V::targets(old(cold))),
))]
fn add_inputs<'a, V: Inputs>(plan: &'a V, members: &[V], cold: &mut Cold<'a>) -> Decoded<V, ()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(members@.skip(0)==members@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
          requested(plan,members@.skip(i as int),V::targets(cold))==requested(plan,members@,V::targets(old(cold))),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(members@.skip(i as int)[0]==members@[i as int]);
            assert(members@.skip(i as int).drop_first()==members@.skip(i+1));
        }
        let Some(name) = members[i].string() else {
            return Err(V::error("invalid compiler member"));
        };
        let Some(key) = plan
            .get_field("targets")
            .get_field(name)
            .get_field("key")
            .string()
        else {
            return Err(V::error("missing compiler input"));
        };
        if V::add(cold, name, key) {
            return Err(V::error("duplicate compiler member"));
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{Err(e)=>Err(e),Ok(cold)=>Ok(V::targets(&cold))})==
    match schedule.field("units"@).entries(){
        None=>Err(V::message("invalid compiler schedule"@)),
        Some(items)=>requested_units(plan,items,Targets::empty())
    },
))]
fn cold_inputs<'a, 's, V: Inputs + CatalogIter<'s>>(
    plan: &'a V,
    schedule: &'s V,
) -> Decoded<V, Cold<'a>> {
    let mut cold = V::start_cold();
    let Some(mut units) = schedule.get_field("units").iter_rows() else {
        return Err(V::error("invalid compiler schedule"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant schedule.field("units"@).entries() is Some,
          requested_units(plan,V::remaining(&units),V::targets(&cold))==
          requested_units(plan,schedule.field("units"@).entries().unwrap(),Targets::empty()),
        decreases V::remaining(&units).len(),
    ))]
    loop {
        let Some((_, unit)) = V::next(&mut units) else {
            return Ok(cold);
        };
        let Some(members) = unit.get_field("members").array() else {
            return Err(V::error("invalid compiler members"));
        };
        add_inputs(plan, members, &mut cold)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn current_inputs<'a,'s,V:Inputs+CatalogIter<'s>>(plan:&'a V,schedule:&'s V)->Decoded<V,Option<(&'a str,Targets)>> {
    match plan.field("mathlib"@).text() {
        None=>Err(V::message("missing mathlib"@)),
        Some(env)=>match schedule.field("units"@).entries() {
            None=>Err(V::message("invalid compiler schedule"@)),
            Some(items)=>match requested_units(plan,items,Targets::empty()){
                Err(e)=>Err(e),
                Ok(keys)=>if keys.dom()==Set::<Seq<char>>::empty() { Ok(None) }
                else if !schedule.field("seeds"@).field("owners"@).object() ||
                        !schedule.field("seeds"@).field("rows"@).object(){
                    Err(V::message("missing seed maps"@))
                } else { Ok(Some((env,keys))) }
            }
        }
    }
}
}

// Even a valid empty schedule must not fetch a catalog. Validate both
// seed maps before admitting the first external read for a nonempty one.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires load.requires(()),
    ensures match current_inputs(plan,schedule) {
        Err(e)=>out==Err::<Option<(&str,Cold,S)>,V::Fault>(e),
        Ok(None)=>out==Ok::<Option<(&str,Cold,S)>,V::Fault>(None),
        Ok(Some((env,keys)))=>match out {
            Err(e)=>load.ensures((),Err::<S,V::Fault>(e)),
            Ok(None)=>false,
            Ok(Some((mathlib,cold,sources)))=>mathlib==env && V::targets(&cold)==keys &&
                load.ensures((),Ok::<S,V::Fault>(sources))
        }
    },
))]
fn load_inputs<'a, 's, V: Inputs + CatalogIter<'s>, S, F: FnOnce() -> Decoded<V, S>>(
    plan: &'a V,
    schedule: &'s V,
    load: F,
) -> Decoded<V, Option<(&'a str, Cold<'a>, S)>> {
    let Some(mathlib) = plan.get_field("mathlib").string() else {
        return Err(V::error("missing mathlib"));
    };
    let cold = cold_inputs(plan, schedule)?;
    if V::none(&cold) {
        return Ok(None);
    }
    let seeds = schedule.get_field("seeds");
    if !seeds.get_field("owners").is_map() || !seeds.get_field("rows").is_map() {
        return Err(V::error("missing seed maps"));
    }
    Ok(Some((mathlib, cold, load()?)))
}

// Read the two inventories in order. A failed Actions read leaves the
// Release reader unused. It cannot be interpreted as an empty cache.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
    actions.requires(()),forall|state:S| releases.requires((state,)),
    ensures (out is Err && actions.ensures((),Err::<S,E>(out->Err_0))) ||
        exists|state:S| #![auto] actions.ensures((),Ok::<S,E>(state)) && releases.ensures((state,),out),
))]
fn read_sources<S, E, A: FnOnce() -> Result<S, E>, R: FnOnce(S) -> Result<S, E>>(
    actions: A,
    releases: R,
) -> Result<S, E> {
    let state = actions()?;
    releases(state)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
    forall|sources:S| apply.requires((schedule,sources)),
    ensures match read {
        Err(e)=>out==Err::<V,E>(e),
        Ok(None)=>out==Ok::<V,E>(schedule),
        Ok(Some(sources))=>apply.ensures((schedule,sources),out),
    },
))]
fn resume<V, S, E, F: FnOnce(V, S) -> Result<V, E>>(
    schedule: V,
    read: Result<Option<S>, E>,
    apply: F,
) -> Result<V, E> {
    match read? {
        None => Ok(schedule),
        Some(sources) => apply(schedule, sources),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>requires
    result is Ok ==> success.requires((result->Ok_0,)),
    result is Err ==> failure.requires((result->Err_0,)),
    ensures match result {
        Ok(v)=>code==0 && success.ensures((v,),()),
        Err(e)=>code==1 && failure.ensures((e,),()),
    },
))]
fn emit<T, E, F: FnOnce(T), G: FnOnce(E)>(result: Result<T, E>, success: F, failure: G) -> u8 {
    match result {
        Ok(v) => {
            success(v);
            0
        }
        Err(e) => {
            failure(e);
            1
        }
    }
}

type Taken = std::collections::BTreeSet<String>;
struct Claims<V: Catalog> {
    seeds: V,
    taken: Taken,
    fallbacks: V::Table,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Owners:Inputs {
    spec fn prior(&self,name:Seq<char>)->&Self;
    spec fn replaced(&self,name:Seq<char>,owner:Seq<char>)->Self;
    spec fn seen(taken:&Taken)->Set<Seq<char>>;
    fn wanted<'a>(cold:&Cold<'a>,name:&String)->(s:Option<&'a str>)
        ensures (s is Some)==Self::targets(cold).contains_key(name@),
            s is Some ==> s.unwrap().spec_bytes()==Self::targets(cold)[name@];
    fn previous<'a>(&'a self,name:&String)->(v:&'a Self) ensures v==self.prior(name@);
    fn taken(taken:&Taken,name:&String)->(b:bool) ensures b==Self::seen(taken).contains(name@);
    fn remember(taken:&mut Taken,name:&String)
        ensures Self::seen(final(taken))==Self::seen(old(taken)).insert(name@);
    fn copy_value(&self)->(v:Self) ensures v==*self;
    fn own(&mut self,name:&String,owner:&str)
        ensures *final(self)==old(self).replaced(name@,owner@);
}

struct Saved<V>{
    seeds:V,
    taken:Set<Seq<char>>,
    fallbacks:Map<Seq<char>,V>,
}

spec fn state<V:Owners>(claims:&Claims<V>)->Saved<V> {
    Saved{seeds:claims.seeds,taken:V::seen(&claims.taken),fallbacks:V::view_map(&claims.fallbacks)}
}

spec fn accept<V:Owners>(name:Seq<char>,input:&V,cold:Targets,coherent:bool,owner:Seq<char>,s:Saved<V>)->(Saved<V>,Decoded<V,bool>){
    if !cold.contains_key(name) {(s,Ok(false))}
    else {match input.text(){
        None=>(s,Err(V::message("invalid compiler input"@))),
        Some(key)=>{
            let prior=s.seeds.prior(name);
            let existing=prior.text() is Some && prior.text().unwrap().spec_bytes().len()!=0;
            if s.taken.contains(name) || cold[name]!=key.spec_bytes() || (existing && !coherent) {(s,Ok(false))}
            else {(Saved{
                seeds:s.seeds.replaced(name,owner),
                taken:s.taken.insert(name),
                fallbacks:if existing {s.fallbacks.insert(name,*prior)}else{s.fallbacks}
            },Ok(true))}
        }
    }}
}

spec fn claim_entries<V:Owners>(entries:Entries<V>,cold:Targets,coherent:bool,owner:Seq<char>,s:Saved<V>,used:bool)->(Saved<V>,Decoded<V,bool>)
    decreases entries.len()
{
    if entries.len()==0 {(s,Ok(used))}
    else {
        let (key,row)=entries[0];
        match accept(key@,row,cold,coherent,owner,s){
            (after,Err(e))=>(after,Err(e)),
            (after,Ok(took))=>claim_entries(entries.drop_first(),cold,coherent,owner,after,used || took),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Owners: Inputs {
    fn wanted<'a>(cold: &Cold<'a>, name: &String) -> Option<&'a str>;
    fn previous<'a>(&'a self, name: &String) -> &'a Self;
    fn taken(taken: &Taken, name: &String) -> bool;
    fn remember(taken: &mut Taken, name: &String);
    fn copy_value(&self) -> Self;
    fn own(&mut self, name: &String, owner: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (state(final(claims)),out)==accept(name@,input,V::targets(cold),coherent,owner@,state(old(claims))),
))]
fn claim_member<V: Owners>(
    name: &String,
    input: &V,
    cold: &Cold,
    coherent: bool,
    owner: &str,
    claims: &mut Claims<V>,
) -> Decoded<V, bool> {
    let Some(wanted) = V::wanted(cold, name) else {
        return Ok(false);
    };
    let Some(input) = input.string() else {
        return Err(V::error("invalid compiler input"));
    };
    let previous = claims.seeds.previous(name);
    let existing = match previous.string() {
        Some(s) => !s.as_bytes().is_empty(),
        None => false,
    };
    let accepted = eligible(
        wanted.as_bytes(),
        input.as_bytes(),
        V::taken(&claims.taken, name),
        existing,
        coherent,
    );
    if fallback(accepted, existing, coherent) {
        V::write(&mut claims.fallbacks, name, previous.copy_value());
    }
    if accepted {
        V::remember(&mut claims.taken, name);
        claims.seeds.own(name, owner);
    }
    Ok(accepted)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (state(final(claims)),out)==match (if coherent {unit.field("inputs"@)}else{unit}).entries(){
        None=>(state(old(claims)),Err(V::message("invalid checkpoint inputs"@))),
        Some(items)=>claim_entries(items,V::targets(cold),coherent,owner@,state(old(claims)),false),
    },
))]
fn claim_members<'a, V: Owners + CatalogIter<'a>>(
    unit: &'a V,
    cold: &Cold,
    coherent: bool,
    owner: &str,
    claims: &mut Claims<V>,
) -> Decoded<V, bool> {
    let inputs = if coherent {
        unit.get_field("inputs")
    } else {
        unit
    };
    let Some(mut it) = inputs.iter_rows() else {
        return Err(V::error("invalid checkpoint inputs"));
    };
    let mut used = false;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant inputs.entries() is Some,
          inputs==if coherent {unit.field("inputs"@)}else{unit},
          claim_entries(V::remaining(&it),V::targets(cold),coherent,owner@,state(claims),used)==
          claim_entries(inputs.entries().unwrap(),V::targets(cold),coherent,owner@,state(old(claims)),false),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, input)) = V::next(&mut it) else {
            return Ok(used);
        };
        let took = claim_member(name, input, cold, coherent, owner, claims)?;
        used = used || took;
    }
}

type Cache = std::collections::BTreeMap<String, String>;
type ArchiveIter<'a, V> = std::collections::btree_map::Iter<'a, String, V>;

#[cfg(verus_keep_ghost)]
verus! {
trait Store:Listing {
    spec fn listing(rows:&Archives<Self>)->Entries<'_,Self>;
    spec fn unread<'a>(it:&ArchiveIter<'a,Self>)->Entries<'a,Self>;
    spec fn cached(cache:&Cache)->Map<Seq<char>,Seq<char>>;
    fn iter_archives<'a>(rows:&'a Archives<Self>)->(it:ArchiveIter<'a,Self>)
        ensures Self::unread(&it)==Self::listing(rows);
    fn next_archive<'a>(it:&mut ArchiveIter<'a,Self>)->(v:Option<(&'a String,&'a Self)>)
        ensures match v {
            None=>Self::unread(old(it)).len()==0,
            Some(row)=>Self::unread(old(it)).len()>0 && Self::unread(old(it))[0]==row &&
                Self::unread(final(it))==Self::unread(old(it)).drop_first()
        };
    fn empty_cache()->(cache:Cache) ensures Self::cached(&cache)==Map::<Seq<char>,Seq<char>>::empty();
    fn insert(cache:&mut Cache,id:&String,sha:&str)
        ensures Self::cached(final(cache))==Self::cached(old(cache)).insert(id@,sha@);
}

spec fn usable<V:Store>(items:Entries<V>,cache:Map<Seq<char>,Seq<char>>)->Map<Seq<char>,Seq<char>>
    decreases items.len()
{
    if items.len()==0 {cache}
    else{
        let (id,row)=items[0];
        let digest=row.checksum();
        usable(items.drop_first(),
            if digest is Some && digest_bytes(digest.unwrap().spec_bytes()) && row.length()>0 {
                cache.insert(id@,digest.unwrap()@)
            } else {cache})
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Store: Listing {
    fn iter_archives<'a>(rows: &'a Archives<Self>) -> ArchiveIter<'a, Self>;
    fn next_archive<'a>(it: &mut ArchiveIter<'a, Self>) -> Option<(&'a String, &'a Self)>;
    fn empty_cache() -> Cache;
    fn insert(cache: &mut Cache, id: &String, sha: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    V::cached(&out)==usable(V::listing(archives),Map::empty()),
))]
fn available<V: Store>(archives: &Archives<V>) -> Cache {
    let mut cache = V::empty_cache();
    let mut it = V::iter_archives(archives);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant usable(V::unread(&it),V::cached(&cache))==usable(V::listing(archives),Map::empty()),
        decreases V::unread(&it).len(),
    ))]
    loop {
        let Some((id, row)) = V::next_archive(&mut it) else {
            return cache;
        };
        let (_, sha, size) = row.fields();
        if let Some(sha) = sha {
            if lowercase_hex(sha.as_bytes(), 64) && size > 0 {
                V::insert(&mut cache, id, sha);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Pick=(String,(String,String));
trait Receipt:Store+Owners {
    type Choices;
    spec fn asset_name(key:Seq<char>)->Seq<char>;
    spec fn owner_name(version:Seq<char>,asset:Seq<char>)->Seq<char>;
    spec fn lookup(archives:&Archives<Self>,id:Seq<char>)->&Self;
    spec fn serialized(&self,asset:Seq<char>,key:Seq<char>,members:&Self)->Self;
    spec fn addressed(self,id:Seq<char>)->Self;
    spec fn recorded(&self,owner:Seq<char>,row:Self)->Self;
    spec fn selected(dag:&Self,cache:&Cache)->Decoded<Self,Seq<Pick>>;
    spec fn ordered_choices(it:&Self::Choices)->Seq<Pick>;

    fn labels(version:&str,key:&String)->(r:(String,String))
        ensures r.0@==Self::asset_name(key@),r.1@==Self::owner_name(version@,r.0@);
    fn archive<'a>(archives:&'a Archives<Self>,id:&String)->(row:&'a Self)
        ensures row==Self::lookup(archives,id@);
    fn receipt(&self,asset:String,key:String,members:&Self)->(r:Self)
        ensures r==self.serialized(asset@,key@,members);
    fn add_id(self,id:String)->(r:Self)
        ensures r==self.addressed(id@);
    fn record_row(&mut self,owner:&String,row:Self)
        ensures *final(self)==old(self).recorded(owner@,row);
    fn choices(dag:&Self,cache:&Cache)->(result:Decoded<Self,Self::Choices>)
        ensures Self::selected(dag,cache)==match result{Err(e)=>Err(e),Ok(it)=>Ok(Self::ordered_choices(&it))};
    fn chosen(it:&mut Self::Choices)->(r:Option<Pick>)
        ensures match r{
            None=>Self::ordered_choices(old(it)).len()==0,
            Some(k)=>Self::ordered_choices(old(it)).len()>0 && Self::ordered_choices(old(it))[0]==k &&
                Self::ordered_choices(final(it))==Self::ordered_choices(old(it)).drop_first()
        };
}

spec fn adopt<'a,V:Receipt+CatalogIter<'a>>(catalog:&'a V,dag:&V,key:&String,id:&String,archives:&Archives<V>,
    cold:Targets,coherent:bool,s:Saved<V>)->(Saved<V>,Decoded<V,()>){
    let archive=V::lookup(archives,id@);
    match archive.field("version"@).text(){
        None=>(s,Err(V::message("missing compiler version"@))),
        Some(version)=>{
            let asset=V::asset_name(key@);
            let owner=V::owner_name(version@,asset);
            let unit=catalog.field("units"@).field(key@);
            match (if coherent{unit.field("inputs"@)}else{unit}).entries(){
                None=>(s,Err(V::message("invalid checkpoint inputs"@))),
                Some(items)=>match claim_entries(items,cold,coherent,owner,s,false){
                    (next,Err(e))=>(next,Err(e)),
                    (next,Ok(false))=>(next,Ok(())),
                    (next,Ok(true))=>{
                        let members=dag.field("compiler_dag"@).field("units"@).field(key@).field("members"@);
                        let row=archive.serialized(asset,key@,members);
                        (Saved{seeds:next.seeds.recorded(owner,if coherent {row.addressed(id@)}else{row}),
                            taken:next.taken,fallbacks:next.fallbacks},Ok(()))
                    }
                }
            }
        }
    }
}

spec fn merge_choices<'a,V:Receipt+CatalogIter<'a>>(catalog:&'a V,dag:&V,choices:Seq<Pick>,archives:&Archives<V>,
    cold:Targets,coherent:bool,s:Saved<V>)->(Saved<V>,Decoded<V,()>)
    decreases choices.len()
{
    if choices.len()==0 {(s,Ok(()))}
    else{
        match adopt(catalog,dag,&choices[0].0,&choices[0].1.0,archives,cold,coherent,s){
            (next,Err(e))=>(next,Err(e)),
            (next,Ok(()))=>merge_choices(catalog,dag,choices.drop_first(),archives,cold,coherent,next)
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Receipt: Store + Owners {
    type Choices;
    fn labels(version: &str, key: &String) -> (String, String);
    fn archive<'a>(archives: &'a Archives<Self>, id: &String) -> &'a Self;
    fn receipt(&self, asset: String, key: String, members: &Self) -> Self;
    fn add_id(self, id: String) -> Self;
    fn record_row(&mut self, owner: &String, row: Self);
    fn choices(dag: &Self, cache: &Cache) -> Decoded<Self, Self::Choices>;
    fn chosen(it: &mut Self::Choices) -> Option<(String, (String, String))>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (state(final(claims)),out)==adopt(catalog,dag,&key,&id,archives,V::targets(cold),coherent,state(old(claims))),
))]
fn adopt_receipt<'a, V: Receipt + CatalogIter<'a>>(
    catalog: &'a V,
    dag: &V,
    key: String,
    id: String,
    archives: &Archives<V>,
    cold: &Cold,
    coherent: bool,
    claims: &mut Claims<V>,
) -> Decoded<V, ()> {
    let archive = V::archive(archives, &id);
    let Some(version) = archive.get_field("version").string() else {
        return Err(V::error("missing compiler version"));
    };
    let (asset, owner) = V::labels(version, &key);
    let unit = catalog.get_field("units").get_field(&key);
    if claim_members(unit, cold, coherent, &owner, claims)? {
        let members = dag
            .get_field("compiler_dag")
            .get_field("units")
            .get_field(&key)
            .get_field("members");
        let mut row = archive.receipt(asset, key, members);
        if coherent {
            row = row.add_id(id);
        }
        claims.seeds.record_row(&owner, row);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (state(final(claims)),out)==match V::selected(dag,cache){
        Err(e)=>(state(old(claims)),Err(e)),
        Ok(items)=>merge_choices(catalog,dag,items,archives,V::targets(cold),coherent,state(old(claims))),
    },
))]
fn selected_receipts<'a, V: Receipt + CatalogIter<'a>>(
    catalog: &'a V,
    dag: &V,
    cache: &Cache,
    archives: &Archives<V>,
    cold: &Cold,
    coherent: bool,
    claims: &mut Claims<V>,
) -> Decoded<V, ()> {
    let mut it = V::choices(dag, cache)?;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant V::selected(dag,cache) is Ok,
            merge_choices(catalog,dag,V::ordered_choices(&it),archives,V::targets(cold),coherent,state(claims))==
            merge_choices(catalog,dag,V::selected(dag,cache)->Ok_0,archives,V::targets(cold),coherent,state(old(claims))),
        decreases V::ordered_choices(&it).len(),
    ))]
    loop {
        let Some((key, (id, _))) = V::chosen(&mut it) else {
            return Ok(());
        };
        adopt_receipt(catalog, dag, key, id, archives, cold, coherent, claims)?;
    }
}

const V3: &str = "compiler-checkpoints-v3";

#[cfg(verus_keep_ghost)]
verus! {
trait Project:Receipt {
    type Queue;
    spec fn rest(it:&Self::Queue)->Seq<Self>;
    spec fn dag_of(units:Map<Seq<char>,Self>)->Self;
    spec fn with_fallbacks(&self,rows:Map<Seq<char>,Self>)->Self;
    fn ordered_catalogs(catalogs:Vec<Self>)->(it:Self::Queue)
        ensures Self::rest(&it)==priority(catalogs@);
    fn pop_catalog(it:&mut Self::Queue)->(v:Option<Self>)
        ensures match v {
            None=>Self::rest(old(it)).len()==0,
            Some(row)=>Self::rest(old(it)).len()>0 && Self::rest(old(it))[0]==row &&
                Self::rest(final(it))==Self::rest(old(it)).drop_first()
        };
    fn make_dag(rows:Self::Table)->(dag:Self) ensures dag==Self::dag_of(Self::view_map(&rows));
    fn new_taken()->(taken:Taken) ensures Self::seen(&taken)==Set::<Seq<char>>::empty();
    fn no_rows(rows:&Self::Table)->(b:bool) ensures b==(Self::view_map(rows).dom()==Set::<Seq<char>>::empty());
    fn save_fallbacks(&mut self,rows:Self::Table)
        ensures *final(self)==old(self).with_fallbacks(Self::view_map(&rows));
}

spec fn priority<V:Catalog>(catalogs:Seq<V>)->Seq<V>{
    catalogs.filter(|v:V| linked_format(&v)) + catalogs.filter(|v:V| !linked_format(&v))
}
spec fn linked_format<V:Catalog>(v:&V)->bool{
    match v.field("format"@).text() {None=>false,Some(s)=>s@==V3@}
}
spec fn catalog_step<'a,V:Project+CatalogIter<'a>>(catalog:&'a V,env:&str,cache:&Cache,
    archives:&Archives<V>,cold:Targets,s:Saved<V>)->(Saved<V>,Decoded<V,()>)
{
    let mathlib=catalog.field("mathlib"@);
    let coherent=linked_format(catalog);
    match mathlib.text(){
        None=>(s,Err(V::message("missing catalog mathlib"@))),
        Some(name)=>if name@!=env@ {(s,Ok(()))}
        else {match catalog.field("units"@).entries(){
            None=>(s,Err(V::message("invalid checkpoint units"@))),
            Some(items)=>match normalize(mathlib,items,coherent,Map::empty()){
                Err(e)=>(s,Err(e)),
                Ok(rows)=>{
                    let dag=V::dag_of(rows);
                    match V::selected(&dag,cache){
                        Err(e)=>(s,Err(e)),
                        Ok(picks)=>merge_choices(catalog,&dag,picks,archives,cold,coherent,s)
                    }
                }
            }
        }}
    }
}
spec fn scan<V:Project+for<'a> CatalogIter<'a>>(catalogs:Seq<V>,env:&str,cache:&Cache,
    archives:&Archives<V>,cold:Targets,s:Saved<V>)->Decoded<V,Saved<V>>
    decreases catalogs.len()
{
    if catalogs.len()==0 {Ok(s)}
    else {
        match catalog_step(&catalogs[0],env,cache,archives,cold,s){
            (_,Err(e))=>Err(e),
            (next,Ok(()))=>scan(catalogs.drop_first(),env,cache,archives,cold,next)
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Project: Receipt {
    type Queue;
    fn ordered_catalogs(catalogs: Vec<Self>) -> Self::Queue;
    fn pop_catalog(it: &mut Self::Queue) -> Option<Self>;
    fn make_dag(rows: Self::Table) -> Self;
    fn new_taken() -> Taken;
    fn no_rows(rows: &Self::Table) -> bool;
    fn save_fallbacks(&mut self, rows: Self::Table);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==linked_format(catalog)))]
fn linked_catalog<V: Catalog>(catalog: &V) -> bool {
    match catalog.get_field("format").string() {
        Some(tag) => tag == V3,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (state(final(claims)),out)==catalog_step(catalog,env,cache,archives,V::targets(cold),state(old(claims))),
))]
fn merge_catalog<'a, V: Project + CatalogIter<'a>>(
    catalog: &'a V,
    env: &str,
    cache: &Cache,
    archives: &Archives<V>,
    cold: &Cold,
    claims: &mut Claims<V>,
) -> Decoded<V, ()> {
    let Some(name) = catalog.get_field("mathlib").string() else {
        return Err(V::error("missing catalog mathlib"));
    };
    if name != env {
        return Ok(());
    }
    let coherent = linked_catalog(catalog);
    let dag = V::make_dag(units(catalog, coherent)?);
    selected_receipts(catalog, &dag, cache, archives, cold, coherent, claims)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out {Err(e)=>Err(e),Ok(c)=>Ok(state(&c))})==
    scan(V::rest(&it),env,cache,archives,V::targets(cold),state(&claims)),
))]
fn merge_all<V: Project + for<'a> CatalogIter<'a>>(
    it: V::Queue,
    env: &str,
    cache: &Cache,
    archives: &Archives<V>,
    cold: &Cold,
    claims: Claims<V>,
) -> Decoded<V, Claims<V>> {
    let mut queue = it;
    let mut acc = claims;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant scan(V::rest(&queue),env,cache,archives,V::targets(cold),state(&acc))==
           scan(V::rest(&it),env,cache,archives,V::targets(cold),state(&claims)),
        decreases V::rest(&queue).len(),
    ))]
    loop {
        let Some(catalog) = V::pop_catalog(&mut queue) else {
            return Ok(acc);
        };
        merge_catalog(&catalog, env, cache, archives, cold, &mut acc)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn restore<V:Project+for<'a> CatalogIter<'a>>(seeds:V,catalogs:Seq<V>,env:&str,cache:&Cache,archives:&Archives<V>,cold:Targets)->Decoded<V,V>{
    let ordered=priority(catalogs);
    let start=Saved{seeds,taken:Set::empty(),fallbacks:Map::empty()};
    match scan(ordered,env,cache,archives,cold,start){
        Err(e)=>Err(e),
        Ok(end)=>Ok(if end.fallbacks.dom()==Set::<Seq<char>>::empty() {end.seeds}
            else {end.seeds.with_fallbacks(end.fallbacks)})
    }
}
}

// Keep a pre-existing fallback table when no previous owner was displaced.
// A replacement table is published only after the whole scan succeeds.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    restore(seeds,catalogs@,env,cache,archives,V::targets(cold))==out,
))]
fn restore_seeds<V: Project + for<'a> CatalogIter<'a>>(
    seeds: V,
    catalogs: Vec<V>,
    env: &str,
    cache: &Cache,
    archives: &Archives<V>,
    cold: &Cold,
) -> Decoded<V, V> {
    let claims = Claims {
        seeds,
        taken: V::new_taken(),
        fallbacks: V::new_rows(),
    };
    let ordered = V::ordered_catalogs(catalogs);
    let Claims {
        mut seeds,
        fallbacks,
        ..
    } = merge_all(ordered, env, cache, archives, cold, claims)?;
    if !V::no_rows(&fallbacks) {
        seeds.save_fallbacks(fallbacks);
    }
    Ok(seeds)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{Physical, inventory, select};
    use crate::module_promotion::runtime::{
        cache_catalog, compiler_assets, compiler_inventory, read_bytes,
    };
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Map, Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = Map<String, Value>;

    // A repeated input or dependency field must not silently replace its predecessor.
    struct Checked(Value);
    impl<'de> serde::Deserialize<'de> for Checked {
        // verus-boundary 9f10ce820d1478c2a487d8ab8e7abf2e793e11f78e8272862e31c1c970547eda Forward the serde input to CatalogReader for recursive validation.
        fn deserialize<D: serde::Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
            de.deserialize_any(CatalogReader)
        }
    }

    impl<'de, A: serde::de::MapAccess<'de>> Fields<'de, Value, A::Error> for A {
        type Table = Rows;
        // verus-boundary 165851453a07778287451e069d731af0af388ecfcbf57e8926151643f24fcb0f Create the standard empty JSON map.
        fn empty() -> Rows {
            Rows::new()
        }
        // verus-boundary 2240ccd588e881d62bfd960f76582f86bb89a1f98333f9dec54ca6dd5f74905d Extract one recursively decoded string and value pair or the original serde error from the finite input.
        fn next_field(&mut self) -> std::result::Result<Option<(String, Value)>, A::Error> {
            self.next_entry()
                .map(|entry| entry.map(|(name, Checked(value))| (name, value)))
        }
        // verus-boundary 75d1453b416e3ab95c326496b0c92ccd7e9ad4f5b368fe3f5a59c92b0c298580 Use the replacement flag returned by the standard JSON map insertion for this exact name.
        fn replace(values: &mut Rows, key: String, value: Value) -> bool {
            values.insert(key, value).is_some()
        }
    }

    impl<'de, A: serde::de::SeqAccess<'de>> Elements<'de, Value, A::Error> for A {
        // verus-boundary 5904d11f19d270ed9de85d09f2158d91ff8b3bf486ad125828820a3d2b0cf8be Extract one recursively decoded element or error from the finite serde sequence.
        fn element(&mut self) -> std::result::Result<Option<Value>, A::Error> {
            self.next_element().map(|v| v.map(|Checked(value)| value))
        }
    }

    struct CatalogReader;
    impl<'de> serde::de::Visitor<'de> for CatalogReader {
        type Value = Checked;
        // verus-boundary 1858eabfed4f8564fab1c3514741dc71a19bf5a744b9794881849e14d5ddea2e Print the original serde type diagnostic.
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("compiler catalog with unique fields")
        }
        // verus-boundary 53a5353e54f0b405cfa87a5f2b8adddc068a2498af407cb82da789beaf511415 Copy a UTF-8 string from serde into its JSON representation.
        fn visit_str<E>(self, value: &str) -> std::result::Result<Checked, E> {
            Ok(Checked(Value::String(value.to_owned())))
        }
        // verus-boundary afcd572ebb26d09e071f148547c6a4b57bd1faa18f122d671598436099cbbff4 Wrap the ordered output of read_elements in the original JSON array.
        fn visit_seq<A: serde::de::SeqAccess<'de>>(
            self,
            mut seq: A,
        ) -> std::result::Result<Checked, A::Error> {
            Ok(Checked(Value::Array(read_elements::<Value, A::Error, A>(
                &mut seq,
            )?)))
        }
        // verus-boundary 0f572993edd1836d664cb19614bae58b6215a9fd51b69e11e11918d068a08e25 Map read_fields output to an object or the original serde diagnostic. Keep the duplicate-field diagnostic distinct from input errors.
        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> std::result::Result<Checked, A::Error> {
            match read_fields::<Value, A::Error, A>(&mut map) {
                Ok(values) => Ok(Checked(Value::Object(values))),
                Err(ReadError::Malformed(e)) => Err(e),
                Err(ReadError::Duplicate) => {
                    Err(serde::de::Error::custom("duplicate compiler catalog field"))
                }
            }
        }
    }

    // verus-boundary 5bbdef7477ce95c9cebf586e9d6dc59d7c928b4a3e25cabe450ffc29484b300d Decode a complete JSON slice through Checked, including the serde trailing-input check.
    fn decode(bytes: &[u8]) -> Result<Value> {
        Ok(serde_json::from_slice::<Checked>(bytes)?.0)
    }

    #[derive(Default)]
    struct Sources {
        catalogs: Vec<Value>,
        archives: BTreeMap<String, Value>,
    }

    // verus-boundary aadde0aacb6443f2cbfebc45dce451646739f0365eae4443d06f4f237ba58e6a Borrow the UTF-8 view of the exact 64 lowercase ASCII digest bytes selected by address_bytes.
    fn address<'a>(name: &'a str, prefix: &str, suffix: &str) -> Option<&'a str> {
        std::str::from_utf8(address_bytes(
            name.as_bytes(),
            prefix.as_bytes(),
            suffix.as_bytes(),
        )?)
        .ok()
    }

    impl Listing for Value {
        // verus-boundary 2aec64caefa3a71f3d0f002cad2d2c8fa14d58cf1d1b97cf4cc7977a300af5ab Observe the optional JSON id, sha256 and unsigned byte count, representing a missing size by zero.
        fn fields(&self) -> (Option<&str>, Option<&str>, u64) {
            (
                self["id"].as_str(),
                self["sha256"].as_str(),
                self["bytes"].as_u64().unwrap_or(0),
            )
        }
        // verus-boundary 7cf7ef9500314ac1eda73e397ab220b97588389b0f54323f258f7c22fcc23c9b Create an empty standard BTreeSet of borrowed catalog ids.
        fn start<'a>() -> Seen<'a> {
            BTreeSet::new()
        }
        // verus-boundary bf1969e7ffabcf7ebb1133c33bf6edcbfb2b6191a662706a0c026ac2d87d25c8 Observe BTreeSet insertion and novelty with string-content ordering.
        fn mark<'a>(seen: &mut Seen<'a>, id: &'a str) -> bool {
            seen.insert(id)
        }
    }

    impl Checkpoint for Value {
        // verus-boundary bdd7bf1788f77b001715fec8e54dc6d003e81ed88b899218680eaec9651b0db4 Observe standard BTreeMap emptiness.
        fn empty(archives: &Archives<Value>) -> bool {
            archives.is_empty()
        }
        // verus-boundary 1f3b383f9840a5a14eeabf1e2956036a587697c70cfcfa9ef09c4cc3875fbde2 Use std entry insertion for the first archive only, projecting the original JSON digest and byte count into the actions-cache row.
        fn record(&self, archives: &mut Archives<Value>, id: &str) {
            archives.entry(id.to_owned()).or_insert_with(
                || json!({"version":"actions-cache","sha256":self["sha256"],"bytes":self["bytes"]}),
            );
        }
    }

    struct ActionCatalogs;
    impl Reader<Value, Box<dyn std::error::Error>> for ActionCatalogs {
        // verus-boundary b491114a70abfbf61fb2318f26d43c1ebc53cb8fda675893b3d5437a9a835cc9 Fetch the specified immutable cache object and pass a present byte slice to decode, preserving the transport and decoder errors.
        fn read(&mut self, id: &str, size: u64) -> Result<Option<Value>> {
            cache_catalog(id, size)?
                .map(|bytes| decode(&bytes))
                .transpose()
        }
    }

    impl Sources {
        // verus-boundary 5b19e67008c1b423ffc031fc706157ff7711927fa7f0f0b997cb20b42d58b265 Use compiler_inventory and inventory at the original command boundary. Pass the JSON arrays to record_units and catalog_order, wrap catalog listing in catalog_if_needed and pass valid entries to download.
        fn actions(&mut self) -> Result<()> {
            let units = compiler_inventory("unit")?;
            inventory(&units)?;
            let present = record_units(
                units.as_array().ok_or("missing compiler units")?,
                &mut self.archives,
            )?;
            let Some(catalogs) = catalog_if_needed(present, || compiler_inventory("catalog"))
            else {
                return Ok(());
            };
            let catalogs = catalogs?;
            let ordered = catalog_order(catalogs.as_array().ok_or("missing compiler catalogs")?)?;
            download(&mut ActionCatalogs, &ordered, &mut self.catalogs)
        }

        // verus-boundary ed7caa8a3fe53b70bdf8a46c1ad23807c44cb60c19c53ed9206ae2104a0610f6 Extract the Release digest, size and two addresses, route read_bytes through asset and record its catalog or first BTreeMap archive entry using the original JSON fields.
        fn release(&mut self, version: &str, name: &str, row: &Value) -> Result<()> {
            let raw = row["digest"].as_str().unwrap_or_default();
            let sha = raw.strip_prefix("sha256:").unwrap_or(raw);
            let bytes = row["size"].as_u64().unwrap_or(0);
            match asset(
                address(name, "compiler-units-", ".json"),
                address(name, "compiler-unit-", ".tar.gz"),
                sha,
                bytes,
                || read_bytes(row).and_then(|bytes| decode(&bytes)),
            ) {
                Asset::Unrelated => {}
                Asset::BadCatalog => return Err("invalid compiler unit catalog".into()),
                Asset::Catalog(value) => self.catalogs.push(value?),
                Asset::Unit(id) => {
                    self.archives
                        .entry(id.to_owned())
                        .or_insert_with(|| json!({"version":version,"sha256":sha,"bytes":bytes}));
                }
            }
            Ok(())
        }
    }

    pub(crate) use super::units;
    impl Catalog for Value {
        type Fault = Box<dyn std::error::Error>;
        type Table = Rows;
        // verus-boundary ddfe562f545250a286fcc15b171231bbdb114926328da1cd58d518154f45a27f Convert the original static diagnostic to the runtime boxed error.
        fn error(reason: &'static str) -> Self::Fault {
            reason.into()
        }
        // verus-boundary 9955cdf366fcca0cdad8ba35f0d46d2cbfbead048a30db73d9229107de8d1b52 Borrow the value at a serde_json string index, using JSON null on absence.
        fn get_field<'a>(&'a self, name: &str) -> &'a Self {
            &self[name]
        }
        // verus-boundary 5dfbbfc86e57d1566e500706a70516686a9be8c8cc6391468554f8edfe251f7b Observe the optional string exposed by serde_json without coercion.
        fn string(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 2064ad206fa58bbe71f0464f8ce30ae630e586206d8745ea4f76254e144dcfea Borrow a JSON object and use the standard ascending sort on the member names of its key/value pairs.
        fn pairs(&self) -> Option<Pairs<'_, Self>> {
            let mut pairs = self.as_object()?.iter().collect::<Vec<_>>();
            pairs.sort_unstable_by_key(|(n, _)| *n);
            Some(pairs)
        }
        // verus-boundary 6de3b33450de15fe010a0ce9d857a61d08998415cc493cd6271a1bf210239415 Serialize the supplied domain, mathlib value and ordered pairs and return the wire fingerprint or its error.
        fn legacy_key(&self, tag: &str, pairs: &Pairs<Self>) -> Result<String> {
            fingerprint(&json!([tag, self, pairs]))
        }
        // verus-boundary 11ef52562a65a2be288d2e2f1c8f5543ae26e7e12aed0e6d909d8a7ab8c148c4 Serialize the supplied domain, mathlib value, ordered pairs and context and return the wire fingerprint or its error.
        fn coherent_key(&self, tag: &str, pairs: &Pairs<Self>, ctx: &str) -> Result<String> {
            fingerprint(&json!([tag, self, pairs, ctx]))
        }
        // verus-boundary 00191ea62f659dcca5de4e1465e99ffae4b5da48af1d0791bc2e3acd5ae13f75 Serialize the keys of the supplied pairs in order as members, with an empty dependency array.
        fn members(pairs: &Pairs<Self>) -> Self {
            let members = pairs.iter().map(|(name, _)| *name).collect::<Vec<_>>();
            json!({"members":members,"deps":[]})
        }
        // verus-boundary 5ff3d125265180011a06f2cdc36f3d0e4f5a97cd7946ce5e3ece6c7f8bba9702 Serialize the same members with the supplied context and exact dependency JSON value.
        fn with_deps(pairs: &Pairs<Self>, ctx: &str, deps: &Self) -> Self {
            let mut unit = Self::members(pairs);
            unit["context"] = json!(ctx);
            unit["deps"] = deps.clone();
            unit
        }
        // verus-boundary 577c5e9f09c02247785b74e7443179c328e63a5db4c1b243cd06c583c7616392 Allocate the empty serde_json object map.
        fn new_rows() -> Rows {
            Rows::new()
        }
        // verus-boundary bc60f237ce12b13d6e0c3e41296a94259b3c292c0d5d5f5e09d669dff252edbf Insert one JSON value under the owned copy of the supplied string key.
        fn write(rows: &mut Rows, key: &String, v: Self) {
            rows.insert(key.clone(), v);
        }
    }
    impl<'a> CatalogIter<'a> for Value {
        type Iter = serde_json::map::Iter<'a>;
        // verus-boundary 070f59c958005961e3f42567049533860a0e16804339c9f61434c97ba09809bd Observe the optional serde_json object iterator in map order without materializing the catalog.
        fn iter_rows(&'a self) -> Option<Self::Iter> {
            self.as_object().map(Rows::iter)
        }
        // verus-boundary 8d5788e22699561922fb22d496a37f2c411302eea222ced75f6e9332b162feaf Advance the serde_json iterator by one key/value pair.
        fn next(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
    }

    impl Inputs for Value {
        // verus-boundary 3100da0050f8d22cbeb2d5b8ae6c31b4b95d8847e0c528ef6aaec2bbcf31c4ff Borrow the serde_json member array as an ordered slice.
        fn array(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 9caa1b50fbdf1eee50bb8b754312e13dc31a84306eff4651d673e71d18a5afaf Allocate the empty standard ordered map of requested inputs.
        fn start_cold<'a>() -> Cold<'a> {
            BTreeMap::new()
        }
        // verus-boundary a26cda667a558e86373b3a73d2cba93a06bfc7c90d6957b6554ee60146de8a0b Insert a name and borrowed key into the standard map and report replacement.
        fn add<'a>(cold: &mut Cold<'a>, name: &str, key: &'a str) -> bool {
            cold.insert(name.to_owned(), key).is_some()
        }
        // verus-boundary 8d105992168a0fe485b068a480c3610654b3f7ed2b6f827d1fb8606b7e241432 Read the serde_json object discriminant.
        fn is_map(&self) -> bool {
            self.is_object()
        }
        // verus-boundary 66defa9f29bfad40661116482dd17917537734aa5f68ac25d9bf71e7fe83c243 Observe the standard map emptiness predicate.
        fn none(cold: &Cold) -> bool {
            cold.is_empty()
        }
    }

    // verus-boundary 52080e6fc40bc3718712c96e4cdb3ae0d35267218577cd1fb046a6c82c4958db Supply the real Actions and Release readers to read_sources and preserve their original transport and decoding errors.
    pub(crate) fn recover(request: Value) -> Result<Value> {
        recover_from(request, |plan| {
            read_sources(
                || {
                    let mut sources = Sources::default();
                    sources.actions()?;
                    Ok(sources)
                },
                |mut sources| {
                    compiler_assets(plan, |v, n, a| sources.release(v, n, a))?;
                    Ok(sources)
                },
            )
        })
    }
    // verus-boundary 59c7ddc2d5993d8cf8d876c760ad16dc02a7eb62a1861d9d51d235a8f07a5508 Take the schedule JSON value and borrow plan, then wire the loader to load_inputs and pass its result and the schedule to resume with apply_sources.
    fn recover_from(
        mut request: Value,
        load: impl FnOnce(&Value) -> Result<Sources>,
    ) -> Result<Value> {
        let schedule = request["schedule"].take();
        let plan = &request["plan"];
        let read = load_inputs(plan, &schedule, || load(plan));
        resume(schedule, read, apply_sources)
    }

    impl Owners for Value {
        // verus-boundary c51cf1775af8d24762baba3f387e44892dfda8c9e8d6056810c4deb2bbef9571 Look up the requested borrowed key in the standard map by member name.
        fn wanted<'a>(cold: &Cold<'a>, name: &String) -> Option<&'a str> {
            cold.get(name).copied()
        }
        // verus-boundary d7a6b1122607c724f880af4ba40f7b9321a625ef4d50842b07fdb86cf647f6b1 Borrow the previous owner by JSON member name with null on absence.
        fn previous<'a>(&'a self, name: &String) -> &'a Self {
            &self["owners"][name]
        }
        // verus-boundary be6cd832addd60439762d8b8a2e23a9d7c8f8a99122c0859a799275c784226c6 Observe standard set membership by string content.
        fn taken(taken: &Taken, name: &String) -> bool {
            taken.contains(name)
        }
        // verus-boundary f8e09386883f8262779ff07ebd67092177924aec900c170214a8140c7e171874 Insert the original member name into the standard set.
        fn remember(taken: &mut Taken, name: &String) {
            taken.insert(name.clone());
        }
        // verus-boundary 01daf8382d86ac81a66ac10a6ec7da70cd7ba4bc64a3fdb8914a0410b82c8c6b Clone the JSON value without modification.
        fn copy_value(&self) -> Self {
            self.clone()
        }
        // verus-boundary 7a956b36f96d181eeeeac0c7603ae98e632b4e77209c4ad577f54c616c991bc2 Assign the owner string to the named entry in the JSON owners object.
        fn own(&mut self, name: &String, owner: &str) {
            self["owners"][name] = json!(owner);
        }
    }

    impl Store for Value {
        // verus-boundary 4fe5a30379427c017aadd8c4d579db24fc7cd9b62e3faa964c17fb20483630bf Borrow the original std archive map iterator in key order.
        fn iter_archives<'a>(rows: &'a Archives<Self>) -> ArchiveIter<'a, Self> {
            rows.iter()
        }
        // verus-boundary 15c5374c4331db3925622c6f2589e7735fd63e3d6b1d02ef3fdf698aacd9e958 Advance the native archive iterator by one key and JSON value.
        fn next_archive<'a>(it: &mut ArchiveIter<'a, Self>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        // verus-boundary 2f995f3a218c8368f68b45e7aa41c0a0d00b8cf2c8b5b44de579b1a3cb11b18e Construct the empty std cache map.
        fn empty_cache() -> Cache {
            Cache::new()
        }
        // verus-boundary 15e19ef2f4eef3ab03d55910e73cd0144c77b81d3e2bfd1758b0610554c60755 Insert the owned copies of the observed id and digest in the std cache map.
        fn insert(cache: &mut Cache, id: &String, sha: &str) {
            cache.insert(id.clone(), sha.to_owned());
        }
    }

    impl Receipt for Value {
        type Choices = std::collections::btree_map::IntoIter<String, (String, String)>;
        // verus-boundary c487f62ec557a30368c532ae09cfcdcc34c3e5fe462fa8986a1c19c7276d487f Use std formatting for the original compiler archive name and its version-prefixed owner.
        fn labels(version: &str, key: &String) -> (String, String) {
            let asset = format!("compiler-unit-{key}.tar.gz");
            let owner = format!("{version}/{asset}");
            (asset, owner)
        }
        // verus-boundary 6fd9a7d41b70abdf356c5ce162f8384895646fc6a5a66d4bd0bd1fec19604bcc Read the archive by id from the original map. The empty physical inventory makes select return only ids from available.
        fn archive<'a>(archives: &'a Archives<Self>, id: &String) -> &'a Self {
            &archives[id]
        }
        // verus-boundary 4720d4ae00a63b4d26aedd8b5b24aef1824a9f4c0a413711e090dc31b47a4515 Serialize the archive with its verified asset, key, compiler kind and normalized members, preserving unrelated fields.
        fn receipt(&self, asset: String, key: String, members: &Self) -> Self {
            let mut row = self.clone();
            row["key"] = json!(asset);
            row["asset"] = json!(asset);
            row["fingerprint"] = json!(key);
            row["artifact_kind"] = json!("compiler");
            row["members"] = members.clone();
            row
        }
        // verus-boundary ba8060a7ef70fdbbd8ad4583148deeea80f8ba07d87d4a1a5958912acac71d38 Serialize the selected archive id as the cache_id JSON field.
        fn add_id(mut self, id: String) -> Self {
            self["cache_id"] = json!(id);
            self
        }
        // verus-boundary b9115cdc96063d57f57d823c4beda7a4db34a7164d3e40c7ab2318119623bc8f Write the supplied JSON receipt under its owner in the seed rows.
        fn record_row(&mut self, owner: &String, row: Self) {
            self["rows"][owner] = row;
        }
        // verus-boundary d4dea4b193972db42f68b788fb8e4611d405e6e53dd38cf535fcb9e96babee9b Invoke compiler_receipts::select with the original normalized DAG, filtered cache and empty physical inventory and expose its ordered result or first error.
        fn choices(dag: &Self, cache: &Cache) -> Result<Self::Choices> {
            Ok(select(dag, cache, &Physical::default())?.into_iter())
        }
        // verus-boundary 3fe773424803364bbd0ca397edafc0819ae48187fcb92c12b72db808c1f9cb71 Consume one key, id and digest from the native selected-receipts iterator.
        fn chosen(it: &mut Self::Choices) -> Option<(String, (String, String))> {
            it.next()
        }
    }

    impl Project for Value {
        type Queue = std::vec::IntoIter<Value>;
        // verus-boundary f243f979e1e5b3879d1e76e461d11e83ce2489a6d919c7aaed408febd1ff5034 Use stable slice sorting with the proved linked_catalog predicate, then consume the resulting vector without cloning any catalog.
        fn ordered_catalogs(mut catalogs: Vec<Self>) -> Self::Queue {
            catalogs.sort_by_key(|c| !linked_catalog(c));
            catalogs.into_iter()
        }
        // verus-boundary bceffd8dce27257dd8195c61d69ecbaa2f61015c6e0b563d502cfc0c583408f6 Consume a single catalog from the native ordered iterator.
        fn pop_catalog(it: &mut Self::Queue) -> Option<Self> {
            it.next()
        }
        // verus-boundary c4c729116c1ebfdb735b99522990c622749ca1a7cb26364a51fe2d49682d1556 Serialize the normalized unit map under compiler_dag.units for the existing selector.
        fn make_dag(rows: Rows) -> Self {
            json!({"compiler_dag":{"units":rows}})
        }
        // verus-boundary 0ecae9151d4060f65c12152c2bc442e24ac414dc9ae6651c27160d0817fc31b2 Create an empty standard set of selected names.
        fn new_taken() -> Taken {
            Taken::new()
        }
        // verus-boundary 5c89f3d4e548f75ebf2dbede9ead9d926cf5e9cecfe1fea7d660ab06c1b89973 Report serde_json map emptiness.
        fn no_rows(rows: &Rows) -> bool {
            rows.is_empty()
        }
        // verus-boundary 7146bcf6cbe0e8f43ebf4af709812f1b4ce31262b6a33af19fdf5e4bc7646b7a Move the supplied JSON object into the fallbacks entry of the seed object.
        fn save_fallbacks(&mut self, rows: Rows) {
            self["fallbacks"] = Value::Object(rows);
        }
    }
    // verus-boundary 3c96e58a97ee021aef42c369c44ac17ffc5283565945d53675d5ce03c01b6ff0 Move the JSON seed map out of the schedule and pass the original catalogs, environment, available archive map and cold keys to restore_seeds, replacing only that map on success.
    fn apply_sources(
        mut schedule: Value,
        (mathlib, cold, sources): (&str, Cold<'_>, Sources),
    ) -> Result<Value> {
        let seeds = schedule["seeds"].take();
        let cache = available(&sources.archives);
        schedule["seeds"] = restore_seeds(
            seeds,
            sources.catalogs,
            mathlib,
            &cache,
            &sources.archives,
            &cold,
        )?;
        Ok(schedule)
    }

    // verus-boundary 57c5352c32f6b6fe1b69113b2d3325963147de06d201036b6fabc789e11abffe Read and decode the request from disk, forward to recover, and supply the original stdout and stderr formatting to emit with the standard ExitCode conversion.
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { recover(serde_json::from_slice(&fs::read(path)?)?) };
        ExitCode::from(emit(
            request(),
            |value| println!("{value}"),
            |e| eprintln!("compiler recovery: {e}"),
        ))
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn recovery_orders_catalogs_before_validation_and_preserves_untouched_fallbacks() {
            let req = json!({"plan":{"mathlib":"m","targets":{"A":{"key":"a"}}},"schedule":{
                "units":{"x":{"members":["A"]}},"seeds":{"owners":{},"rows":{},"fallbacks":{"old":"earlier"}}}});
            let recover = |catalogs| {
                recover_from(req.clone(), |_| {
                    Ok(Sources {
                        catalogs,
                        archives: Archives::new(),
                    })
                })
            };
            let unrelated = json!({"mathlib":"foreign","units":false});
            let empty = json!({"mathlib":"m","units":{}});
            assert_eq!(
                recover(vec![unrelated.clone(), empty]).unwrap(),
                req["schedule"]
            );
            let early = json!({"mathlib":"m","units":[]});
            let linked = json!({"mathlib":"m","format":V3,"units":{"x":{"inputs":{}}}});
            let absent = json!({"format":V3});
            assert_eq!(
                recover(vec![
                    unrelated,
                    early.clone(),
                    linked.clone(),
                    absent.clone()
                ])
                .unwrap_err()
                .to_string(),
                "missing checkpoint context"
            );
            assert_eq!(
                recover(vec![early.clone(), absent, linked])
                    .unwrap_err()
                    .to_string(),
                "missing catalog mathlib"
            );
            assert_eq!(
                recover(vec![early]).unwrap_err().to_string(),
                "invalid checkpoint units"
            );
        }

        #[test]
        fn available_and_selected_require_positive_size_and_known_dependencies() {
            let digest = "e".repeat(64);
            let archives = Archives::from([
                ("x".to_owned(), json!({"sha256":digest,"bytes":1})),
                ("y".to_owned(), json!({"sha256":"e".repeat(63),"bytes":3})),
                ("z".to_owned(), json!({"sha256":digest,"bytes":0})),
                ("w".to_owned(), json!({"sha256":digest,"bytes":"5"})),
                ("a".to_owned(), json!({"bytes":5})),
            ]);
            let cache = available(&archives);
            assert_eq!(cache, Cache::from([("x".to_owned(), digest)]));
            let mut claims = Claims {
                seeds: json!({"owners":{},"rows":{}}),
                taken: Taken::new(),
                fallbacks: Rows::new(),
            };
            let mut check = |deps: Value| {
                selected_receipts(
                    &json!({}),
                    &json!({"compiler_dag":{"units":{"x":{"members":["A"],"deps":deps}}}}),
                    &cache,
                    &archives,
                    &Cold::new(),
                    false,
                    &mut claims,
                )
                .unwrap_err()
                .to_string()
            };
            assert_eq!(check(json!(["unknown"])), "invalid compiler dependency");
            assert_eq!(check(json!(["x"])), "compiler dependency cycle");
            assert_eq!(check(json!([])), "missing compiler version");
            assert_eq!(claims.seeds, json!({"owners":{},"rows":{}}));
        }

        #[test]
        fn member_selection_checks_only_wanted_inputs_and_retains_first_owner() {
            let cold = Cold::from([("B".to_owned(), "b"), ("Z".to_owned(), "z")]);
            let mut claims = Claims {
                seeds: json!({"owners":{"B":"prior"},"rows":{}}),
                fallbacks: Rows::new(),
                taken: Taken::new(),
            };
            let coherent = json!({"inputs":{"A":34,"B":"b"}});
            assert!(
                !claim_members(&json!({"B":"b"}), &cold, false, "legacy", &mut claims).unwrap()
            );
            assert!(claim_members(&coherent, &cold, true, "first", &mut claims).unwrap());
            assert!(!claim_members(&coherent, &cold, true, "later", &mut claims).unwrap());
            assert_eq!(claims.seeds["owners"], json!({"B":"first"}));
            assert_eq!(claims.fallbacks["B"], "prior");
            assert_eq!(claims.taken, Taken::from(["B".to_owned()]));
            for (row, message) in [
                (json!({}), "invalid checkpoint inputs"),
                (json!({"inputs":{"B":null}}), "invalid compiler input"),
            ] {
                assert_eq!(
                    claim_members(&row, &cold, true, "bad", &mut claims)
                        .unwrap_err()
                        .to_string(),
                    message
                );
            }
        }

        #[test]
        fn middle_eviction_keeps_unrelated_and_prior_receipts() {
            use sha2::{Digest, Sha256};
            let hash = |wire: Value| format!("{:x}", Sha256::digest(wire.to_string().as_bytes()));
            let context = "c".repeat(64);
            let sha = "d".repeat(64);
            let mut units = Rows::new();
            let mut archives = BTreeMap::new();
            let mut keys = Vec::new();
            let mut ids = Vec::new();
            let mut targets = Rows::new();
            for (name, parent) in [
                ("A", None),
                ("B", Some(0usize)),
                ("C", Some(1)),
                ("D", None),
            ] {
                let input = name.to_lowercase();
                targets.insert(name.into(), json!({"key":input}));
                let key = hash(json!([
                    "lean-compiler-unit-v3",
                    "m",
                    [[name, input]],
                    context
                ]));
                let deps = parent.map(|p| json!([keys[p]])).unwrap_or(json!([]));
                let parents = parent
                    .map(|p| json!([[keys[p], ids[p], sha]]))
                    .unwrap_or(json!([]));
                let id = hash(json!(["lean-compiler-checkpoint-v3", key, parents]));
                archives.insert(
                    id.clone(),
                    json!({"version":"actions-cache","bytes":1,"sha256":sha}),
                );
                units.insert(
                    key.clone(),
                    json!({"inputs":{(name):input},"context":context,"deps":deps}),
                );
                keys.push(key);
                ids.push(id);
            }
            let catalog = json!({"mathlib":"m","format":V3,"units":units});
            let mut request = json!({"plan":{"mathlib":"m","targets":targets},
                "schedule":{"units":{"unit":{"members":["A","B","C","D"]}},
                    "seeds":{"owners":{"B":"old/b"},"rows":{"old/b":{"prior":true}}},"done":["shard"]}});
            for case in [
                "complete",
                "missing",
                "bad-size",
                "bad-digest",
                "different-input",
            ] {
                let mut candidates = archives.clone();
                match case {
                    "missing" => {
                        candidates.remove(&ids[1]);
                    }
                    "bad-size" => candidates.get_mut(&ids[1]).unwrap()["bytes"] = json!(0),
                    "bad-digest" => {
                        candidates.get_mut(&ids[1]).unwrap()["sha256"] = json!("X".repeat(64))
                    }
                    "different-input" => request["plan"]["targets"]["B"]["key"] = json!("changed"),
                    _ => {}
                }
                let schedule = recover_from(request.clone(), |_| {
                    Ok(Sources {
                        catalogs: vec![catalog.clone()],
                        archives: candidates,
                    })
                })
                .unwrap();
                assert_eq!(schedule["units"], request["schedule"]["units"]);
                assert_eq!(schedule["done"], json!(["shard"]));
                let seeds = &schedule["seeds"];
                assert_eq!(seeds["rows"]["old/b"], json!({"prior":true}));
                for (i, name) in ["A", "B", "C", "D"].iter().enumerate() {
                    let owner = format!("actions-cache/compiler-unit-{}.tar.gz", keys[i]);
                    let present = match i {
                        1 => case == "complete",
                        2 => case == "complete" || case == "different-input",
                        _ => true,
                    };
                    if present {
                        assert_eq!(seeds["owners"][*name], owner);
                        assert_eq!(seeds["rows"][&owner]["cache_id"], ids[i]);
                        assert_eq!(seeds["rows"][&owner]["members"], json!([name]));
                    } else {
                        assert!(seeds["rows"].get(&owner).is_none());
                        assert_eq!(
                            seeds["owners"][*name],
                            if i == 1 { json!("old/b") } else { Value::Null }
                        );
                    }
                }
                if case == "complete" {
                    assert_eq!(seeds["fallbacks"], json!({"B":"old/b"}));
                } else {
                    assert!(seeds.get("fallbacks").is_none());
                }
            }
        }

        #[test]
        fn coherent_precedes_legacy_without_replacing_an_earlier_winner() {
            let mut archives = BTreeMap::new();
            let mut catalogs = vec![json!({"mathlib":"other","units":false})];
            let mut owners = Vec::new();
            for (n, context) in ["", "1", "2"].into_iter().enumerate() {
                let pairs = json!([["A", "a"], ["B", "b"], ["C", "c"]]);
                let inputs = json!({"A":"a","B":"b","C":"c"});
                let (key, id, row) = if context.is_empty() {
                    let key = fingerprint(&json!(["lean-compiler-unit-v2", "m", pairs])).unwrap();
                    (key.clone(), key, inputs)
                } else {
                    let ctx = context.repeat(64);
                    let key =
                        fingerprint(&json!(["lean-compiler-unit-v3", "m", pairs, ctx])).unwrap();
                    let id = fingerprint(&json!(["lean-compiler-checkpoint-v3", key, []])).unwrap();
                    (key, id, json!({"context":ctx,"deps":[],"inputs":inputs}))
                };
                let version = format!("r{n}");
                owners.push(format!("{version}/compiler-unit-{key}.tar.gz"));
                archives.insert(
                    id,
                    json!({"version":version,"bytes":2,"sha256":"a".repeat(64)}),
                );
                catalogs.push(json!({"format":if n==0 {"legacy"} else {V3},"mathlib":"m","units":{(key):row}}));
            }
            let req = json!({"plan":{"mathlib":"m","targets":{"A":{"key":"a"},"B":{"key":"b"},"C":{"key":"different"}}},
                "schedule":{"units":{"u":{"members":["A","B","C"]}},"seeds":{"owners":{"B":"old"},"rows":{"old":{}}}}});
            for last in [2, 4] {
                let got = recover_from(req.clone(), |_| {
                    Ok(Sources {
                        catalogs: catalogs[..last].to_vec(),
                        archives: archives.clone(),
                    })
                })
                .unwrap();
                let seeds = &got["seeds"];
                let winner = &owners[usize::from(last == 4)];
                assert_eq!(seeds["owners"]["A"], *winner);
                assert_eq!(seeds["rows"].as_object().unwrap().len(), 2);
                assert_eq!(seeds["rows"][winner]["members"], json!(["A", "B", "C"]));
                assert_eq!(seeds["rows"][winner].get("cache_id").is_some(), last == 4);
                assert!(seeds["owners"]["C"].is_null());
                if last == 4 {
                    assert_eq!(seeds["owners"]["B"], *winner);
                    assert_eq!(seeds["fallbacks"], json!({"B":"old"}));
                } else {
                    assert_eq!(seeds["owners"]["B"], "old");
                    assert!(seeds["fallbacks"].is_null());
                }
            }
        }

        #[test]
        fn actions_then_release_stop_at_the_first_failure() {
            let mut seen = Vec::new();
            let read = read_sources(
                || {
                    seen.push("cache");
                    Err::<u64, _>("first")
                },
                |_| panic!("unexpected release"),
            );
            assert_eq!(read, Err("first"));
            assert_eq!(seen, ["cache"]);
            for fail in [false, true] {
                let out = read_sources(
                    || Ok(vec![1]),
                    |mut prior| {
                        assert_eq!(prior, [1]);
                        prior.push(2);
                        if fail { Err("second") } else { Ok(prior) }
                    },
                );
                assert_eq!(out, if fail { Err("second") } else { Ok(vec![1, 2]) });
            }
        }
        #[test]
        fn recovery_exit_only_writes_the_selected_stream() {
            for result in [Ok("schedule"), Err("missing compiler input")] {
                let mut out = Vec::new();
                let mut err = Vec::new();
                let code = emit(result, |v| out.push(v), |e| err.push(e));
                assert_eq!(code, u8::from(result.is_err()));
                assert_eq!(out, result.ok().into_iter().collect::<Vec<_>>());
                assert_eq!(err, result.err().into_iter().collect::<Vec<_>>());
            }
        }
        #[test]
        fn cold_schedule_checks_the_first_member_error_before_any_read() {
            let plan = json!({"mathlib":"m","targets":{"A":{"key":"a"},"B":{"key":"b"}}});
            let no_read = |_: &Value| -> Result<Sources> { panic!("unnecessary recovery read") };
            let bad = |p: &Value, s: &Value| {
                recover_from(json!({"plan":p,"schedule":s}), no_read)
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(bad(&json!({}), &json!({})), "missing mathlib");
            assert_eq!(
                bad(&plan, &json!({"units":[]})),
                "invalid compiler schedule"
            );
            for (row, error) in [
                (json!({}), "invalid compiler members"),
                (json!({"members":[true,"A"]}), "invalid compiler member"),
                (json!({"members":["unknown","A"]}), "missing compiler input"),
                (
                    json!({"members":["A","unknown"]}),
                    "duplicate compiler member",
                ),
                (json!({"members":["B","B"]}), "duplicate compiler member"),
                (json!({"members":["B"]}), "missing seed maps"),
            ] {
                let schedule =
                    json!({"units":{"a":{"members":["A"]},"b":row},"seeds":{"owners":{}}});
                assert_eq!(bad(&plan, &schedule), error);
            }
            let empty = json!({"units":{"empty":{"members":[]}},"receipt":["kept"]});
            assert_eq!(
                recover_from(json!({"plan":plan,"schedule":empty}), no_read).unwrap(),
                empty
            );
            let s = json!({"units":{"a":{"members":["A"]}},"seeds":{"rows":{}}});
            assert_eq!(bad(&plan, &s), "missing seed maps");
        }

        #[test]
        fn cold_schedule_preserves_target_keys_and_load_failure() {
            let plan = json!({"mathlib":"pinned","targets":{"A":{"key":"x"},"B":{"key":"y"},"W":{"key":"warm"}}});
            let schedule = json!({"units":{"0":{"members":["B"]},"2":{"members":["A"]}},"seeds":{"owners":{"A":"old"},"rows":{}}});
            let (env, cold, value) = load_inputs(&plan, &schedule, || Ok(23)).unwrap().unwrap();
            assert_eq!(env, "pinned");
            assert_eq!(cold, BTreeMap::from([("A".into(), "x"), ("B".into(), "y")]));
            assert_eq!(value, 23);
            let mut calls = 0;
            let error = recover_from(json!({"plan":plan,"schedule":schedule}), |given| {
                calls += 1;
                assert_eq!(given, &plan);
                Err("catalog deadline".into())
            })
            .unwrap_err();
            assert_eq!(error.to_string(), "catalog deadline");
            assert_eq!(calls, 1);
        }

        #[test]
        fn catalog_addresses_separate_v1_v2_and_coherent_units() {
            use sha2::{Digest, Sha256};
            let hash = |wire: &str| format!("{:x}", Sha256::digest(wire.as_bytes()));
            let old = hash(r#"["lean-compiler-unit-v1","m",[["A","a"],["Z","z"]]]"#);
            let stable = hash(r#"["lean-compiler-unit-v2","m",[["A","a"],["Z","z"]]]"#);
            let context = "a".repeat(64);
            let current = hash(&format!(
                r#"["lean-compiler-unit-v3","m",[["A","a"],["Z","z"]],"{context}"]"#
            ));
            let inputs = json!({"Z":"z","A":"a"});
            let legacy =
                json!({"mathlib":"m","units":{(old.clone()):inputs,(stable.clone()):inputs}});
            let normalized = units(&legacy, false).unwrap();
            assert_eq!(
                Value::Object(normalized),
                json!({(stable.clone()):{"members":["A","Z"],"deps":[]}})
            );
            let row = json!({"inputs":inputs,"deps":["z","a","z"],"context":context});
            let mut catalog = json!({"mathlib":"m","units":{(current.clone()):row}});
            assert_eq!(
                Value::Object(units(&catalog, true).unwrap()),
                json!({(current.clone()):{"members":["A","Z"],"deps":["z","a","z"],"context":context}})
            );
            for bad in [old.clone(), stable.clone()] {
                assert_eq!(
                    units(&json!({"mathlib":"m","units":{(bad):row}}), true)
                        .unwrap_err()
                        .to_string(),
                    "compiler unit inputs differ from catalog"
                );
            }
            catalog["units"][&current]["context"] = json!("b".repeat(64));
            assert_eq!(
                units(&catalog, true).unwrap_err().to_string(),
                "compiler unit inputs differ from catalog"
            );
            assert_eq!(
                units(&json!({"mathlib":"m","units":{(current):inputs}}), false)
                    .unwrap_err()
                    .to_string(),
                "compiler unit inputs differ from catalog"
            );
        }

        #[test]
        fn catalog_first_malformed_row_stops_before_following_rows() {
            assert!(units(&json!({"units":{}}), true).unwrap().is_empty());
            assert_eq!(
                units(&json!({"units":[]}), false).unwrap_err().to_string(),
                "invalid checkpoint units"
            );
            for (bad, error) in [
                (json!({"context":""}), "invalid checkpoint inputs"),
                (
                    json!({"inputs":{},"context":32}),
                    "missing checkpoint context",
                ),
                (
                    json!({"inputs":{},"context":"F".repeat(64)}),
                    "invalid checkpoint context",
                ),
                (
                    json!({"inputs":{},"context":"0".repeat(63)}),
                    "invalid checkpoint context",
                ),
                (
                    json!({"inputs":{},"context":"0".repeat(64)}),
                    "compiler unit inputs differ from catalog",
                ),
            ] {
                let input = json!({"mathlib":"m","units":{"A":bad,"Z":{"inputs":{},"context":"different"}}});
                assert_eq!(units(&input, true).unwrap_err().to_string(), error);
            }
        }
        #[test]
        fn action_catalog_requires_units_and_retains_first_metadata() {
            let mut archives = Archives::<Value>::new();
            let present = record_units(&[], &mut archives).unwrap();
            assert_eq!(
                catalog_if_needed(present, || -> bool { panic!("unnecessary listing") }),
                None
            );
            let id = "a".repeat(64);
            let old = "b".repeat(64);
            let rows = [
                json!({"id":id,"sha256":old,"bytes":9}),
                json!({"id":id,"sha256":"c".repeat(64),"bytes":11}),
            ];
            inventory(&json!(rows)).unwrap();
            let present = record_units(&rows, &mut archives).unwrap();
            assert_eq!(
                catalog_if_needed(present, || Err::<(), _>("transport")),
                Some(Err("transport"))
            );
            assert_eq!(
                archives[&id],
                json!({"version":"actions-cache","sha256":old,"bytes":9})
            );
            assert!(record_units(&[], &mut archives).unwrap());
            let bad = [json!({}), json!({"id":"unused"})];
            assert_eq!(
                record_units(&bad, &mut archives),
                Err("invalid compiler unit")
            );
            assert_eq!(archives.len(), 1);
        }

        #[test]
        fn every_catalog_is_checked_before_reversing_first_occurrences() {
            let a = "a".repeat(64);
            let b = "b".repeat(64);
            let first = json!({"id":a,"sha256":a,"bytes":5});
            let second = json!({"id":b,"sha256":b,"bytes":6});
            let duplicate = json!({"id":a,"sha256":a,"bytes":7});
            let mut rows = vec![first, second, duplicate];
            assert_eq!(
                catalog_order(&rows).unwrap(),
                [(a.as_str(), 5), (b.as_str(), 6)]
            );
            for (last, message) in [
                (
                    json!({"id":a,"sha256":b,"bytes":7}),
                    "invalid compiler cache catalog",
                ),
                (json!({"id":a}), "invalid catalog digest"),
                (json!({}), "invalid catalog id"),
            ] {
                rows[2] = last;
                assert_eq!(catalog_order(&rows), Err(message));
            }
        }

        #[test]
        fn catalog_download_skips_evicted_and_preserves_only_the_successful_prefix() {
            struct Cache {
                requests: Vec<(String, u64)>,
                fail: bool,
            }
            impl Reader<String, &'static str> for Cache {
                fn read(
                    &mut self,
                    id: &str,
                    size: u64,
                ) -> std::result::Result<Option<String>, &'static str> {
                    self.requests.push((id.to_owned(), size));
                    match id {
                        "gone" => Ok(None),
                        "middle" if self.fail => Err("damaged"),
                        _ => Ok(Some(id.to_owned())),
                    }
                }
            }
            for fail in [true, false] {
                let mut cache = Cache {
                    requests: Vec::new(),
                    fail,
                };
                let input = [("first", 1), ("middle", 2), ("gone", 3), ("last", 4)];
                let mut saved = vec!["existing".to_owned()];
                let result = download(&mut cache, &input, &mut saved);
                let calls: Vec<_> = input
                    .iter()
                    .rev()
                    .take(if fail { 3 } else { 4 })
                    .map(|(s, n)| (s.to_string(), *n))
                    .collect();
                assert_eq!(cache.requests, calls);
                if fail {
                    assert_eq!(result, Err("damaged"));
                    assert_eq!(saved, ["existing", "last"]);
                } else {
                    assert_eq!(result, Ok(()));
                    assert_eq!(saved, ["existing", "last", "middle", "first"]);
                }
            }
        }

        #[test]
        fn release_catalog_checks_before_read_and_first_archive_wins() {
            let hash = "b".repeat(64);
            let id = hash.as_str();
            let never = || -> u64 { panic!("read an invalid asset") };
            assert!(matches!(asset(None, None, id, 0, never), Asset::Unrelated));
            assert!(matches!(
                asset(Some(id), Some(id), "", 13, never),
                Asset::BadCatalog
            ));
            assert!(matches!(asset(None,Some(id),id,13,never),Asset::Unit(x) if x==id));
            assert!(matches!(
                asset(Some(id), None, id, 13, || Err::<u64, _>("decode")),
                Asset::Catalog(Err("decode"))
            ));
            let mut sources = Sources::default();
            let name = format!("compiler-unit-{id}.tar.gz");
            sources
                .release(
                    "original",
                    &name,
                    &json!({"size":43,"digest":format!("sha256:{id}")}),
                )
                .unwrap();
            sources
                .release("new", &name, &json!({"size":12,"digest":"other"}))
                .unwrap();
            assert_eq!(
                sources.archives[id],
                json!({"version":"original","sha256":id,"bytes":43})
            );
            sources
                .release("new", &format!("{name}.tmp"), &Value::Null)
                .unwrap();
            assert_eq!(sources.archives.len(), 1);
            assert!(sources.catalogs.is_empty());
        }

        #[test]
        fn catalog_stream_preserves_order_and_rejects_repeated_decoded_fields() {
            let raw = br#"{"units":{"second":{"deps":["z","a","z"]},"first":{}}}"#;
            assert_eq!(
                decode(raw).unwrap(),
                json!({"units":{"second":{"deps":["z","a","z"]},"first":{}}})
            );
            for raw in [
                r#"{"units":{},"units":{}}"#,
                r#"{"units":{"first":{"inputs":{"A":"bad","\u0041":"a"}}}}"#,
                r#"[{"a":"x","a":"x","later":false}]"#,
                r#"{"context":"x","context":"y","unfinished":"#,
            ] {
                let e = decode(raw.as_bytes()).unwrap_err().to_string();
                assert!(e.starts_with("duplicate compiler catalog field"), "{e}");
            }
            for text in [
                r#"["z",42]"#,
                r#"{"name":false}"#,
                r#"{"units":null}"#,
                r#"{} []"#,
                r#"{"key":"a","key":null}"#,
            ] {
                let e = decode(text.as_bytes()).unwrap_err().to_string();
                assert!(!e.contains("duplicate compiler catalog field"), "{e}");
            }
        }

        #[test]
        fn catalog_bounds_use_metadata_limit_and_only_lowercase_content_ids() {
            let id = "01abcdef".repeat(8);
            for size in [0, 1, 134217728, 134217729, 1073741824, u64::MAX] {
                assert_eq!(
                    catalog_address(id.as_bytes(), id.as_bytes(), size),
                    (1..=134217728).contains(&size)
                );
            }
            for bad in [
                id.to_uppercase(),
                id[1..].to_owned(),
                format!("{id}0"),
                format!("g{}", &id[1..]),
                format!("λ{}", &id[2..]),
            ] {
                assert!(!catalog_address(bad.as_bytes(), bad.as_bytes(), 1));
                assert!(
                    address(
                        &format!("compiler-units-{bad}.json"),
                        "compiler-units-",
                        ".json"
                    )
                    .is_none()
                );
            }
            assert!(!catalog_address(
                id.as_bytes(),
                "a".repeat(64).as_bytes(),
                1
            ));
            for (p, s) in [("compiler-units-", ".json"), ("compiler-unit-", ".tar.gz")] {
                let name = format!("{p}{id}{s}");
                assert_eq!(address(&name, p, s), Some(id.as_str()));
                assert_eq!(address(&format!("x{name}"), p, s), None);
                assert_eq!(address(&format!("{name}.part"), p, s), None);
            }
        }
    }
}
