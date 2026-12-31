//! Read import evidence without extracting archive paths into the checkout.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
use crate::publication_policy::{equal_bytes, lowercase_hex};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && !seen)
))]
fn selected_entry(regular: bool, seen: bool) -> bool {
    regular && !seen
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (valid_trace && claimed > 0 && claimed == verified)
))]
fn verified_module(valid_trace: bool, claimed: usize, verified: usize) -> bool {
    valid_trace && claimed > 0 && claimed == verified
}

const NIL: &str = "00000000000006bb";

#[cfg(verus_keep_ghost)]
verus! {
// JSON arrays are finite trees. Only their immediate children, not their
// validity as trace rows, are supplied by the adapter.
trait Trace: Sized {
    spec fn children(&self) -> Option<&[Self]>;
    spec fn string(&self) -> Option<&str>;
    spec fn height(&self) -> nat;
    fn array(&self) -> (a:Option<&[Self]>)
        ensures a == self.children(),
            a is Some ==> forall|i:int| 0 <= i < a.unwrap().len() ==>
                (#[trigger] a.unwrap()@[i].height()) < self.height();
    fn text(&self) -> (s:Option<&str>) ensures s == self.string();
}
spec fn lake_hash(bytes:Seq<u8>)->bool {
    &&& bytes.len()==16
    &&& forall|i:int| 0<=i<bytes.len() ==>
        (('0' as u8) <= (#[trigger] bytes[i]) <= ('9' as u8)
            || ('a' as u8) <= bytes[i] <= ('f' as u8))
}
spec fn fields<V:Trace>(v:&V)->Option<(&str,&V)> {
    match v.children() {
        Some(row) if row.len()==2 => match row@[0].string() {
            Some(name) => Some((name,&row@[1])),
            None => None,
        },
        _ => None,
    }
}
spec fn trace_rows<V:Trace>(v:&V)->Option<&[V]> {
    match v.children() {
        Some(rows) if forall|i:int| 0 <= i < rows.len() ==> (#[trigger] fields(&rows@[i])) is Some => Some(rows),
        _ => None,
    }
}
spec fn unique_field<V:Trace>(rows:Seq<V>, name:Seq<u8>, found:Option<&V>)->Option<&V>
    decreases rows.len()
{
    if rows.len()==0 { found }
    else { match fields(&rows[0]) {
        None => None,
        Some((key,value)) => if key.spec_bytes()!=name { unique_field(rows.drop_first(),name,found) }
            else if found is Some { None }
            else { unique_field(rows.drop_first(),name,Some(value)) },
    }}
}
spec fn lookup<V:Trace>(tree:&V, name:Seq<u8>)->Option<&V>{
    match trace_rows(tree) {
        Some(rows) => unique_field(rows@,name,None),
        None => None,
    }
}
spec fn nil<V:Trace>(v:&V)->bool {
    v.string() is Some && v.string().unwrap().spec_bytes()==NIL.spec_bytes()
}
spec fn no_content<V:Trace>(v:&V)->bool
    decreases v.height()
{
    nil(v) || match trace_rows(v) {
        None => false,
        Some(rows) => forall|i:int| 0<=i<rows.len() ==> {
            let f = #[trigger] fields(&rows@[i]);
            &&& f is Some
            &&& f.unwrap().1.height()<v.height()
            &&& no_content(f.unwrap().1)
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Trace: Sized {
    fn array(&self) -> Option<&[Self]>;
    fn text(&self) -> Option<&str>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok==lake_hash(s.spec_bytes())))]
fn hash(s: &str) -> bool {
    lowercase_hex(s.as_bytes(), 16)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out==fields(v), out is Some ==> out.unwrap().1.height() < v.height(),
))]
fn pair<V: Trace>(v: &V) -> Option<(&str, &V)> {
    let row = v.array()?;
    if row.len() != 2 {
        return None;
    }
    Some((row[0].text()?, &row[1]))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out==trace_rows(v),
    out is Some ==> forall|i:int| 0<=i<out.unwrap().len() ==>
        (#[trigger] out.unwrap()@[i].height()) < v.height(),
))]
fn pairs<V: Trace>(v: &V) -> Option<&[V]> {
    let rows = v.array()?;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=rows.len(), v.children()==Some(rows),
            forall|j:int| 0<=j<i ==> (#[trigger] fields(&rows@[j])) is Some,
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        if pair(&rows[i]).is_none() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(fields(&rows@[i as int]) is None);
                assert(!(forall|j:int| 0<=j<rows.len() ==> (#[trigger] fields(&rows@[j])) is Some));
                assert(trace_rows(v)==None);
            }
            return None;
        }
        i += 1;
    }
    Some(rows)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==lookup(tree,name.spec_bytes())))]
fn section<'a, V: Trace>(tree: &'a V, name: &str) -> Option<&'a V> {
    let rows = pairs(tree)?;
    let mut found = None;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(rows@.skip(0)==rows@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=rows.len(),
            unique_field(rows@.skip(i as int),name.spec_bytes(),found)==lookup(tree,name.spec_bytes()),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let (key, value) = pair(&rows[i])?;
        if equal_bytes(key.as_bytes(), name.as_bytes()) {
            if found.is_some() {
                return None;
            }
            found = Some(value);
        }
        i += 1;
    }
    found
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok==nil(v)))]
fn is_nil<V: Trace>(v: &V) -> bool {
    match v.text() {
        Some(s) => equal_bytes(s.as_bytes(), NIL.as_bytes()),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok==no_content(v), decreases v.height()))]
fn empty<V: Trace>(v: &V) -> bool {
    if is_nil(v) {
        return true;
    }
    let Some(rows) = pairs(v) else { return false };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=rows.len(), trace_rows(v)==Some(rows), !nil(v),
            forall|j:int| 0<=j<rows.len() ==> (#[trigger] rows@[j].height()) < v.height(),
            forall|j:int| 0<=j<i ==> {
                let f = #[trigger] fields(&rows@[j]);
                &&& f is Some
                &&& f.unwrap().1.height() < v.height()
                &&& no_content(f.unwrap().1)
            },
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        let Some((_, value)) = pair(&rows[i]) else { return false };
        if !empty(value) {
            return false;
        }
        i += 1;
    }
    true
}

const IMPORTS: &str = " transitive imports (";
const PUBLIC: &str = ":importArts";
const META: &str = ":importArts (meta)";
const ALL: &str = ":importAllArts";

#[cfg(verus_keep_ghost)]
verus! {
trait Import: Trace {
    spec fn stripped<'a>(s:&'a str,suffix:Seq<u8>)->Option<&'a str>;
    spec fn divided<'a>(s:&'a str,delimiter:Seq<u8>)->Option<(&'a str,&'a str)>;
    spec fn entry(name:&str,mode:&str,trans:&str,arts:&str)->Self;
    fn strip<'a>(s:&'a str,suffix:&str)->(out:Option<&'a str>)
        ensures out==Self::stripped(s,suffix.spec_bytes()),
            (out is Some)==(s.spec_bytes().len()>=suffix.spec_bytes().len() &&
                s.spec_bytes().skip(s.spec_bytes().len()-suffix.spec_bytes().len())==suffix.spec_bytes()),
            out is Some ==> s.spec_bytes()==out.unwrap().spec_bytes()+suffix.spec_bytes();
    fn split_last<'a>(s:&'a str,delimiter:&str)->(out:Option<(&'a str,&'a str)>)
        ensures out==Self::divided(s,delimiter.spec_bytes()),
            out is Some ==> s.spec_bytes()==out.unwrap().0.spec_bytes()+delimiter.spec_bytes()+out.unwrap().1.spec_bytes(),
            forall|i:int| 0 <= i && i+delimiter.spec_bytes().len()<=s.spec_bytes().len() &&
                (#[trigger] s.spec_bytes().subrange(i,i+delimiter.spec_bytes().len()))==delimiter.spec_bytes()
                ==> out is Some && i<=out.unwrap().0.spec_bytes().len();
    fn edge(name:&str,mode:&str,trans:&str,arts:&str)->(v:Self)
        ensures v==Self::entry(name,mode,trans,arts);
}

spec fn label_for(mode:Seq<u8>,modern:bool)->Option<&'static str>{
    if modern && mode=="public".spec_bytes() {Some(PUBLIC)}
    else if modern && mode=="meta".spec_bytes(){Some(META)}
    else if (modern && mode=="all".spec_bytes()) || (!modern && mode=="legacy".spec_bytes()){Some(ALL)}
    else {None}
}

spec fn named(name:Seq<u8>)->bool{
    name.len()!=0 && forall|i:int| 0<=i<name.len() ==> (#[trigger] name[i]) != 10
}
spec fn labelled(key:Seq<u8>,name:Seq<u8>,label:Seq<u8>)->bool{
    &&& key.len()>=name.len()
    &&& key.take(name.len() as int)==name
    &&& key.skip(name.len() as int)==label
}
spec fn import_row<V:Import>(left:&V,right:&V,modern:bool)->Option<V>{
    let a=fields(left);
    let b=fields(right);
    if a is None || b is None {None}
    else {
        let (title,from)=a.unwrap();
        let (key,to)=b.unwrap();
        match V::stripped(title,")".spec_bytes()){
            None=>None,
            Some(full)=>match V::divided(full,IMPORTS.spec_bytes()){
                None=>None,
                Some((name,mode))=> {
                    let label=label_for(mode.spec_bytes(),modern);
                    let trans=from.string();
                    let arts=to.string();
                    if label is Some && trans is Some && arts is Some
                        && named(name.spec_bytes()) && labelled(key.spec_bytes(),name.spec_bytes(),label.unwrap().spec_bytes())
                        && lake_hash(trans.unwrap().spec_bytes()) && lake_hash(arts.unwrap().spec_bytes())
                    {Some(V::entry(name,mode,trans.unwrap(),arts.unwrap()))}else{None}
                }
            }
        }
    }
}
spec fn import_rows<V:Import>(rows:Seq<V>,modern:bool,acc:Seq<V>)->Option<Seq<V>>
    decreases rows.len()
{
    if rows.len()==0 {Some(acc)}
    else if rows.len()<2 {None}
    else {match import_row(&rows[0],&rows[1],modern) {
        None=>None,
        Some(row)=>import_rows(rows.skip(2),modern,acc.push(row)),
    }}
}
spec fn trace_imports<V:Import>(v:&V,modern:bool)->Option<Seq<V>>{
    if nil(v){Some(Seq::empty())}
    else {match trace_rows(v){
        Some(rows) if rows.len()>0 && rows.len()%2==0 => import_rows(rows@,modern,Seq::empty()),
        _=>None,
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Import: Trace {
    fn strip<'a>(s: &'a str, suffix: &str) -> Option<&'a str>;
    fn split_last<'a>(s: &'a str, delimiter: &str) -> Option<(&'a str, &'a str)>;
    fn edge(name: &str, mode: &str, trans: &str, arts: &str) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==label_for(mode.spec_bytes(),modern)))]
fn label(mode: &str, modern: bool) -> Option<&'static str> {
    let bytes = mode.as_bytes();
    if modern && equal_bytes(bytes, "public".as_bytes()) {
        Some(PUBLIC)
    } else if modern && equal_bytes(bytes, "meta".as_bytes()) {
        Some(META)
    } else if (modern && equal_bytes(bytes, "all".as_bytes()))
        || (!modern && equal_bytes(bytes, "legacy".as_bytes()))
    {
        Some(ALL)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok==named(name@)))]
fn valid_import(name: &[u8]) -> bool {
    if name.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=name.len(),forall|j:int| 0<=j<i ==> (#[trigger] name@[j]) != 10,
        decreases name.len()-i,
    ))]
    while i < name.len() {
        if name[i] == b'\n' {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok==labelled(key@,name@,label@)))]
fn has_label(key: &[u8], name: &[u8], label: &[u8]) -> bool {
    key.len() >= name.len()
        && equal_bytes(&key[..name.len()], name)
        && equal_bytes(&key[name.len()..], label)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==import_row(left,right,modern)))]
fn import_edge<V: Import>(left: &V, right: &V, modern: bool) -> Option<V> {
    let (title, from) = pair(left)?;
    let (key, to) = pair(right)?;
    let (name, mode) = V::split_last(V::strip(title, ")")?, IMPORTS)?;
    let label = label(mode, modern)?;
    let trans = from.text()?;
    let arts = to.text()?;
    if !valid_import(name.as_bytes())
        || !has_label(key.as_bytes(), name.as_bytes(), label.as_bytes())
        || !hash(trans)
        || !hash(arts)
    {
        return None;
    }
    Some(V::edge(name, mode, trans, arts))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    trace_imports(v,modern)==match out {Some(values)=>Some(values@),None=>None},
))]
fn edges<V: Import>(v: &V, modern: bool) -> Option<Vec<V>> {
    if is_nil(v) {
        return Some(Vec::new());
    }
    let rows = pairs(v)?;
    if rows.is_empty() || rows.len() % 2 != 0 {
        return None;
    }
    let mut values = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(rows@.skip(0)==rows@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(), i%2==0,rows.len()%2==0,
            trace_imports(v,modern)==import_rows(rows@.skip(i as int),modern,values@),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(i+1<rows.len());
            let todo=rows@.skip(i as int);
            assert(todo[0]==rows@[i as int]);
            assert(todo[1]==rows@[i+1]);
            assert(todo.skip(2)==rows@.skip(i+2));
        }
        values.push(import_edge(&rows[i], &rows[i + 1], modern)?);
        i += 2;
    }
    Some(values)
}

const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

#[cfg(verus_keep_ghost)]
verus! {
trait Document:Import {
    spec fn at(&self,key:Seq<char>)->&Self;
    spec fn bit(&self)->Option<bool>;
    spec fn evidence(parts:Seq<&str>,imports:Seq<Self>,native:bool)->Self;
    fn field<'a>(&'a self,key:&str)->(v:&'a Self) ensures v==self.at(key@);
    fn flag(&self)->(v:Option<bool>) ensures v==self.bit();
    fn row(parts:Vec<&str>,imports:Vec<Self>,native:bool)->(v:Self)
        ensures v==Self::evidence(parts@,imports@,native);
}

spec fn output_hash<'a,V:Import>(v:&'a V,suffix:&str)->Option<&'a str>{
    match v.string(){
        None=>None,
        Some(value)=>match V::stripped(value,suffix.spec_bytes()){
            None=>None,
            Some(head)=>match V::stripped(head,".".spec_bytes()){
                Some(item) if lake_hash(item.spec_bytes())=>Some(item),
                _=>None,
            },
        },
    }
}

spec fn expected_parts<'a,V:Document>(out:&'a V,idx:int,parts:Seq<&'a str>,modern:bool,oleans:Seq<V>)->Option<Seq<&'a str>>
    decreases 5-idx
{
    if idx<0 || idx>=5 || (!modern && idx>=1){Some(parts)}
    else {
        let v=if idx<oleans.len(){&oleans[idx]}
            else if idx==3{out.at("rs"@)}
            else{out.at("r"@)};
        match output_hash(v,PARTS@[idx]){
            None=>None,
            Some(h)=>expected_parts(out,idx+1,parts.push(h),modern,oleans),
        }
    }
}
spec fn file_hashes<V:Document>(out:&V,modern:bool)->Option<Seq<&str>>{
    match out.at("o"@).children(){
        Some(oleans) if oleans.len()==(if modern{3usize}else{1usize})
            =>expected_parts(out,0,Seq::empty(),modern,oleans@),
        _=>None,
    }
}

spec fn requires_native<V:Trace>(rows:Seq<V>)->Option<bool>
    decreases rows.len()
{
    if rows.len()==0{Some(false)}
    else{match fields(&rows[0]){
        None=>None,
        Some((key,value))=>if key.spec_bytes()!="imports".spec_bytes() && !no_content(value){
            Some(true)
        }else{requires_native(rows.drop_first())},
    }}
}
spec fn native_inputs<V:Trace>(inputs:&V,deps:&V,plugin:bool,conditional:bool,extra:usize)->Option<bool>{
    if plugin || conditional || extra>0 {Some(true)}
    else{ match lookup(inputs,"libs".spec_bytes()){
        Some(libs) if no_content(libs)=>match trace_rows(deps) {
            None=>None,Some(rows)=>requires_native(rows@),
        },
        _=>Some(true),
    }}
}

spec fn imports_record<V:Document>(inputs:&V,parts:Seq<&str>,modern:bool,plugin:bool,conditional:bool,extra:usize)->Option<V>{
    match lookup(inputs,"deps".spec_bytes()){
        None=>None,
        Some(deps)=>match lookup(deps,"imports".spec_bytes()){
            None=>None,
            Some(list)=>match trace_imports(list,modern){
                None=>None,
                Some(imports)=>match native_inputs(inputs,deps,plugin,conditional,extra){
                    None=>None,
                    Some(native)=>Some(V::evidence(parts,imports,native)),
                }
            }
        }
    }
}
spec fn archived<V:Document>(doc:&V,plugin:bool,conditional:bool,extra:usize)->Option<V>{
    let version=doc.at("schemaVersion"@).string();
    let out=doc.at("outputs"@);
    if doc.at("synthetic"@).bit()!=Some(false) || version is None || version.unwrap().spec_bytes()!="2025-09-10".spec_bytes(){None}
    else{match out.at("m"@).bit(){
        None=>None,
        Some(modern)=>match file_hashes(out,modern){
            None=>None,
            Some(parts)=>imports_record(doc.at("inputs"@),parts,modern,plugin,conditional,extra),
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Document: Import {
    fn field<'a>(&'a self, key: &str) -> &'a Self;
    fn flag(&self) -> Option<bool>;
    fn row(parts: Vec<&str>, imports: Vec<Self>, native: bool) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures result==output_hash(v,suffix)))]
fn part<'a, V: Import>(v: &'a V, suffix: &str) -> Option<&'a str> {
    let item = V::strip(V::strip(v.text()?, suffix)?, ".")?;
    if hash(item) { Some(item) } else { None }
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures
    file_hashes(out,modern)==match result{None=>None,Some(parts)=>Some(parts@)},
))]
fn output_parts<V: Document>(out: &V, modern: bool) -> Option<Vec<&str>> {
    let oleans = out.field("o").array()?;
    if oleans.len() != if modern { 3 } else { 1 } {
        return None;
    }
    let mut parts = Vec::new();
    let mut i = 0;
    let n = if modern { 5usize } else { 1usize };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=n, n==(if modern{5usize}else{1usize}), oleans.len()==(if modern{3usize}else{1usize}),
            file_hashes(out,modern)==expected_parts(out,i as int,parts@,modern,oleans@),
        decreases n-i,
    ))]
    while i < n {
        let v = if i < oleans.len() {
            &oleans[i]
        } else if i == 3 {
            out.field("rs")
        } else {
            out.field("r")
        };
        parts.push(part(v, PARTS[i])?);
        i += 1;
    }
    Some(parts)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==native_inputs(inputs,deps,plugin,conditional,extra)))]
fn native<V: Trace>(
    inputs: &V,
    deps: &V,
    plugin: bool,
    conditional: bool,
    extra: usize,
) -> Option<bool> {
    if plugin || conditional || extra > 0 {
        return Some(true);
    }
    let Some(libs) = section(inputs, "libs") else {
        return Some(true);
    };
    if !empty(libs) {
        return Some(true);
    }
    let rows = pairs(deps)?;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(), requires_native(rows@.skip(i as int))==native_inputs(inputs,deps,plugin,conditional,extra),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let (key, value) = pair(&rows[i])?;
        if !equal_bytes(key.as_bytes(), "imports".as_bytes()) && !empty(value) {
            return Some(true);
        }
        i += 1;
    }
    Some(false)
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures result==archived(doc,plugin,conditional,extra)))]
fn record<V: Document>(doc: &V, plugin: bool, conditional: bool, extra: usize) -> Option<V> {
    if doc.field("synthetic").flag() != Some(false)
        || !equal_bytes(
            doc.field("schemaVersion").text()?.as_bytes(),
            "2025-09-10".as_bytes(),
        )
    {
        return None;
    }
    let out = doc.field("outputs");
    let modern = out.field("m").flag()?;
    let parts = output_parts(out, modern)?;
    let inputs = doc.field("inputs");
    let deps = section(inputs, "deps")?;
    let imports = edges(section(deps, "imports")?, modern)?;
    let native = native(inputs, deps, plugin, conditional, extra)?;
    Some(V::row(parts, imports, native))
}

const OUTSIDE: &str = "module outside indexed compiler archive";
const AMBIGUOUS: &str = "ambiguous compiler artifact";

enum BuildPiece<Os> {
    Normal(Os),
    Current,
    Parent,
    Root,
    Prefix,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Index<'a>: Sized {
    type Modules;
    type Path:'a;
    type Pieces;
    type Os;
    type Table;
    spec fn members(&self)->Set<Seq<char>>;
    spec fn ordered(&self)->Seq<(&'a str,&'a Self::Path)>;
    spec fn rest(iter:&Self::Modules)->Seq<(&'a str,&'a Self::Path)>;
    spec fn path(p:&Self::Path)->Seq<BuildPiece<Self::Os>>;
    spec fn left(iter:&Self::Pieces)->Seq<BuildPiece<Self::Os>>;
    spec fn start()->Self::Path;
    spec fn pushed(prefix:Self::Path,piece:Self::Os)->Self::Path;
    spec fn lean(prefix:Self::Path,dir:Seq<char>,name:Seq<char>)->Self::Path;
    spec fn key(prefix:&Self::Path,suffix:Seq<char>)->Seq<u8>;
    spec fn table(t:&Self::Table)->Map<Seq<u8>,(Seq<char>,Seq<char>)>;

    fn modules(&'a self)->(it:Self::Modules) ensures Self::rest(&it)==self.ordered();
    fn next_module(it:&mut Self::Modules)->(row:Option<(&'a str,&'a Self::Path)>)
        ensures
            (row is None)==(Self::rest(old(it)).len()==0),
            row is Some ==> row.unwrap()==Self::rest(old(it))[0] && Self::rest(final(it))==Self::rest(old(it)).drop_first();
    fn member(&self,s:&str)->(ok:bool) ensures ok==self.members().contains(s@);
    fn pieces(p:&'a Self::Path)->(it:Self::Pieces) ensures Self::left(&it)==Self::path(p);
    fn next_piece(it:&mut Self::Pieces)->(piece:Option<BuildPiece<Self::Os>>)
        ensures
            (piece is None)==(Self::left(old(it)).len()==0),
            piece is Some ==> piece.unwrap()==Self::left(old(it))[0] && Self::left(final(it))==Self::left(old(it)).drop_first();
    fn new_path()->(p:Self::Path) ensures p==Self::start();
    fn append(p:&mut Self::Path,piece:Self::Os) ensures *final(p)==Self::pushed(*old(p),piece);
    fn module_path(p:&mut Self::Path,dir:&str,name:&str) ensures *final(p)==Self::lean(*old(p),dir@,name@);
    fn table_new()->(t:Self::Table) ensures Self::table(&t)==Map::empty();
    fn add(t:&mut Self::Table,p:&Self::Path,name:&str,suffix:String)->(replaced:Option<(String,String)>)
        ensures
            (replaced is Some)==Self::table(old(t)).contains_key(Self::key(p,suffix@)),
            Self::table(final(t))==Self::table(old(t)).insert(Self::key(p,suffix@),(name@,suffix@));
}

spec fn allowed_name(s:Seq<u8>)->bool {
    &&& s.len()>0
    &&& s[0]!=46
    &&& s.last()!=46
    &&& forall|j:int|0<=j<s.len()==>(#[trigger] s[j])!=47 && (s[j]!=46 || j==0 || s[j-1]!=46)
}
spec fn directory<'a,I:Index<'a>>(pieces:Seq<BuildPiece<I::Os>>,root:I::Path)->Option<I::Path>
    decreases pieces.len()
{
    if pieces.len()==0{Some(root)}else{
        match pieces[0] {
            BuildPiece::Normal(piece)=>directory::<I>(pieces.drop_first(),I::pushed(root,piece)),
            BuildPiece::Current=>directory::<I>(pieces.drop_first(),root),
            _=>None,
        }
    }
}
spec fn artifact_suffix(i:int)->Seq<char>{
    if i==0{"trace"@}
    else if i%2==1{PARTS@[(i-1)/2]@}
    else{PARTS@[(i-1)/2]@+".hash"@}
}
}
#[cfg(not(verus_keep_ghost))]
trait Index<'a>: Sized {
    type Modules;
    type Path: 'a;
    type Pieces;
    type Os;
    type Table;
    fn modules(&'a self) -> Self::Modules;
    fn next_module(it: &mut Self::Modules) -> Option<(&'a str, &'a Self::Path)>;
    fn member(&self, s: &str) -> bool;
    fn pieces(p: &'a Self::Path) -> Self::Pieces;
    fn next_piece(it: &mut Self::Pieces) -> Option<BuildPiece<Self::Os>>;
    fn new_path() -> Self::Path;
    fn append(p: &mut Self::Path, piece: Self::Os);
    fn module_path(p: &mut Self::Path, dir: &str, name: &str);
    fn table_new() -> Self::Table;
    fn add(t: &mut Self::Table, p: &Self::Path, name: &str, suffix: String) -> Option<(String, String)>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==allowed_name(name@)))]
fn module_name(name: &[u8]) -> bool {
    if name.is_empty() || name[0] == b'.' || name[name.len() - 1] == b'.' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=name.len(),
            forall|j:int|0<=j<i==>(#[trigger] name@[j])!=47 && (name@[j]!=46 || j==0 || name@[j-1]!=46),
        decreases name.len()-i,
    ))]
    while i < name.len() {
        if name[i] == b'/' || (name[i] == b'.' && i > 0 && name[i - 1] == b'.') {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==directory::<I>(I::path(path),I::start())))]
fn build_dir<'a, I: Index<'a>>(path: &'a I::Path) -> Option<I::Path> {
    let mut prefix = I::new_path();
    let mut it = I::pieces(path);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant directory::<I>(I::left(&it),prefix)==directory::<I>(I::path(path),I::start()),
        decreases I::left(&it).len(),
    ))]
    loop {
        match I::next_piece(&mut it) {
            None => return Some(prefix),
            Some(BuildPiece::Normal(os)) => I::append(&mut prefix, os),
            Some(BuildPiece::Current) => {}
            _ => return None,
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(s=>requires i<=10,ensures s@==artifact_suffix(i as int)))]
fn suffix(i: usize) -> String {
    let mut s = String::new();
    if i == 0 {
        s.push_str("trace");
    } else {
        s.push_str(PARTS[(i - 1) / 2]);
        if i % 2 == 0 {
            s.push_str(".hash");
        }
    }
    s
}

#[cfg(verus_keep_ghost)]
verus! {
type Entries=Map<Seq<u8>,(Seq<char>,Seq<char>)>;

spec fn artifacts<'a,I:Index<'a>>(prefix:&I::Path,name:&str,i:int,t:Entries)->Result<Entries,&'static str>
    decreases 11-i
{
    if i>=11 {Ok(t)}
    else{
        let ext=artifact_suffix(i);
        let key=I::key(prefix,ext);
        if t.contains_key(key) {Err(AMBIGUOUS)}
        else {artifacts::<I>(prefix,name,i+1,t.insert(key,(name@,ext)))}
    }
}

spec fn selection<'a,I:Index<'a>>(req:&I,mods:Seq<(&'a str,&'a I::Path)>,t:Entries)->Result<Entries,&'static str>
    decreases mods.len()
{
    if mods.len()==0{Ok(t)}
    else{
        let (name,build)=mods[0];
        if !req.members().contains(name@) || !allowed_name(name.spec_bytes()){Err(OUTSIDE)}
        else { match directory::<I>(I::path(build),I::start()) {
            None=>Err(OUTSIDE),
            Some(base)=>match artifacts::<I>(&I::lean(base,"lib/lean"@,name@),name,0,t){
                Err(e)=>Err(e),
                Ok(next)=>selection(req,mods.drop_first(),next),
            }
        }}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures
    artifacts::<I>(prefix,name,0,I::table(old(entries)))==
        match result{Err(e)=>Err(e),Ok(())=>Ok(I::table(final(entries)))},
))]
fn register_module<'a, I: Index<'a>>(
    prefix: &I::Path,
    name: &str,
    entries: &mut I::Table,
) -> Result<(), &'static str> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=11,artifacts::<I>(prefix,name,i as int,I::table(entries))==
            artifacts::<I>(prefix,name,0,I::table(old(entries))),
        decreases 11-i,
    ))]
    while i < 11 {
        if I::add(entries, prefix, name, suffix(i)).is_some() {
            return Err(AMBIGUOUS);
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures
    selection(req,req.ordered(),Map::empty())==
        match result{Err(e)=>Err(e),Ok(t)=>Ok(I::table(&t))},
))]
fn selected<'a, I: Index<'a>>(req: &'a I) -> Result<I::Table, &'static str> {
    let mut entries = I::table_new();
    let mut it = req.modules();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant selection(req,I::rest(&it),I::table(&entries))==selection(req,req.ordered(),Map::empty()),
        decreases I::rest(&it).len(),
    ))]
    loop {
        let Some((name, build)) = I::next_module(&mut it) else {
            return Ok(entries);
        };
        if !req.member(name) || !module_name(name.as_bytes()) {
            return Err(OUTSIDE);
        }
        let Some(mut prefix) = build_dir::<I>(build) else {
            return Err(OUTSIDE);
        };
        I::module_path(&mut prefix, "lib/lean", name);
        register_module::<I>(&prefix, name, &mut entries)?;
    }
}

const DIFFERENT: &str = "compiler archive digest differs";
const INVALID: &str = "invalid archived compiler artifact";
const TRUNCATED: &str = "truncated compiler artifact";

#[cfg(verus_keep_ghost)]
verus! {
// The finite input stream includes any data after the gzip member. The copy
// and digest update receive the very same slice on each iteration.
trait Transfer:Sized{
    type Error;
    type Saved;
    type Files;
    spec fn remaining(&self)->nat;
    spec fn observed(self)->(Self,Result<Seq<u8>,Self::Error>);
    spec fn updated(self,bytes:Seq<u8>)->(Self,Result<(),Self::Error>);
    spec fn closed(self)->(Self::Saved,String);
    spec fn contents(saved:Self::Saved)->Result<Self::Files,Self::Error>;
    spec fn diagnostic(reason:Seq<char>)->Self::Error;
    fn read_chunk(&mut self,buf:&mut [u8;65536])->(n:Result<usize,Self::Error>)
        ensures old(self).observed()==(*final(self),match n{
            Ok(size)=>Ok(final(buf)@.take(size as int)),Err(e)=>Err(e)}),
            n is Ok ==> (n->Ok_0)<=65536,
            n is Ok && (n->Ok_0)>0 ==> final(self).remaining()<old(self).remaining();
    fn update(&mut self,bytes:&[u8])->(r:Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).updated(bytes@),
            final(self).remaining()==old(self).remaining();
    fn close(self)->(r:(Self::Saved,String)) ensures r==self.closed();
    fn unpack(saved:Self::Saved)->(r:Result<Self::Files,Self::Error>) ensures r==Self::contents(saved);
    fn problem(reason:&'static str)->(e:Self::Error) ensures e==Self::diagnostic(reason@);
}

spec fn materialized<T:Transfer>(io:T,expected:Seq<u8>)->Result<T::Files,T::Error>
    decreases io.remaining()
{
    let (read,n)=io.observed();
    match n{
        Err(e)=>Err(e),
        Ok(bytes) if bytes.len()==0=>{
            let (saved,digest)=read.closed();
            if vstd::utf8::encode_utf8(digest@)==expected {T::contents(saved)}
            else {Err(T::diagnostic(DIFFERENT@))}
        }
        Ok(bytes)=>{
            let (next,write)=read.updated(bytes);
            match write{
                Err(e)=>Err(e),
                Ok(())=>if next.remaining()<io.remaining(){materialized(next,expected)}
                    else{Err(T::diagnostic(DIFFERENT@))},
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Transfer: Sized {
    type Error;
    type Saved;
    type Files;
    fn read_chunk(&mut self, buf: &mut [u8; 65536]) -> Result<usize, Self::Error>;
    fn update(&mut self, bytes: &[u8]) -> Result<(), Self::Error>;
    fn close(self) -> (Self::Saved, String);
    fn unpack(saved: Self::Saved) -> Result<Self::Files, Self::Error>;
    fn problem(reason: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==materialized(start,expected.spec_bytes())))]
fn extract<T: Transfer>(start: T, expected: &str) -> Result<T::Files, T::Error> {
    let mut io = start;
    let mut buf = [0u8; 65536];
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant materialized(io,expected.spec_bytes())==materialized(start,expected.spec_bytes()),
        decreases io.remaining(),
    ))]
    loop {
        let n = io.read_chunk(&mut buf)?;
        if n == 0 {
            let (saved, digest) = io.close();
            if !equal_bytes(digest.as_str().as_bytes(), expected.as_bytes()) {
                return Err(T::problem(DIFFERENT));
            }
            return T::unpack(saved);
        }
        io.update(&buf[..n])?;
    }
}

type Key = (String, String);
type TarResult<A, T> = Result<T, <A as Members>::Error>;

#[cfg(verus_keep_ghost)]
verus! {
trait Members:Sized{
    type Error;
    type Iter;
    type Item;
    type Path;
    type Output;
    type Files;

    spec fn pending(it:&Self::Iter)->Seq<TarResult<Self,Self::Item>>;
    spec fn identified(&self,item:&Self::Item)->Option<&Key>;
    spec fn regular(item:&Self::Item)->bool;
    spec fn count(item:&Self::Item)->u64;
    spec fn stored(files:&Self::Files)->Map<Key,Self::Path>;
    spec fn opened(&self,ordinal:nat)->TarResult<Self,(Self::Path,Self::Output)>;
    spec fn copied(item:Self::Item,file:Self::Output,limit:u64)->TarResult<Self,u64>;
    spec fn failure(reason:Seq<char>)->Self::Error;

    fn next(it:&mut Self::Iter)->(x:Option<TarResult<Self,Self::Item>>)
        ensures (x is None)==(Self::pending(old(it)).len()==0),
                x is Some ==> x.unwrap()==Self::pending(old(it))[0] &&
                    Self::pending(final(it))==Self::pending(old(it)).drop_first();
    fn lookup<'a>(&'a self,item:&Self::Item)->(k:Option<&'a Key>) ensures k==self.identified(item);
    fn is_file(item:&Self::Item)->(b:bool) ensures b==Self::regular(item);
    fn declared(item:&Self::Item)->(n:u64) ensures n==Self::count(item);
    fn files()->(f:Self::Files) ensures Self::stored(&f)==Map::empty();
    fn seen(files:&Self::Files,key:&Key)->(b:bool) ensures b==Self::stored(files).contains_key(*key);
    fn open(&self,files:&Self::Files)->(v:TarResult<Self,(Self::Path,Self::Output)>)
        ensures v==self.opened(Self::stored(files).dom().len());
    fn copy(item:Self::Item,file:Self::Output,limit:u64)->(r:TarResult<Self,u64>)
        ensures r==Self::copied(item,file,limit);
    fn insert(files:&mut Self::Files,key:&Key,path:Self::Path)
        ensures Self::stored(final(files))==Self::stored(old(files)).insert(*key,path);
    fn problem(reason:&'static str)->(e:Self::Error) ensures e==Self::failure(reason@);
}
spec fn limited(suffix:Seq<u8>,size:u64)->u64{
    if suffix.len()>=5 && suffix.skip(suffix.len()-5)==".hash".spec_bytes() && size>17{17}else{size}
}

spec fn stored_item<A:Members>(archive:&A,item:A::Item,files:Map<Key,A::Path>)->TarResult<A,Map<Key,A::Path>>{
    match archive.identified(&item){
        None=>Ok(files),
        Some(key)=>{
            if !A::regular(&item) || files.contains_key(*key) {
                Err(A::failure(INVALID@))
            } else { match archive.opened(files.dom().len()){
                Err(e)=>Err(e),
                Ok((path,file))=>{
                    let size=limited(vstd::utf8::encode_utf8(key.1@),A::count(&item));
                    match A::copied(item,file,size){
                        Err(e)=>Err(e),
                        Ok(n)=>if n==size {Ok(files.insert(*key,path))} else {Err(A::failure(TRUNCATED@))},
                    }
                }
            }}
        }
    }
}
spec fn collected<A:Members>(archive:&A,pending:Seq<TarResult<A,A::Item>>,files:Map<Key,A::Path>)->TarResult<A,Map<Key,A::Path>>
    decreases pending.len()
{
    if pending.len()==0{Ok(files)}
    else {match pending[0]{
        Err(e)=>Err(e),
        Ok(item)=>match stored_item(archive,item,files){
            Err(e)=>Err(e),
            Ok(next)=>collected(archive,pending.drop_first(),next),
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Members: Sized {
    type Error;
    type Iter;
    type Item;
    type Path;
    type Output;
    type Files;
    fn next(it: &mut Self::Iter) -> Option<TarResult<Self, Self::Item>>;
    fn lookup<'a>(&'a self, item: &Self::Item) -> Option<&'a Key>;
    fn is_file(item: &Self::Item) -> bool;
    fn declared(item: &Self::Item) -> u64;
    fn files() -> Self::Files;
    fn seen(files: &Self::Files, key: &Key) -> bool;
    fn open(&self, files: &Self::Files) -> TarResult<Self, (Self::Path, Self::Output)>;
    fn copy(item: Self::Item, file: Self::Output, limit: u64) -> TarResult<Self, u64>;
    fn insert(files: &mut Self::Files, key: &Key, path: Self::Path);
    fn problem(reason: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(n=>ensures n==limited(suffix@,size)))]
fn to_copy(suffix: &[u8], size: u64) -> u64 {
    if suffix.len() >= 5
        && equal_bytes(&suffix[suffix.len() - 5..], ".hash".as_bytes())
        && size > 17
    {
        17
    } else {
        size
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures
    stored_item(archive,item,A::stored(old(files)))==match result{
        Ok(())=>Ok(A::stored(final(files))), Err(e)=>Err(e)
    },
    result is Err ==> A::stored(final(files))==A::stored(old(files)),
))]
fn store_item<A: Members>(archive: &A, item: A::Item, files: &mut A::Files) -> TarResult<A, ()> {
    let Some(key) = archive.lookup(&item) else {
        return Ok(());
    };
    if !selected_entry(A::is_file(&item), A::seen(files, key)) {
        return Err(A::problem(INVALID));
    }
    let (path, file) = archive.open(files)?;
    let size = to_copy(key.1.as_str().as_bytes(), A::declared(&item));
    if A::copy(item, file, size)? != size {
        return Err(A::problem(TRUNCATED));
    }
    A::insert(files, key, path);
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(result=>ensures
    collected(archive,A::pending(&pending),Map::empty())==
        match result {Ok(files)=>Ok(A::stored(&files)),Err(e)=>Err(e)},
))]
fn unpack_entries<A: Members>(archive: &A, pending: A::Iter) -> TarResult<A, A::Files> {
    let mut it = pending;
    let mut files = A::files();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant collected(archive,A::pending(&it),A::stored(&files))==collected(archive,A::pending(&pending),Map::empty()),
        decreases A::pending(&it).len(),
    ))]
    loop {
        let Some(entry) = A::next(&mut it) else {
            return Ok(files);
        };
        store_item(archive, entry?, &mut files)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn matching<V:Trace>(expected:Seq<V>,hashes:Seq<String>,i:int)->bool{
    &&& expected[i].string() is Some
    &&& expected[i].string().unwrap().spec_bytes()==vstd::utf8::encode_utf8(hashes[i]@)
}
spec fn all_match<V:Trace>(expected:Seq<V>,hashes:Seq<String>,n:int)->bool{
    forall |j:int|0<=j<n ==> #[trigger] matching(expected,hashes,j)
}
}

// A mismatch invalidates this module but its other readings must not be
// reassigned to the next module. Match the original zip consumption.
#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    out.0 == if expected.len()<hashes.len(){expected.len()}else{hashes.len()},
    out.1 == (status.spec_bytes()=="valid".spec_bytes() && expected.len()>0 &&
        expected.len()<=hashes.len() && all_match(expected@,hashes@,expected.len() as int)),
))]
fn confirm<V: Trace>(expected: &[V], hashes: &[String], status: &str) -> (usize, bool) {
    let mut verified = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i<=expected.len(), i<=hashes.len(), verified<=i,
            (verified==i)==all_match(expected@,hashes@,i as int),
        decreases expected.len()-i,
    ))]
    while i < expected.len() && i < hashes.len() {
        let same = match expected[i].text() {
            Some(hash) => equal_bytes(hash.as_bytes(), hashes[i].as_str().as_bytes()),
            None => false,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(same==matching(expected@,hashes@,i as int));
            assert(all_match(expected@,hashes@,i+1)==(all_match(expected@,hashes@,i as int)&&same));
        }
        if same {
            verified += 1;
        }
        i += 1;
    }
    let valid = equal_bytes(status.as_bytes(), "valid".as_bytes());
    (i, verified_module(valid, expected.len(), verified))
}

const MISSING_PARTS: &str = "missing parts";
const MISSING_HASH: &str = "missing hash";

#[cfg(verus_keep_ghost)]
verus! {
// Files are the numbered outputs in this invocation's private directory.
// Reads model their observed bytes (or I/O errors), not the archive paths.
trait Local: Sized {
    type Doc:Document;
    type File;
    type Error;
    spec fn by_name(&self,name:Seq<char>,suffix:Seq<char>)->Option<&Self::File>;
    spec fn observed(path:&Self::File)->Result<Vec<u8>,Self::Error>;
    spec fn parsed(bytes:Seq<u8>)->Option<Self::Doc>;
    spec fn diagnostic(reason:Seq<char>)->Self::Error;
    fn get_file<'a>(&'a self,name:&str,suffix:&str)->(f:Option<&'a Self::File>)
        ensures f==self.by_name(name@,suffix@);
    fn read_file(path:&Self::File)->(r:Result<Vec<u8>,Self::Error>)
        ensures r==Self::observed(path);
    fn parse(data:&[u8])->(d:Option<Self::Doc>) ensures d==Self::parsed(data@);
    fn problem(reason:&'static str)->(e:Self::Error) ensures e==Self::diagnostic(reason@);
}

spec fn checked_parts<'a,F:Local>(files:&'a F,name:Seq<char>,hashes:Seq<F::Doc>,i:int,found:Seq<&'a F::File>)
    ->Result<Option<Seq<&'a F::File>>,F::Error>
    decreases 5-i
{
    if i<0 || i>=5 || i>=hashes.len(){ Ok(Some(found)) }
    else{
        let suffix=PARTS@[i]@;
        match (files.by_name(name,suffix),files.by_name(name,suffix+".hash"@)){
            (Some(product),Some(sidecar))=>match F::observed(sidecar){
                Err(e)=>Err(e),
                Ok(bytes)=>match hashes[i].string(){
                    None=>Err(F::diagnostic(MISSING_HASH@)),
                    Some(h)=>if bytes@==h.spec_bytes(){
                        checked_parts(files,name,hashes,i+1,found.push(product))
                    }else{Ok(None)},
                }
            },
            _=>Ok(None),
        }
    }
}

spec fn module_files<'a,F:Local>(files:&'a F,name:Seq<char>,plugin:bool,conditional:bool,extra:usize)
    ->Result<Option<(&'a F::File,F::Doc,Seq<&'a F::File>)>,F::Error>
{
    match files.by_name(name,"trace"@){
        None=>Ok(None),
        Some(trace)=>match F::observed(trace){
            Err(e)=>Err(e),
            Ok(bytes)=>match F::parsed(bytes@){
                None=>Ok(None),
                Some(doc)=>match archived(&doc,plugin,conditional,extra){
                    None=>Ok(None),
                    Some(row)=>match row.at("parts"@).children(){
                        None=>Err(F::diagnostic(MISSING_PARTS@)),
                        Some(hashes)=>match checked_parts(files,name,hashes@,0,Seq::empty()){
                            Err(e)=>Err(e), Ok(None)=>Ok(None),
                            Ok(Some(products))=>Ok(Some((trace,row,products))),
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Local: Sized {
    type Doc: Document;
    type File;
    type Error;
    fn get_file<'a>(&'a self, name: &str, suffix: &str) -> Option<&'a Self::File>;
    fn read_file(path: &Self::File) -> Result<Vec<u8>, Self::Error>;
    fn parse(data: &[u8]) -> Option<Self::Doc>;
    fn problem(reason: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    checked_parts(files,name@,hashes@,0,Seq::empty())==match out{
        Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some(parts))=>Ok(Some(parts@)),
    },
))]
fn matching_parts<'a, F: Local>(
    files: &'a F,
    name: &str,
    hashes: &[F::Doc],
) -> Result<Option<Vec<&'a F::File>>, F::Error> {
    let mut parts = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            i<=hashes.len(), i<=5,
            checked_parts(files,name@,hashes@,0,Seq::empty())==
                checked_parts(files,name@,hashes@,i as int,parts@),
        decreases 5-i,
    ))]
    while i < hashes.len() && i < 5 {
        let ext = suffix(2 * i + 2);
        let (Some(product), Some(sidecar)) = (
            files.get_file(name, PARTS[i]),
            files.get_file(name, ext.as_str()),
        ) else {
            return Ok(None);
        };
        let bytes = F::read_file(sidecar)?;
        let Some(hash) = hashes[i].text() else {
            return Err(F::problem(MISSING_HASH));
        };
        if !equal_bytes(bytes.as_slice(), hash.as_bytes()) {
            return Ok(None);
        }
        parts.push(product);
        i += 1;
    }
    Ok(Some(parts))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    module_files(files,name@,plugin,conditional,extra)==match out{
        Err(e)=>Err(e),Ok(None)=>Ok(None),
        Ok(Some((trace,row,parts)))=>Ok(Some((trace,row,parts@))),
    },
))]
fn candidate<'a, F: Local>(
    files: &'a F,
    name: &str,
    plugin: bool,
    conditional: bool,
    extra: usize,
) -> Result<Option<(&'a F::File, F::Doc, Vec<&'a F::File>)>, F::Error> {
    let Some(trace) = files.get_file(name, "trace") else {
        return Ok(None);
    };
    let bytes = F::read_file(trace)?;
    let Some(doc) = F::parse(&bytes) else {
        return Ok(None);
    };
    let Some(row) = record(&doc, plugin, conditional, extra) else {
        return Ok(None);
    };
    let Some(hashes) = row.field("parts").array() else {
        return Err(F::problem(MISSING_PARTS));
    };
    let Some(parts) = matching_parts(files, name, hashes)? else {
        return Ok(None);
    };
    Ok(Some((trace, row, parts)))
}

const FAILED_READER: &str = "Lake hash reader failed";
const INCOMPLETE: &str = "incomplete Lake readings";
const NO_INPUT: &str = "missing Lean reader input";

#[cfg(verus_keep_ghost)]
verus! {
trait Reader:Sized{
    type Error;
    type File;
    type Command;
    type Input;
    type Child;
    spec fn prepared(self,files:Seq<&Self::File>,traces:Seq<&Self::File>)->(Self,Result<(Self::Command,Vec<u8>),Self::Error>);
    spec fn started(self,command:Self::Command)->(Self,Result<(Self::Child,Option<Self::Input>),Self::Error>);
    spec fn supplied(self,input:Self::Input,request:Seq<u8>)->(Self,Result<(),Self::Error>);
    spec fn finished(self,child:Self::Child)->(Self,Result<(bool,Vec<u8>),Self::Error>);
    spec fn decoded(data:Vec<u8>)->Result<Vec<String>,Self::Error>;
    spec fn diagnostic(message:Seq<char>)->Self::Error;
    fn prepare(&mut self,files:&[&Self::File],traces:&[&Self::File])->(r:Result<(Self::Command,Vec<u8>),Self::Error>)
        ensures (*final(self),r)==old(self).prepared(files@,traces@);
    fn start(&mut self,command:Self::Command)->(r:Result<(Self::Child,Option<Self::Input>),Self::Error>)
        ensures (*final(self),r)==old(self).started(command);
    fn send(&mut self,input:Self::Input,request:&[u8])->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).supplied(input,request@);
    fn wait(&mut self,child:Self::Child)->(r:Result<(bool,Vec<u8>),Self::Error>) ensures (*final(self),r)==old(self).finished(child);
    fn lines(data:Vec<u8>)->(r:Result<Vec<String>,Self::Error>) ensures r==Self::decoded(data);
    fn problem(reason:&'static str)->(e:Self::Error) ensures e==Self::diagnostic(reason@);
}
spec fn expected_lines<R:Reader>(data:Vec<u8>,count:nat)->Result<Vec<String>,R::Error>{
    match R::decoded(data){
        Err(e)=>Err(e),
        Ok(items)=>if items@.len()==count{Ok(items)}else{Err(R::diagnostic(INCOMPLETE@))}
    }
}
spec fn requested<R:Reader>(io:R,files:Seq<&R::File>,traces:Seq<&R::File>)->(R,Result<Vec<String>,R::Error>){
    let (prepared,r)=io.prepared(files,traces);
    match r{
        Err(e)=>(prepared,Err(e)),
        Ok((command,request))=>{
            let (running,r)=prepared.started(command);
            match r{
                Err(e)=>(running,Err(e)),
                Ok((child,input))=>{
                    match input{
                        None=>(running.finished(child).0,Err(R::diagnostic(NO_INPUT@))),
                        Some(stdin)=>{
                            let (sent,write)=running.supplied(stdin,request@);
                            let (ended,response)=sent.finished(child);
                            (ended,match response{
                                Err(e)=>Err(e),
                                Ok((success,data))=>match write{
                                    Err(e)=>Err(e),
                                    Ok(())=>if !success{Err(R::diagnostic(FAILED_READER@))}
                                        else{expected_lines::<R>(data,files.len()+traces.len())}
                                }
                            })
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Reader: Sized {
    type Error;
    type File;
    type Command;
    type Input;
    type Child;
    fn prepare(
        &mut self,
        files: &[&Self::File],
        traces: &[&Self::File],
    ) -> Result<(Self::Command, Vec<u8>), Self::Error>;
    fn start(
        &mut self,
        command: Self::Command,
    ) -> Result<(Self::Child, Option<Self::Input>), Self::Error>;
    fn send(&mut self, input: Self::Input, request: &[u8]) -> Result<(), Self::Error>;
    fn wait(&mut self, child: Self::Child) -> Result<(bool, Vec<u8>), Self::Error>;
    fn lines(data: Vec<u8>) -> Result<Vec<String>, Self::Error>;
    fn problem(reason: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==requested(*old(io),files@,traces@),
    out is Ok ==> (out->Ok_0)@.len()==files.len()+traces.len(),
))]
fn readings<R: Reader>(
    io: &mut R,
    files: &[&R::File],
    traces: &[&R::File],
) -> Result<Vec<String>, R::Error> {
    let (command, request) = io.prepare(files, traces)?;
    let (child, input) = io.start(command)?;
    let Some(input) = input else {
        // Reap a started child even if the requested pipe is unavailable.
        let _ = io.wait(child);
        return Err(R::problem(NO_INPUT));
    };
    let written = io.send(input, &request);
    let (success, data) = io.wait(child)?;
    written?;
    if !success {
        return Err(R::problem(FAILED_READER));
    }
    let lines = R::lines(data)?;
    if files.len().checked_add(traces.len()) != Some(lines.len()) {
        return Err(R::problem(INCOMPLETE));
    }
    Ok(lines)
}

type Target<'a> = (&'a str, bool, bool, usize);
#[cfg(verus_keep_ghost)]
verus! {
trait Scan<'a>:Local{
    type Targets;
    type Rows;
    type Pending;
    spec fn remaining(it:&Self::Targets)->Seq<Target<'a>>;
    spec fn rows(map:&Self::Rows)->Map<Seq<char>,Self::Doc>;
    spec fn null()->Self::Doc;
    spec fn waiting(it:&Self::Pending)->Seq<(&'a str,Self::Doc)>;
    fn next(it:&mut Self::Targets)->(m:Option<Target<'a>>)
        ensures (m is None)==(Self::remaining(old(it)).len()==0),
            m is Some ==> m.unwrap()==Self::remaining(old(it))[0] &&
                Self::remaining(final(it))==Self::remaining(old(it)).drop_first();
    fn empty_rows()->(r:Self::Rows) ensures Self::rows(&r)==Map::empty();
    fn blank()->(d:Self::Doc) ensures d==Self::null();
    fn put(map:&mut Self::Rows,name:&'a str,doc:Self::Doc)
        ensures Self::rows(final(map))==Self::rows(old(map)).insert(name@,doc);
    fn into_pending(v:Vec<(&'a str,Self::Doc)>)->(it:Self::Pending) ensures Self::waiting(&it)==v@;
    fn take(it:&mut Self::Pending)->(r:Option<(&'a str,Self::Doc)>)
        ensures (r is None)==(Self::waiting(old(it)).len()==0),
            r is Some ==> r.unwrap()==Self::waiting(old(it))[0] &&
                Self::waiting(final(it))==Self::waiting(old(it)).drop_first();
}

type Work<'a,F>=(Map<Seq<char>,<F as Local>::Doc>,Seq<(&'a str,<F as Local>::Doc)>,
    Seq<&'a <F as Local>::File>,Seq<&'a <F as Local>::File>);

spec fn scheduled<'a,F:Scan<'a>>(files:&'a F,targets:Seq<Target<'a>>,work:Work<'a,F>)
    ->Result<Work<'a,F>,F::Error>
    decreases targets.len()
{
    if targets.len()==0 { Ok(work) } else {
        let (name,plugin,conditional,extra)=targets[0];
        let (rows,pending,products,traces)=work;
        let initial=rows.insert(name@,F::null());
        match module_files(files,name@,plugin,conditional,extra){
            Err(e)=>Err(e),
            Ok(None)=>scheduled(files,targets.drop_first(),(initial,pending,products,traces)),
            Ok(Some((trace,row,parts)))=>scheduled(files,targets.drop_first(),
                (initial,pending.push((name,row)),products+parts,traces.push(trace))),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Scan<'a>: Local {
    type Targets;
    type Rows;
    type Pending;
    fn next(it: &mut Self::Targets) -> Option<Target<'a>>;
    fn empty_rows() -> Self::Rows;
    fn blank() -> Self::Doc;
    fn put(map: &mut Self::Rows, name: &'a str, doc: Self::Doc);
    fn into_pending(v: Vec<(&'a str, Self::Doc)>) -> Self::Pending;
    fn take(it: &mut Self::Pending) -> Option<(&'a str, Self::Doc)>;
}

struct Batch<'a, F: Scan<'a>> {
    rows: F::Rows,
    pending: Vec<(&'a str, F::Doc)>,
    products: Vec<&'a F::File>,
    traces: Vec<&'a F::File>,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    scheduled(files,F::remaining(&start),(Map::empty(),Seq::empty(),Seq::empty(),Seq::empty()))==
        match out {Err(e)=>Err(e), Ok(b)=>Ok((F::rows(&b.rows),b.pending@,b.products@,b.traces@))},
    out is Ok ==> (out->Ok_0).pending.len()==(out->Ok_0).traces.len(),
))]
fn gather<'a, F: Scan<'a>>(files: &'a F, start: F::Targets) -> Result<Batch<'a, F>, F::Error> {
    let mut rows = F::empty_rows();
    let mut pending = Vec::new();
    let mut products = Vec::new();
    let mut traces = Vec::new();
    let mut it = start;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            pending.len()==traces.len(),
            scheduled(files,F::remaining(&start),(Map::empty(),Seq::empty(),Seq::empty(),Seq::empty()))==
                scheduled(files,F::remaining(&it),(F::rows(&rows),pending@,products@,traces@)),
        decreases F::remaining(&it).len(),
    ))]
    loop {
        let Some((name, plugin, conditional, extra)) = F::next(&mut it) else {
            return Ok(Batch { rows, pending, products, traces });
        };
        F::put(&mut rows, name, F::blank());
        if let Some((path, row, mut parts)) = candidate(files, name, plugin, conditional, extra)? {
            products.append(&mut parts);
            traces.push(path);
            pending.push((name, row));
        }
    }
}


#[cfg(verus_keep_ghost)]
verus! {
spec fn confirmed<V:Trace>(expected:Seq<V>,hashes:Seq<String>,status:String)->bool{
    vstd::utf8::encode_utf8(status@)=="valid".spec_bytes() && expected.len()>0 && expected.len()<=hashes.len() &&
        all_match(expected,hashes,expected.len() as int)
}

spec fn accepted<'a,F:Scan<'a>>(rows:Map<Seq<char>,F::Doc>,pending:Seq<(&'a str,F::Doc)>,
    hashes:Seq<String>,statuses:Seq<String>)->Result<Map<Seq<char>,F::Doc>,F::Error>
    decreases pending.len()
{
    if pending.len()==0 || statuses.len()==0 { Ok(rows) } else {
        let (name,row)=pending[0];
        match row.at("parts"@).children(){
            None=>Err(F::diagnostic(MISSING_PARTS@)),
            Some(expected)=>{
                let used=if expected.len()<hashes.len(){expected@.len()}else{hashes.len()};
                let next=if confirmed(expected@,hashes,statuses[0]) {rows.insert(name@,row)}else{rows};
                accepted::<F>(next,pending.drop_first(),hashes.skip(used as int),statuses.drop_first())
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    accepted::<F>(F::rows(&initial),pending@,all_hashes@,statuses@)==
        match out{Err(e)=>Err(e),Ok(rows)=>Ok(F::rows(&rows))},
))]
fn apply_readings<'a, F: Scan<'a>>(
    initial: F::Rows,
    pending: Vec<(&'a str, F::Doc)>,
    all_hashes: &[String],
    statuses: &[String],
) -> Result<F::Rows, F::Error> {
    let mut rows = initial;
    let mut it = F::into_pending(pending);
    let mut hashes = all_hashes;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(statuses@.skip(0)==statuses@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            i<=statuses.len(),
            accepted::<F>(F::rows(&initial),pending@,all_hashes@,statuses@)==
                accepted::<F>(F::rows(&rows),F::waiting(&it),hashes@,statuses@.skip(i as int)),
        decreases statuses.len()-i,
    ))]
    while i < statuses.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(statuses@.skip(i as int)[0]==statuses@[i as int]);
            assert(statuses@.skip(i as int).drop_first()==statuses@.skip(i+1));
        }
        let Some((name, row)) = F::take(&mut it) else {
            return Ok(rows);
        };
        let Some(expected) = row.field("parts").array() else {
            return Err(F::problem(MISSING_PARTS));
        };
        let status = statuses[i].as_str();
        let (used, valid) = confirm(expected, hashes, status);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(valid==confirmed(expected@,hashes@,statuses@[i as int]));
        }
        hashes = &hashes[used..];
        if valid {
            F::put(&mut rows, name, row);
        }
        i += 1;
    }
    Ok(rows)
}


#[cfg(verus_keep_ghost)]
verus! {
spec fn inspected<'a,F:Scan<'a>,R:Reader<File=F::File,Error=F::Error>>(files:&'a F,
    targets:Seq<Target<'a>>,io:R)->(R,Result<Map<Seq<char>,F::Doc>,F::Error>)
{
    match scheduled(files,targets,(Map::empty(),Seq::empty(),Seq::empty(),Seq::empty())){
        Err(e)=>(io,Err(e)),
        Ok((rows,pending,products,traces))=>if pending.len()==0{(io,Ok(rows))}
        else{
            let (after,reply)=requested(io,products,traces);
            (after,match reply{
                Err(e)=>Err(e),
                Ok(lines)=>accepted::<F>(rows,pending,lines@.take(products.len() as int),
                    lines@.skip(products.len() as int)),
            })
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    inspected(files,F::remaining(&targets),*old(io))==
        (*final(io),match out{Ok(rows)=>Ok(F::rows(&rows)),Err(e)=>Err(e)}),
))]
fn read<'a, F: Scan<'a>, R: Reader<File = F::File, Error = F::Error>>(
    files: &'a F, targets: F::Targets, io: &mut R,
) -> Result<F::Rows, F::Error> {
    let Batch { rows, pending, products, traces } = gather(files, targets)?;
    if pending.is_empty() {
        return Ok(rows);
    }
    let lines = readings(io, &products, &traces)?;
    let hashes = &lines[..products.len()];
    let statuses = &lines[products.len()..];
    apply_readings::<F>(rows, pending, hashes, statuses)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsStr,
        fs::{self, File},
        io::{self, Read, Write},
        os::unix::fs::DirBuilderExt,
        path::{Component, Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
    pub(super) struct Module {
        build: PathBuf,
        #[serde(default)]
        extra_builds: Vec<Value>,
        #[serde(default)]
        conditional_backends: bool,
        #[serde(default)]
        plugin_input: bool,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        archive: PathBuf,
        sha256: String,
        members: BTreeSet<String>,
        modules: BTreeMap<String, Module>,
    }

    impl Trace for Value {
        // verus-boundary 3100da0050f8d22cbeb2d5b8ae6c31b4b95d8847e0c528ef6aaec2bbcf31c4ff Borrow serde_json array elements as a slice of strictly smaller subtrees.
        fn array(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 1f5b57213b2f67e600a05d87a866be48001338d1fa65887283ab8ac22de3f865 Borrow the optional string stored by serde_json without converting other value types.
        fn text(&self) -> Option<&str> {
            self.as_str()
        }
    }
    impl Import for Value {
        // verus-boundary 0ea6ce94e3cff12f06535ef6bfa92adf956d36e067f3bdea3b63c53b061f15c8 Use Rust str::strip_suffix to borrow the prefix at a suffix boundary.
        fn strip<'a>(s: &'a str, suffix: &str) -> Option<&'a str> {
            s.strip_suffix(suffix)
        }
        // verus-boundary 6198ab9cc57163bd67f3998f7ee0f48899cb60402d894d76e6d6c35aebea2140 Use Rust str::rsplit_once on the supplied delimiter without normalizing the name.
        fn split_last<'a>(s: &'a str, delimiter: &str) -> Option<(&'a str, &'a str)> {
            s.rsplit_once(delimiter)
        }
        // verus-boundary 79c55967330011c2377fe42ee4f3445fdaa7956ac1875c13876d5202c0ae7a11 Serialize the four verified fields using the existing serde_json tuple order.
        fn edge(name: &str, mode: &str, trans: &str, arts: &str) -> Self {
            json!([name, mode, trans, arts])
        }
    }

    impl Document for Value {
        // verus-boundary 3fda317d82ca64cc3f51543a1659a0a958101109a76228b56d96f22318253150 Observe the serde_json field with its native null fallback for absent keys.
        fn field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary 74d2aedb16e63d9d4e8d43ada2b0735508dc335e3f90f3259299258864bbfe25 Read a JSON boolean without converting numbers or strings.
        fn flag(&self) -> Option<bool> {
            self.as_bool()
        }
        // verus-boundary 353f91aeffbcbb6b943533d07b7b1721c719803d0983a95f9597f0df5dd4da2a Serialize the verified parts, ordered imports and native flag using the existing field names.
        fn row(parts: Vec<&str>, imports: Vec<Self>, native: bool) -> Self {
            json!({"parts":parts,"imports":imports,"native":native})
        }
    }

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        // verus-boundary d95ef87b26a3a2c072150e1a4f9996f7c3335e62fce947c0982d0e6598c2d654 Remove the private scratch directory on drop with the existing best-effort filesystem operation.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    type Files = BTreeMap<(String, String), PathBuf>;

    impl<'a> Index<'a> for Request {
        type Modules = std::collections::btree_map::Iter<'a, String, Module>;
        type Path = PathBuf;
        type Os = &'a OsStr;
        type Pieces = std::path::Components<'a>;
        type Table = BTreeMap<Vec<u8>, (String, String)>;
        // verus-boundary 5ee1893f91979340426881195bb0adce9a9b8d20a4d135335b9e111168869208 Borrow the native BTreeMap iterator in module name order.
        fn modules(&'a self) -> Self::Modules {
            self.modules.iter()
        }
        // verus-boundary 50f95e667629e0aa150a4510867ed1738efa727e2175a59b544580caaf21f4cb Return the next module name and build path without copying the module.
        fn next_module(it: &mut Self::Modules) -> Option<(&'a str, &'a PathBuf)> {
            it.next()
                .map(|(name, module)| (name.as_str(), &module.build))
        }
        // verus-boundary 66a66334e1c966d87042158c9a5efe94f9a7c3e572770512f3811f879e0ec172 Observe membership in the supplied set of archive module names.
        fn member(&self, s: &str) -> bool {
            self.members.contains(s)
        }
        // verus-boundary 33e81b73fa1f3b3e09038dae0e1a06b37938cab92133ac41655c05aa567dd4f0 Borrow the native PathBuf component iterator without converting paths to UTF-8.
        fn pieces(p: &'a PathBuf) -> Self::Pieces {
            p.components()
        }
        // verus-boundary b9d6fa9a0ffcca2153bb42b86e2b6c17807a6cb9fa60ccf358b5351d0e7a7bdf Project each native Component variant one to one, preserving normal OS strings.
        fn next_piece(it: &mut Self::Pieces) -> Option<BuildPiece<Self::Os>> {
            Some(match it.next()? {
                Component::Normal(s) => BuildPiece::Normal(s),
                Component::CurDir => BuildPiece::Current,
                Component::ParentDir => BuildPiece::Parent,
                Component::RootDir => BuildPiece::Root,
                Component::Prefix(_) => BuildPiece::Prefix,
            })
        }
        // verus-boundary 1959de2344b0b39b70da74eab32e13eae1802d6bf56440c1f1f15a0956087dde Construct an empty native PathBuf.
        fn new_path() -> PathBuf {
            PathBuf::new()
        }
        // verus-boundary 7859cfff387177e741932f3d08b9d77b8619712e982f13e816aaddd20f2cbc50 Push the supplied normal OS component into the path buffer.
        fn append(p: &mut PathBuf, piece: Self::Os) {
            p.push(piece)
        }
        // verus-boundary 26fd51f359b65a4e37e0f0212a375f203d6c2303745f8251ed2594bd42768945 Append the supplied directory and dot-separated module path via native PathBuf operations.
        fn module_path(p: &mut PathBuf, dir: &str, name: &str) {
            p.push(dir);
            p.push(name.replace('.', "/"));
        }
        // verus-boundary 23cc13d66b5eb432235198048998edc05b6912b158ebb6f54a0603be840d7ffe Create the native byte-keyed entry table.
        fn table_new() -> Self::Table {
            BTreeMap::new()
        }
        // verus-boundary c841a1be691eb50e60bf543d2fe073ef572c7f9a257491cfc1fec69180fc9930 Use PathBuf::with_extension and the original encoded path bytes for BTreeMap::insert.
        fn add(t: &mut Self::Table, p: &PathBuf, name: &str, suffix: String) -> Option<(String, String)> {
            let key = p
                .with_extension(&suffix)
                .as_os_str()
                .as_encoded_bytes()
                .to_vec();
            t.insert(key, (name.to_owned(), suffix))
        }
    }

    type Decoder = flate2::read::GzDecoder<File>;
    type Wanted = BTreeMap<Vec<u8>, Key>;
    struct Walker<'a> {
        dir: &'a Path,
        wanted: &'a Wanted,
    }

    impl<'a> Members for Walker<'a> {
        type Error = Box<dyn Error>;
        type Iter = tar::Entries<'a, Decoder>;
        type Item = tar::Entry<'a, Decoder>;
        type Path = PathBuf;
        type Output = File;
        type Files = Files;

        // verus-boundary 83c6c1c25eb63f8d5ce4cb9a3c8f9f5d927515cdd10d38d90e7763a39c58ce70 Advance tar::Entries once and forward its native end, entry or I/O error.
        fn next(it: &mut Self::Iter) -> Option<Result<Self::Item>> {
            it.next().map(|x| x.map_err(Into::into))
        }
        // verus-boundary 6ebbc735b2c99bbfa0112019a241f5c78b23a8fa59081995067aad09173a164a Borrow the indexed key from the BTreeMap using tar's path bytes without extracting the archived path.
        fn lookup<'b>(&'b self, item: &Self::Item) -> Option<&'b Key> {
            self.wanted.get(item.path_bytes().as_ref())
        }
        // verus-boundary da94adaecb2601e1627b714c43c48aa39123222e5dcfe863bd6d5d268743920c Use the tar crate's native regular-file classification.
        fn is_file(item: &Self::Item) -> bool {
            item.header().entry_type().is_file()
        }
        // verus-boundary 4a6b86c43ce7d2c9fae90b804958f86608af7cb7e920a77ba9c702206019161d Read the payload size declared by this tar entry.
        fn declared(item: &Self::Item) -> u64 {
            item.size()
        }
        // verus-boundary 5929f4eea010bd7eb9e57a8b3c6df407f6ecfbd957ec9958b683730e86a5c4eb Create an empty native map of extracted files.
        fn files() -> Files {
            Files::new()
        }
        // verus-boundary ded4e230b9c0c93b829e3aa06170e3bfd4e14139db3a2e95763b625fab5ae733 Read native BTreeMap membership for this module and suffix.
        fn seen(files: &Files, key: &Key) -> bool {
            files.contains_key(key)
        }
        // verus-boundary 904801438f05c0ac35d22bb9b545882ccad42022f894e5946f1544cdd7862abe Create a new numbered file in the private directory using the current map length.
        fn open(&self, files: &Files) -> Result<(PathBuf, File)> {
            let path = self.dir.join(files.len().to_string());
            let file = File::create_new(&path)?;
            Ok((path, file))
        }
        // verus-boundary dfbeadba51b924087f21b4c682a3aca7b5cc3950e040aee1dda263a74a4beb3a Run io::copy on the bounded entry reader and forward the actual count or I/O error.
        fn copy(mut item: Self::Item, mut file: File, limit: u64) -> Result<u64> {
            Ok(io::copy(&mut item.by_ref().take(limit), &mut file)?)
        }
        // verus-boundary e9edd052452f3be0bf460f0738418580b37129c41b69ae7c96742df104e6f98e Record the supplied key and new path in the native map.
        fn insert(files: &mut Files, key: &Key, path: PathBuf) {
            files.insert(key.clone(), path);
        }
        // verus-boundary 5989a3fe92b540c59bbb53fc1df0cff3a36485da97efad47fd19823e8f4a4269 Convert the supplied static diagnostic to the CLI error type.
        fn problem(reason: &'static str) -> Box<dyn Error> {
            reason.into()
        }
    }
    struct Saved<'a> {
        dir: &'a Path,
        wanted: Wanted,
        compressed: PathBuf,
    }
    struct ArchiveCopy<'a> {
        input: File,
        copy: File,
        sha: Sha256,
        saved: Saved<'a>,
    }
    impl<'a> Transfer for ArchiveCopy<'a> {
        type Error = Box<dyn Error>;
        type Saved = Saved<'a>;
        type Files = Files;
        // verus-boundary 09de72b3950f5387a4b7b5b984801761a6e312568c6d98456c95911addb9090a Read a bounded chunk from the assumed finite archive file using std::io::Read.
        fn read_chunk(&mut self, buf: &mut [u8; 65536]) -> Result<usize> {
            Ok(self.input.read(buf)?)
        }
        // verus-boundary 4163cb083b342f3f2e9e31efbdae00a18ac40002c1c2675b27140f8ff1107cd7 Pass the supplied slice to Sha256 and write_all on the private copy.
        fn update(&mut self, bytes: &[u8]) -> Result<()> {
            self.sha.update(bytes);
            Ok(self.copy.write_all(bytes)?)
        }
        // verus-boundary 2ccf7a41b9dd1301a18635887e9a9130dc7a3e48bcd41ee5a5984a106d6debd9 Close the writable copy and format the native SHA-256 digest as lowercase hex.
        fn close(self) -> (Saved<'a>, String) {
            drop(self.copy);
            (self.saved, format!("{:x}", self.sha.finalize()))
        }
        // verus-boundary d485d03e417fe8a56b559a1640e75c847e0f2ef53553a5e007fc3f74ed3cc781 Open the saved copy with gzip and tar, pass the entries to the verified traversal, and drain the decoder to propagate gzip errors.
        fn unpack(saved: Saved<'a>) -> Result<Files> {
            let mut tar = tar::Archive::new(Decoder::new(File::open(saved.compressed)?));
            let files = unpack_entries(
                &Walker {
                    dir: saved.dir,
                    wanted: &saved.wanted,
                },
                tar.entries()?,
            )?;
            io::copy(&mut tar.into_inner(), &mut io::sink())?;
            Ok(files)
        }
        // verus-boundary 5989a3fe92b540c59bbb53fc1df0cff3a36485da97efad47fd19823e8f4a4269 Convert the supplied static diagnostic to the CLI error type.
        fn problem(reason: &'static str) -> Box<dyn Error> {
            reason.into()
        }
    }

    // verus-boundary 2d3874406fac80652a0b2f32bec8f30a60139ec073bd7d761372b8c7d102db27 Forward the verified selection and two native file handles to the verified archive copy with the requested digest.
    fn extract(req: &Request, dir: &Path) -> Result<Files> {
        let wanted = selected(req)?;
        let compressed = dir.join("archive");
        let copy = File::create_new(&compressed)?;
        let input = File::open(&req.archive)?;
        super::extract(
            ArchiveCopy {
                input,
                copy,
                sha: Sha256::new(),
                saved: Saved {
                    dir,
                    wanted,
                    compressed,
                },
            },
            &req.sha256,
        )
    }

    trait Launch {
        type Input;
        type Child;
        fn install(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()>;
        fn spawn(&mut self, cmd: Command) -> io::Result<(Self::Child, Option<Self::Input>)>;
        fn write(&mut self, input: Self::Input, data: &[u8]) -> io::Result<()>;
        fn wait_for(&mut self, child: Self::Child) -> io::Result<(bool, Vec<u8>)>;
    }
    struct Lean;
    impl Launch for Lean {
        type Input = std::process::ChildStdin;
        type Child = std::process::Child;
        // verus-boundary 226c901c634cc650455e9d763fc31eb4b7dc4a77ef5ce840a6727d01267b2b98 Write the embedded Lake reader to the supplied scratch path via std filesystem I/O.
        fn install(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
            fs::write(path, bytes)
        }
        // verus-boundary 03e1f408c5268cc1a493d55c908b9cb112f4c99e65ef4fb0433da84e6e7b5395 Start the supplied OS command and take its piped stdin from the child.
        fn spawn(&mut self, mut cmd: Command) -> io::Result<(Self::Child, Option<Self::Input>)> {
            let mut child = cmd.spawn()?;
            let stdin = child.stdin.take();
            Ok((child, stdin))
        }
        // verus-boundary 85313bff7d9bbdd69cd7c042e17752b987c74e3e8a8d49c312236aa094b79690 Write all request bytes to the owned stdin handle before it closes.
        fn write(&mut self, mut input: Self::Input, data: &[u8]) -> io::Result<()> {
            input.write_all(data)
        }
        // verus-boundary 77bb19a8cce809e7ba9ac028e7dded5d5bd68f0227716243374849175677f10f Collect the native process status and stdout with Child::wait_with_output.
        fn wait_for(&mut self, child: Self::Child) -> io::Result<(bool, Vec<u8>)> {
            let output = child.wait_with_output()?;
            Ok((output.status.success(), output.stdout))
        }
    }
    struct Session<'a, L> {
        dir: &'a Path,
        launch: L,
    }
    impl<L: Launch> Reader for Session<'_, L> {
        type Error = Box<dyn Error>;
        type File = PathBuf;
        type Command = Command;
        type Input = L::Input;
        type Child = L::Child;
        // verus-boundary a8198bfb70711eb35f72436f1726ae848f71aa214eecf6ba480b19b82780ff7e Install the embedded reader, serialize the original files and localTraces request, and bind lean --run with piped I/O.
        fn prepare(&mut self, files: &[&PathBuf], traces: &[&PathBuf]) -> Result<(Command, Vec<u8>)> {
            let reader = self.dir.join("ModuleArtifactHashes.lean");
            self.launch
                .install(&reader, include_bytes!("../ModuleArtifactHashes.lean"))?;
            let request = serde_json::to_vec(&json!({"files":files,"localTraces":traces,"traces":[]}))?;
            let mut command = Command::new("lean");
            command
                .arg("--run")
                .arg(reader)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped());
            Ok((command, request))
        }
        // verus-boundary 0f6c9c11f35698e7f2ac7463793742deb44a124cd364589ca77b6ace76598b7c Delegate the command to the supplied process launcher.
        fn start(&mut self, command: Command) -> Result<(L::Child, Option<L::Input>)> {
            Ok(self.launch.spawn(command)?)
        }
        // verus-boundary f9dd1f346bb810192e37918c043831578fc6813d7c6df5e34739a8c483ff2e3b Forward the request bytes to the launcher's owned input handle.
        fn send(&mut self, input: L::Input, request: &[u8]) -> Result<()> {
            Ok(self.launch.write(input, request)?)
        }
        // verus-boundary b424b4583255459457b829513cae12532c083644a219b7617ec603f17f330ecf Forward the started child handle to the supplied status and stdout reader.
        fn wait(&mut self, child: L::Child) -> Result<(bool, Vec<u8>)> {
            Ok(self.launch.wait_for(child)?)
        }
        // verus-boundary 24225e1fa79e4c1395a3d544a3a8afbd12027981a7bf4fa6eeec4657cdc9b4e7 Use the original UTF-8 decoder and str::lines splitting rules for Lake stdout.
        fn lines(data: Vec<u8>) -> Result<Vec<String>> {
            Ok(String::from_utf8(data)?
                .lines()
                .map(str::to_owned)
                .collect())
        }
        // verus-boundary 5989a3fe92b540c59bbb53fc1df0cff3a36485da97efad47fd19823e8f4a4269 Convert the selected static diagnostic to the native CLI error type.
        fn problem(reason: &'static str) -> Box<dyn Error> {
            reason.into()
        }
    }
    // verus-boundary 2e2aa2e9d6ffe7d595199ee8996d3f59dfed63298f780224bf32bdbd810556bd Pass the scratch path and ordered inputs to the verified reader with native process support.
    pub(crate) fn readings(dir: &Path, files: &[&PathBuf], traces: &[&PathBuf]) -> Result<Vec<String>> {
        super::readings(&mut Session { dir, launch: Lean }, files, traces)
    }

    impl Local for Files {
        type Doc = Value;
        type File = PathBuf;
        type Error = Box<dyn Error>;
        // verus-boundary 6ca1c25b022275dcf52ba5b1c9bc325113914bd0b86b40ff6ba66d9d16f5decb Read the numbered output path from the native map by module and suffix.
        fn get_file<'a>(&'a self, name: &str, suffix: &str) -> Option<&'a PathBuf> {
            self.get(&(name.to_owned(), suffix.to_owned()))
        }
        // verus-boundary 4e893bc960b7cefc074b4bd7dd78464bf5f00f466c097f1ad44e5d06427a7177 Read all bytes of the supplied scratch file, propagating native filesystem errors.
        fn read_file(path: &PathBuf) -> Result<Vec<u8>> {
            Ok(fs::read(path)?)
        }
        // verus-boundary 2932e2364ce3a1355f123d0d122a58d8d4d965344f0403670b3e44b13bd3d965 Deserialize a JSON value with serde_json, using Option for the native parse result.
        fn parse(data: &[u8]) -> Option<Value> {
            serde_json::from_slice(data).ok()
        }
        // verus-boundary 5989a3fe92b540c59bbb53fc1df0cff3a36485da97efad47fd19823e8f4a4269 Convert the supplied diagnostic to the native CLI error type.
        fn problem(reason: &'static str) -> Box<dyn Error> {
            reason.into()
        }
    }

    impl<'a> Scan<'a> for Files {
        type Targets = std::collections::btree_map::Iter<'a, String, Module>;
        type Rows = BTreeMap<&'a str, Value>;
        type Pending = std::vec::IntoIter<(&'a str, Value)>;

        // verus-boundary b0cd512b7b123068d68167eae1c4dd8c5f1d66f38c6797056355bddc56318192 Read the next native BTreeMap entry and project its borrowed name, two flags and build count.
        fn next(it: &mut Self::Targets) -> Option<Target<'a>> {
            it.next().map(|(name, module)| {
                (
                    name.as_str(),
                    module.plugin_input,
                    module.conditional_backends,
                    module.extra_builds.len(),
                )
            })
        }
        // verus-boundary fb33bf9c330bc3e68e0f2b5bf37628641c3009ae3255048bbe0b273e6a631dd4 Construct an empty BTreeMap with the native order of borrowed module names.
        fn empty_rows() -> Self::Rows {
            BTreeMap::new()
        }
        // verus-boundary 96a813140831f89461b81db34d951c98dcb978d76a2fe280b88787ca46fdd0c1 Provide the serde_json null marker for a module without confirmed readings.
        fn blank() -> Value {
            Value::Null
        }
        // verus-boundary e5f245888b3ad6024f1e8694c0d244eb50991f236a46b88dfe41e5e64cab9d41 Insert the supplied module result in the native map, replacing any previous value.
        fn put(map: &mut Self::Rows, name: &'a str, doc: Value) {
            map.insert(name, doc);
        }
        // verus-boundary cf0c4067d29f849cbf596a8ff6c1c93d92eb20eecdb957dfa8122dc67a76c079 Consume the Rust vector into its ordered owning iterator without cloning JSON values.
        fn into_pending(v: Vec<(&'a str, Value)>) -> Self::Pending {
            v.into_iter()
        }
        // verus-boundary 077312cee10dc348c5d23f55bbeed48c9191b5e793b60039c49fd6dd930e4fc9 Move the next name and JSON row out of the native iterator.
        fn take(it: &mut Self::Pending) -> Option<(&'a str, Value)> {
            it.next()
        }
    }

    // verus-boundary de67b5dca1499ad9b94a3ae9caba4a5b2c8f47de2b948b5fea8d4b61494fae2f Deserialize a serde_json request and forward it to the same archive reader as the CLI.
    pub(crate) fn inspect(request: Value) -> Result<Value> {
        read(serde_json::from_value(request)?)
    }

    // verus-boundary 32196994e22d338e95eae8f0e6f5a36c01a8e089bfc5b654becf44fc6b2eb80c Allocate the private scratch directory, bind the verified extraction and batch reader to native files, and encode the result with its archive digest.
    fn read(req: Request) -> Result<Value> {
        let path = env::temp_dir()
            .canonicalize()?
            .join(format!("compiler-archive-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let dir = Scratch(path);
        let files = extract(&req, &dir.0)?;
        let result = super::read(
            &files,
            req.modules.iter(),
            &mut Session { dir: &dir.0, launch: Lean },
        )?;
        Ok(json!({"archive":req.sha256,"modules":result}))
    }
    // verus-boundary 27638d6d4351101606898b73a5c8ecc18aea6ec810a8ef100712cf09a5842771 Bind file I/O, JSON decoding, the archive reader and native output streams to the verified worker result handler.
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { read(serde_json::from_slice(&fs::read(path)?)?) };
        ExitCode::from(crate::compiler_workers::finish(
            request(),
            |value| println!("{value}"),
            |err| eprintln!("compiler archive: {err}"),
        ))
    }

    #[cfg(test)]
    struct Script {
        fault: &'static str,
        events: Vec<&'static str>,
        stdout: Vec<u8>,
        expected: Vec<u8>,
    }

    #[cfg(test)]
    impl Launch for Script {
        type Input = u8;
        type Child = u8;
        fn install(&mut self, path: &Path, data: &[u8]) -> io::Result<()> {
            assert_eq!(path, Path::new("tmp dir/ModuleArtifactHashes.lean"));
            assert_eq!(data, include_bytes!("../ModuleArtifactHashes.lean"));
            self.events.push("install");
            if self.fault == "install" {
                return Err(io::Error::other("install failed"));
            }
            Ok(())
        }
        fn spawn(&mut self, cmd: Command) -> io::Result<(u8, Option<u8>)> {
            assert_eq!(cmd.get_program(), "lean");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                ["--run", "tmp dir/ModuleArtifactHashes.lean"]
            );
            self.events.push("start");
            if self.fault == "start" {
                return Err(io::Error::other("spawn failed"));
            }
            Ok((
                17,
                if self.fault == "missing" {
                    None
                } else {
                    Some(23)
                },
            ))
        }
        fn write(&mut self, input: u8, data: &[u8]) -> io::Result<()> {
            assert_eq!(input, 23);
            self.events.push("write");
            assert_eq!(data, self.expected);
            if matches!(self.fault, "write" | "both") {
                return Err(io::Error::other("write failed"));
            }
            Ok(())
        }
        fn wait_for(&mut self, child: u8) -> io::Result<(bool, Vec<u8>)> {
            assert_eq!(child, 17);
            self.events.push("wait");
            if matches!(self.fault, "missing" | "wait" | "both") {
                return Err(io::Error::other("wait failed"));
            }
            Ok((
                !matches!(self.fault, "status" | "write"),
                std::mem::take(&mut self.stdout),
            ))
        }
    }

    #[cfg(test)]
    fn invoke(fault: &'static str, stdout: &[u8]) -> (Result<Vec<String>>, Vec<&'static str>) {
        let mut io = Session {
            dir: Path::new("tmp dir"),
            launch: Script {
                fault,
                events: Vec::new(),
                stdout: stdout.to_vec(),
                expected: r#"{"files":["z.olean","中/a.olean"],"localTraces":["a.trace"],"traces":[]}"#.as_bytes().to_vec(),
            },
        };
        let r = super::readings(
            &mut io,
            &[&PathBuf::from("z.olean"), &PathBuf::from("中/a.olean")],
            &[&PathBuf::from("a.trace")],
        );
        (r, io.launch.events)
    }

    #[test]
    fn lake_reader_joins_before_reporting_write_or_status_errors() {
        for (fault, expected, events) in [
            ("install", "install failed", "install"),
            ("start", "spawn failed", "install start"),
            ("missing", "missing Lean reader input", "install start wait"),
            ("wait", "wait failed", "install start write wait"),
            ("both", "wait failed", "install start write wait"),
            ("write", "write failed", "install start write wait"),
            (
                "status",
                "Lake hash reader failed",
                "install start write wait",
            ),
        ] {
            let (r, log) = invoke(fault, &[255]);
            assert_eq!(r.unwrap_err().to_string(), expected);
            assert_eq!(log.join(" "), events);
        }
    }

    #[test]
    fn lake_reader_preserves_file_order_and_requires_one_line_per_input() {
        let (r, log) = invoke("ok", b"z\r\na\ninvalid\n");
        assert_eq!(log, ["install", "start", "write", "wait"]);
        assert_eq!(r.unwrap(), ["z", "a", "invalid"]);
        assert_eq!(invoke("ok", b"z\na\nvalid").0.unwrap(), ["z", "a", "valid"]);
        for data in [b"".as_slice(), b"z\na\n", b"z\na\nvalid\nextra\n"] {
            assert_eq!(
                invoke("ok", data).0.unwrap_err().to_string(),
                "incomplete Lake readings"
            );
        }
        let error = invoke("ok", &[255]).0.unwrap_err();
        assert!(error.downcast_ref::<std::string::FromUtf8Error>().is_some());
    }

    #[test]
    fn trace_sections_require_pairs_and_unique_keys() {
        let root = json!([["deps", 1], ["x", 2], ["x", 3], ["libs", null]]);
        assert_eq!(section(&root, "deps"), Some(&json!(1)));
        assert_eq!(section(&root, "x"), None);
        assert_eq!(section(&root, "libs"), Some(&Value::Null));
        assert!(section(&root, "absent").is_none());
        assert!(section(&json!([["deps", 1], ["deps", 1]]), "deps").is_none());
        assert_eq!(section(&json!([["", 1], ["λ", 2]]), "λ"), Some(&json!(2)));
        for malformed in [
            json!(true),
            json!([]),
            json!(["key"]),
            json!(["k", 1, 2]),
            json!([2, null]),
        ] {
            let invalid = json!([["deps", 1], malformed]);
            assert!(pairs(&invalid).is_none());
            assert!(section(&invalid, "deps").is_none());
        }
        assert!(pairs(&Value::Null).is_none());
        assert_eq!(pairs(&json!([])).unwrap().len(), 0);
    }

    #[test]
    fn trace_empty_checks_every_descendant_and_exact_lake_hash() {
        assert!(hash("0123456789abcdef"));
        assert!(hash("00000000000006bb"));
        for bad in [
            "",
            "0123456789abcde",
            "0123456789abcdef0",
            "0123456789abcdeF",
            "0123456789abcdeg",
            "00000000000006bb\n",
            "0123456789abcdλ",
        ] {
            assert!(!hash(bad), "{bad:?}");
        }
        assert!(empty(&json!([])));
        assert!(empty(&json!("00000000000006bb")));
        let mut tree = json!([["leaf", "00000000000006bb"], ["leaf", []]]);
        for _ in 0..20 {
            tree = json!([["a", NIL], ["b", tree]]);
        }
        assert!(empty(&tree));
        for child in [
            json!("00000000000006bc"),
            json!(""),
            json!(null),
            json!([["x"]]),
            json!([["x", NIL], ["y", false]]),
        ] {
            assert!(!empty(&json!([["a", tree], ["b", [["deeper", child]]]])));
        }
    }

    #[test]
    fn trace_import_modes_keep_pair_order_and_reject_mixed_formats() {
        let h = "0123456789abcdef";
        let legacy = json!([
            ["B transitive imports (legacy)", NIL],
            ["B:importAllArts", h]
        ]);
        assert_eq!(
            edges(&legacy, false),
            Some(vec![json!(["B", "legacy", NIL, h])])
        );
        assert_eq!(edges(&legacy, true), None);
        let modern = json!([
            ["Ω.B transitive imports (public)", h],
            ["Ω.B:importArts", NIL],
            ["Q transitive imports (meta)", NIL],
            ["Q:importArts (meta)", h],
            ["Ω.B transitive imports (all)", h],
            ["Ω.B:importAllArts", h]
        ]);
        assert_eq!(
            edges(&modern, true),
            Some(vec![
                json!(["Ω.B", "public", h, NIL]),
                json!(["Q", "meta", NIL, h]),
                json!(["Ω.B", "all", h, h])
            ])
        );
        assert_eq!(edges(&modern, false), None);
        for modern in [true, false] {
            assert_eq!(edges(&json!(NIL), modern), Some(Vec::new()));
            assert!(edges(&json!([]), modern).is_none());
            assert!(edges(&json!([["a", NIL]]), modern).is_none());
        }
        let mut rows = modern;
        rows[5][0] = json!("Ω.B:importArts");
        assert_eq!(edges(&rows, true), None);
    }

    #[test]
    fn trace_import_names_and_artifacts_must_match_exactly() {
        let h = "0123456789abcdef";
        let two = |title: &str, label: &str, trans: Value, arts: Value| {
            edges(&json!([[title, trans], [label, arts]]), true)
        };
        let title = "B transitive imports (public)";
        let label = "B:importArts";
        for (t, l) in [
            ("B transitive imports (private)", label),
            ("B transitive imports (public", label),
            ("B transitive imports (public))", label),
            ("B transitive imports (PUBLIC)", label),
            ("B transitive imports(public)", label),
            (" transitive imports (public)", ":importArts"),
            ("A\nB transitive imports (public)", "A\nB:importArts"),
            (title, "C:importArts"),
            (title, "B:importArts (meta)"),
            (title, "B:importArts "),
            ("B transitive imports (meta)", label),
        ] {
            assert!(two(t, l, json!(NIL), json!(h)).is_none(), "{t:?}, {l:?}");
        }
        for bad in [
            json!(null),
            json!(0),
            json!(""),
            json!("0123456789abcdeF"),
            json!("0123456789abcde"),
        ] {
            assert_eq!(two(title, label, bad.clone(), json!(h)), None);
            assert_eq!(two(title, label, json!(h), bad), None);
        }
        let name = "Q transitive imports (part)";
        assert_eq!(
            two(
                &format!("{name} transitive imports (public)"),
                &format!("{name}:importArts"),
                json!(NIL),
                json!(h)
            ),
            Some(vec![json!([name, "public", NIL, h])])
        );
    }

    #[cfg(test)]
    fn trace_doc(modern: bool) -> Value {
        let outputs = if modern {
            json!({
                "m":true,"o":["0000000000000001.olean","0000000000000002.olean.server","0000000000000003.olean.private"],
                "rs":"0000000000000004.ir.sig","r":"0000000000000005.ir"
            })
        } else {
            json!({"m":false,"o":["0000000000000001.olean"]})
        };
        json!({"synthetic":false,"schemaVersion":"2025-09-10","outputs":outputs,
            "inputs":[["deps",[["imports",NIL]]],["libs",[["nested",NIL]]]]})
    }

    #[test]
    fn trace_record_requires_original_part_count_suffixes_and_order() {
        let modern = trace_doc(true);
        let read = |doc: &Value| record(doc, false, false, 0);
        assert_eq!(
            read(&modern),
            Some(json!({"parts":["0000000000000001","0000000000000002",
            "0000000000000003","0000000000000004","0000000000000005"],"imports":[],"native":false}))
        );
        let mut legacy = trace_doc(false);
        legacy["inputs"][0][1][0][1] = json!([
            ["B transitive imports (legacy)", NIL],
            ["B:importAllArts", "000000000000000a"]
        ]);
        legacy["outputs"]["rs"] = json!("ignored");
        legacy["outputs"]["r"] = json!(1);
        assert_eq!(
            read(&legacy),
            Some(
                json!({"parts":["0000000000000001"],"imports":[["B","legacy",NIL,"000000000000000a"]],"native":false})
            )
        );
        for (pointer, value) in [
            ("/synthetic", json!(true)),
            ("/synthetic", json!(0)),
            ("/schemaVersion", json!("2025-09-11")),
            ("/outputs/m", json!(false)),
            ("/outputs/m", json!("true")),
            ("/outputs/o", json!(["0000000000000001.olean"])),
            ("/outputs/o/0", json!("0000000000000001olean")),
            ("/outputs/o/0", json!("000000000000000A.olean")),
            ("/outputs/o/1", json!("0000000000000002.olean.private")),
            ("/outputs/o/2", json!("0000000000000003.olean.server")),
            ("/outputs/rs", json!("0000000000000004.ir")),
            ("/outputs/r", json!(null)),
            ("/inputs", json!([["deps", []]])),
            ("/inputs/0/1/0/1", json!([])),
            ("/inputs/0/1", json!([["imports", NIL], ["imports", NIL]])),
        ] {
            let mut bad = modern.clone();
            *bad.pointer_mut(pointer).unwrap() = value;
            assert_eq!(read(&bad), None, "{pointer}: {bad}");
        }
        legacy["outputs"]["o"] = modern["outputs"]["o"].clone();
        assert_eq!(read(&legacy), None);
        assert_eq!(read(&Value::Null), None);
    }

    #[test]
    fn trace_record_distinguishes_native_dependencies_from_empty_inputs() {
        let doc = trace_doc(false);
        for (plugin, conditional, extra, expected) in [
            (false, false, 0, false),
            (true, false, 0, true),
            (false, true, 0, true),
            (false, false, 1, true),
        ] {
            assert_eq!(
                record(&doc, plugin, conditional, extra).unwrap()["native"],
                expected
            );
        }
        for (inputs, expected) in [
            (json!([["deps", [["imports", NIL]]]]), true),
            (
                json!([["libs", NIL], ["deps", [["imports", NIL]]], ["libs", NIL]]),
                true,
            ),
            (
                json!([
                    ["libs", NIL],
                    ["deps", [["other", [["nested", NIL]]], ["imports", NIL]]]
                ]),
                false,
            ),
            (
                json!([
                    ["libs", NIL],
                    ["deps", [["imports", NIL], ["other", "0123456789abcdef"]]]
                ]),
                true,
            ),
            (
                json!([["libs", [["native", null]]], ["deps", [["imports", NIL]]]]),
                true,
            ),
        ] {
            let mut d = doc.clone();
            d["inputs"] = inputs;
            assert_eq!(
                record(&d, false, false, 0).unwrap()["native"],
                expected,
                "{d}"
            );
        }
    }

    #[cfg(test)]
    fn request(name: &str, build: &str) -> Request {
        serde_json::from_value(json!({"archive":"archive","sha256":"","members":[name],"modules":{(name):{"build":build}}})).unwrap()
    }

    #[test]
    fn selected_uses_only_indexed_relative_module_paths() {
        for bad in ["", ".", "A..B", ".A", "A.", "A/B", "../A", "A/."] {
            assert_eq!(
                selected(&request(bad, "pkg")).unwrap_err(),
                "module outside indexed compiler archive",
                "{bad}"
            );
        }
        for root in ["pkg/..", "../pkg", "/pkg", "root/../other"] {
            assert_eq!(selected(&request("A", root)), Err(OUTSIDE), "{root}");
        }
        let mut req = request("A", "pkg");
        req.members.clear();
        assert_eq!(selected(&req), Err(OUTSIDE));
        req.modules.clear();
        assert!(selected(&req).unwrap().is_empty());
        for root in ["", ".", "./", "./."] {
            let table = selected(&request("λ.A-1", root)).unwrap();
            assert_eq!(
                table.get("lib/lean/λ/A-1.trace".as_bytes()),
                Some(&("λ.A-1".to_string(), "trace".to_string()))
            );
        }
    }

    #[test]
    fn selected_keeps_all_eleven_suffixes_and_stops_at_the_first_collision() {
        let mut req = request("A.B", "./pkg//./dir");
        let table = selected(&req).unwrap();
        assert_eq!(table.len(), 11);
        for ext in [
            "trace",
            "olean",
            "olean.hash",
            "olean.server",
            "olean.server.hash",
            "olean.private",
            "olean.private.hash",
            "ir.sig",
            "ir.sig.hash",
            "ir",
            "ir.hash",
        ] {
            let path = format!("pkg/dir/lib/lean/A/B.{ext}");
            assert_eq!(
                table.get(path.as_bytes()),
                Some(&("A.B".to_string(), ext.to_string()))
            );
        }
        // Different roots and different names can address the same file.
        req.members.insert("pkg.lib.lean.A.B".to_string());
        let short = req.modules.get_mut("A.B").unwrap();
        short.build = PathBuf::from("lib/lean/pkg");
        req.modules.insert(
            "pkg.lib.lean.A.B".to_string(),
            serde_json::from_value(json!({"build":"."})).unwrap(),
        );
        assert_eq!(selected(&req), Err("ambiguous compiler artifact"));
        req.modules.insert(
            "zzz".to_string(),
            serde_json::from_value(json!({"build":".."})).unwrap(),
        );
        assert_eq!(selected(&req), Err(AMBIGUOUS));
    }

    #[cfg(test)]
    fn working_dir() -> Result<Scratch> {
        let path = env::temp_dir().join(format!(
            "compiler-archive-test-{}",
            uuid::Uuid::new_v4().simple()
        ));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        Ok(Scratch(path))
    }
    #[cfg(test)]
    fn packed(rows: &[(&str, tar::EntryType, &[u8])]) -> Result<Vec<u8>> {
        let encoder = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
        let mut tar = tar::Builder::new(encoder);
        for &(path, kind, data) in rows {
            let mut h = tar::Header::new_gnu();
            h.set_mode(0o644);
            h.set_entry_type(kind);
            h.set_mtime(0);
            h.set_size(data.len() as u64);
            if kind.is_symlink() {
                h.set_link_name("../outside")?;
            }
            tar.append_data(&mut h, path, data)?;
        }
        Ok(tar.into_inner()?.finish()?)
    }
    #[cfg(test)]
    fn write_request(dir: &Path, bytes: &[u8]) -> Result<Request> {
        let mut r = request("A", "pkg");
        r.archive = dir.join("input");
        fs::write(&r.archive, bytes)?;
        r.sha256 = format!("{:x}", Sha256::digest(bytes));
        Ok(r)
    }

    #[test]
    fn extraction_checks_the_whole_copy_before_parsing_and_cleans_up() -> Result<()> {
        let scratch = working_dir()?;
        let dir = scratch.0.clone();
        let mut bytes = packed(&[("pkg/lib/lean/A.olean", tar::EntryType::Regular, b"data")])?;
        let r = write_request(&dir, &bytes)?;
        // Bytes after the gzip member, extending beyond the first input buffer.
        bytes.resize(65536 + 31, 0xa5);
        fs::write(&r.archive, &bytes)?;
        assert_eq!(
            extract(&r, &dir).unwrap_err().to_string(),
            "compiler archive digest differs"
        );
        assert_eq!(fs::read(dir.join("archive"))?, bytes);
        assert!(!dir.join("0").exists());
        drop(scratch);
        assert!(!dir.exists());

        let scratch = working_dir()?;
        let r = write_request(&scratch.0, &bytes)?;
        let files = extract(&r, &scratch.0)?;
        assert_eq!(files.len(), 1);
        assert_eq!(fs::read(&files[&("A".into(), "olean".into())])?, b"data");
        Ok(())
    }
    #[test]
    fn extraction_uses_numbered_outputs_and_retains_the_seventeenth_hash_byte() -> Result<()> {
        use tar::EntryType::{Regular, Symlink};
        let scratch = working_dir()?;
        let dir = &scratch.0;
        let bytes = packed(&[
            ("pkg/lib/lean/B.olean", Symlink, b""),
            (
                "pkg/lib/lean/A.olean.hash",
                Regular,
                b"0123456789abcdef\nmore",
            ),
            (
                "pkg/lib/lean/A.olean",
                Regular,
                b"a product longer than its hash",
            ),
            ("pkg/lib/lean/A.ir.hash", Regular, b"short"),
            ("pkg/lib/lean/A.ir", Regular, b""),
        ])?;
        let r = write_request(dir, &bytes)?;
        let files = extract(&r, dir)?;
        assert_eq!(files.len(), 4);
        let expected: &[(&str, &[u8])] = &[
            ("olean.hash", b"0123456789abcdef\n"),
            ("olean", b"a product longer than its hash"),
            ("ir.hash", b"short"),
            ("ir", b""),
        ];
        for (i, &(suffix, contents)) in expected.iter().enumerate() {
            let path = &files[&("A".into(), suffix.into())];
            assert_eq!(path, &dir.join(i.to_string()));
            assert_eq!(fs::read(path)?, contents);
        }
        assert!(!dir.join("pkg").exists());
        Ok(())
    }
    #[test]
    fn extraction_stops_on_a_selected_link_or_duplicate_without_overwriting() -> Result<()> {
        use tar::EntryType::{Regular, Symlink};
        let artifact = "pkg/lib/lean/A.olean";
        for duplicate in [false, true] {
            let scratch = working_dir()?;
            let dir = &scratch.0;
            let mut items: Vec<(&str, tar::EntryType, &[u8])> = Vec::new();
            if duplicate {
                items.push((artifact, Regular, b"first"));
                items.push((artifact, Regular, b"replacement"));
            } else {
                items.push((artifact, Symlink, b""));
            }
            items.push(("pkg/lib/lean/A.ir", Regular, b"later"));
            let r = write_request(dir, &packed(&items)?)?;
            assert_eq!(
                extract(&r, dir).unwrap_err().to_string(),
                "invalid archived compiler artifact"
            );
            if duplicate {
                assert_eq!(fs::read(dir.join("0"))?, b"first");
            } else {
                assert!(!dir.join("0").exists());
            }
            assert!(!dir.join("1").exists());
        }
        Ok(())
    }

    #[test]
    fn extraction_propagates_copy_create_and_decoder_errors() -> Result<()> {
        let bytes = packed(&[("pkg/lib/lean/A.trace", tar::EntryType::Regular, b"trace")])?;
        for collision in ["archive", "0"] {
            let scratch = working_dir()?;
            let r = write_request(&scratch.0, &bytes)?;
            let path = scratch.0.join(collision);
            fs::write(&path, b"original")?;
            let e = extract(&r, &scratch.0).unwrap_err();
            assert_eq!(
                e.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::AlreadyExists
            );
            assert_eq!(fs::read(&path)?, b"original");
        }
        let scratch = working_dir()?;
        let r = write_request(&scratch.0, &bytes[..bytes.len() - 4])?;
        assert!(extract(&r, &scratch.0).is_err());
        Ok(())
    }

    #[test]
    fn local_trace_requires_a_decodable_document_and_every_exact_sidecar() -> Result<()> {
        let scratch = working_dir()?;
        let trace = scratch.0.join("trace");
        let mut files = Files::new();
        let read = |f: &Files| {
            candidate(f, "A", false, false, 0)
                .map(|r| r.map(|(_, row, parts)| (row, parts.into_iter().cloned().collect::<Vec<_>>())))
        };
        assert!(read(&files)?.is_none());
        files.insert(("A".into(), "trace".into()), trace.clone());
        assert!(read(&files).is_err());
        for doc in [b"{".as_slice(), b"null", b"{}"] {
            fs::write(&trace, doc)?;
            assert!(read(&files)?.is_none());
        }
        fs::write(&trace, serde_json::to_vec(&trace_doc(true))?)?;
        let mut paths = Vec::new();
        for (i, suffix) in ["olean", "olean.server", "olean.private", "ir.sig", "ir"]
            .iter()
            .enumerate()
        {
            let path = scratch.0.join(suffix);
            let sidecar = scratch.0.join(format!("{suffix}.hash"));
            let key = ("A".to_owned(), suffix.to_string());
            let value = format!("{:016x}", i + 1);
            paths.push(path.clone());
            files.insert(key.clone(), path.clone());
            assert!(read(&files)?.is_none());
            files.insert(("A".to_string(), format!("{suffix}.hash")), sidecar.clone());
            assert!(read(&files).is_err());
            files.remove(&key);
            assert!(read(&files)?.is_none());
            files.insert(key, path);
            for bad in [
                format!("{value}\n"),
                value[..15].to_string(),
                NIL.to_string(),
            ] {
                fs::write(&sidecar, bad)?;
                assert!(read(&files)?.is_none());
            }
            fs::write(&sidecar, value)?;
        }
        let (row, products) = read(&files)?.unwrap();
        assert_eq!(paths, products);
        assert_eq!(row["parts"].as_array().unwrap().len(), 5);
        // No access to later files once an earlier part fails its byte check.
        fs::write(scratch.0.join("olean.hash"), "bad")?;
        fs::remove_file(scratch.0.join("ir.hash"))?;
        assert!(read(&files)?.is_none());
        fs::write(&trace, serde_json::to_vec(&trace_doc(false))?)?;
        fs::write(scratch.0.join("olean.hash"), "0000000000000001")?;
        assert_eq!(read(&files)?.unwrap().1, paths[..1]);
        Ok(())
    }
    #[test]
    fn lake_mismatch_consumes_the_whole_module_before_the_next_result() {
        let readings = ["a", "b", "c", "d", "e", "next"].map(str::to_owned);
        let expected = ["a", "b", "c", "d", "e"].map(Value::from);
        assert_eq!(confirm(&expected, &readings, "valid"), (5, true));
        for i in 0..5 {
            for bad in [json!("other"), Value::Null] {
                let mut row = expected.clone();
                row[i] = bad;
                let (used, ok) = confirm(&row, &readings, "valid");
                assert_eq!((used, ok), (5, false));
                assert_eq!(
                    confirm(&[json!("next")], &readings[used..], "valid"),
                    (1, true)
                );
            }
        }
        for status in ["invalid", "Valid", "valid\n", ""] {
            assert_eq!(confirm(&expected, &readings, status), (5, false));
        }
        assert_eq!(confirm(&expected, &readings[..3], "valid"), (3, false));
        assert_eq!(confirm::<Value>(&[], &readings, "valid"), (0, false));
    }

    #[cfg(test)]
    fn archive_reader(request: Value) -> Session<'static, Script> {
        Session {
            dir: Path::new("tmp dir"),
            launch: Script {
                fault: "",
                events: Vec::new(),
                stdout: Vec::new(),
                expected: serde_json::to_vec(&request).unwrap(),
            },
        }
    }

    #[test]
    fn batch_skips_absent_or_malformed_traces_and_stops_before_launch_on_io_error() -> Result<()> {
        let d = working_dir()?;
        let mut io = archive_reader(Value::Null);
        let mut files = Files::new();
        let mut req = request("A", "pkg");
        req.modules.extend(request("B", "pkg").modules);
        req.modules.extend(request("C", "pkg").modules);
        let empty = BTreeMap::new();
        assert!(super::read(&files, empty.iter(), &mut io)?.is_empty());
        let path = d.0.join("A.trace");
        let late = d.0.join("C.trace");
        files.insert(("A".into(), "trace".into()), path.clone());
        files.insert(("C".into(), "trace".into()), late.clone());
        fs::write(&path, b"{")?;
        fs::write(&late, b"null")?;
        assert_eq!(
            super::read(&files, req.modules.iter(), &mut io)?,
            BTreeMap::from([("A", Value::Null), ("B", Value::Null), ("C", Value::Null)])
        );
        fs::write(&path, serde_json::to_vec(&trace_doc(false))?)?;
        files.insert(("A".into(), "olean".into()), d.0.join("A.olean"));
        let hash = d.0.join("A.hash");
        fs::write(&hash, b"0000000000000001")?;
        files.insert(("A".into(), "olean.hash".into()), hash);
        fs::remove_file(&late)?;
        let err = super::read(&files, req.modules.iter(), &mut io).unwrap_err();
        assert_eq!(
            err.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::NotFound
        );
        files.insert(("A".into(), "trace".into()), d.0.clone());
        let first = super::read(&files, req.modules.iter(), &mut io).unwrap_err();
        assert_eq!(
            first.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::IsADirectory
        );
        assert!(io.launch.events.is_empty());
        Ok(())
    }

    #[test]
    fn batch_keeps_module_boundaries_for_hashes_statuses_and_missing_rows() -> Result<()> {
        let d = working_dir()?;
        let mut files = Files::new();
        let mut req = request("B", "pkg");
        let mut products = Vec::new();
        let mut traces = Vec::new();
        let mut hashes = Vec::new();
        for name in ["A", "C", "D"] {
            req.modules.extend(request(name, "pkg").modules);
            let modern = name == "A";
            let trace = d.0.join(format!("{name}.trace"));
            fs::write(&trace, serde_json::to_vec(&trace_doc(modern))?)?;
            files.insert((name.to_owned(), "trace".into()), trace.clone());
            traces.push(trace);
            let suffixes = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];
            for (i, ext) in suffixes[..if modern { 5 } else { 1 }].iter().enumerate() {
                let product = d.0.join(format!("{name}.{ext}"));
                let sidecar = d.0.join(format!("{name}.{ext}.hash"));
                let hash = format!("{:016x}", i + 1);
                fs::write(&sidecar, &hash)?;
                hashes.push(hash);
                products.push(product.clone());
                files.insert((name.to_owned(), ext.to_string()), product);
                files.insert((name.to_owned(), format!("{ext}.hash")), sidecar);
            }
        }
        let mut io = archive_reader(json!({"files":products,"localTraces":traces,"traces":[]}));
        for (mismatch, status) in [(false, "valid"), (true, "valid"), (false, "Valid")] {
            let mut lines = hashes.clone();
            if mismatch {
                lines[0] = "bad".into();
            }
            lines.extend(["valid", status, "valid"].map(str::to_owned));
            io.launch.stdout = lines.join("\n").into_bytes();
            io.launch.events.clear();
            let rows = super::read(&files, req.modules.iter(), &mut io)?;
            assert_eq!(io.launch.events, ["install", "start", "write", "wait"]);
            assert_eq!(rows.len(), 4);
            let single = json!({"parts":["0000000000000001"],"imports":[],"native":false});
            assert_eq!(
                rows["A"],
                if mismatch {
                    Value::Null
                } else {
                    json!({"parts":hashes[..5].to_vec(),"imports":[],"native":false})
                }
            );
            assert_eq!(rows["B"], Value::Null);
            assert_eq!(
                rows["C"],
                if status == "valid" {
                    single.clone()
                } else {
                    Value::Null
                }
            );
            assert_eq!(rows["D"], single);
        }
        for (fault, reason) in [
            ("", INCOMPLETE),
            ("status", FAILED_READER),
            ("write", "write failed"),
        ] {
            io.launch.fault = fault;
            io.launch.events.clear();
            io.launch.stdout = b"one\nvalid\n".to_vec();
            assert_eq!(
                super::read(&files, req.modules.iter(), &mut io)
                    .unwrap_err()
                    .to_string(),
                reason
            );
            assert_eq!(io.launch.events, ["install", "start", "write", "wait"]);
        }
        Ok(())
    }

    #[test]
    fn archive_entry_points_keep_empty_results_and_reject_unknown_request_fields() -> Result<()> {
        let d = working_dir()?;
        let bytes = packed(&[])?;
        let r = write_request(&d.0, &bytes)?;
        let mut req = json!({"archive":r.archive,"sha256":r.sha256,"members":["A"],"modules":{"A":{"build":"pkg"}}});
        assert_eq!(
            inspect(req.clone())?,
            json!({"archive":r.sha256,"modules":{"A":null}})
        );
        req["unexpected"] = json!(true);
        assert!(
            inspect(req.clone())
                .unwrap_err()
                .to_string()
                .contains("unknown field")
        );
        let path = d.0.join("request.json");
        fs::write(&path, serde_json::to_vec(&req)?)?;
        assert_eq!(run(path.as_os_str()), ExitCode::FAILURE);
        req.as_object_mut().unwrap().remove("unexpected");
        fs::write(&path, serde_json::to_vec(&req)?)?;
        assert_eq!(run(path.as_os_str()), ExitCode::SUCCESS);
        Ok(())
    }
}
