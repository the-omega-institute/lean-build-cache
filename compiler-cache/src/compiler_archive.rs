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
    struct Module {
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
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    type Files = BTreeMap<(String, String), PathBuf>;

    fn selected(req: &Request) -> Result<BTreeMap<Vec<u8>, (String, String)>> {
        let mut entries = BTreeMap::new();
        for (name, module) in &req.modules {
            if !req.members.contains(name)
                || name.contains('/')
                || name.split('.').any(str::is_empty)
                || module
                    .build
                    .components()
                    .any(|p| !matches!(p, Component::Normal(_) | Component::CurDir))
            {
                return Err("module outside indexed compiler archive".into());
            }
            let mut prefix = PathBuf::new();
            for p in module.build.components() {
                if let Component::Normal(c) = p {
                    prefix.push(c);
                }
            }
            prefix.push("lib/lean");
            prefix.push(name.replace('.', "/"));
            for suffix in std::iter::once("trace".to_owned()).chain(
                PARTS
                    .iter()
                    .flat_map(|p| [p.to_string(), format!("{p}.hash")]),
            ) {
                let key = prefix
                    .with_extension(&suffix)
                    .as_os_str()
                    .as_encoded_bytes()
                    .to_vec();
                if entries.insert(key, (name.clone(), suffix)).is_some() {
                    return Err("ambiguous compiler artifact".into());
                }
            }
        }
        Ok(entries)
    }

    fn extract(req: &Request, dir: &Path) -> Result<Files> {
        let wanted = selected(req)?;
        let mut files = Files::new();
        // Verify the same bytes that will be parsed, including any trailing data.
        let compressed = dir.join("archive");
        let mut copy = File::create_new(&compressed)?;
        let mut input = File::open(&req.archive)?;
        let mut sha = Sha256::new();
        let mut buf = [0; 65536];
        loop {
            let n = input.read(&mut buf)?;
            if n == 0 {
                break;
            }
            sha.update(&buf[..n]);
            copy.write_all(&buf[..n])?;
        }
        drop(copy);
        if format!("{:x}", sha.finalize()) != req.sha256 {
            return Err("compiler archive digest differs".into());
        }
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(File::open(compressed)?));
        for entry in tar.entries()? {
            let mut e = entry?;
            let Some(key) = wanted.get(e.path_bytes().as_ref()) else {
                continue;
            };
            if !selected_entry(e.header().entry_type().is_file(), files.contains_key(key)) {
                return Err("invalid archived compiler artifact".into());
            }
            let path = dir.join(files.len().to_string());
            let mut f = File::create_new(&path)?;
            let size = if key.1.ends_with(".hash") {
                e.size().min(17)
            } else {
                e.size()
            };
            if io::copy(&mut e.by_ref().take(size), &mut f)? != size {
                return Err("truncated compiler artifact".into());
            }
            files.insert(key.clone(), path);
        }
        io::copy(&mut tar.into_inner(), &mut io::sink())?;
        Ok(files)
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

    pub(crate) fn inspect(request: Value) -> Result<Value> {
        read(serde_json::from_value(request)?)
    }

    fn read(req: Request) -> Result<Value> {
        let path = env::temp_dir()
            .canonicalize()?
            .join(format!("compiler-archive-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let dir = Scratch(path);
        let files = extract(&req, &dir.0)?;
        let mut result = BTreeMap::new();
        let mut pending = Vec::new();
        let mut products = Vec::new();
        let mut traces = Vec::new();
        'modules: for (name, module) in &req.modules {
            result.insert(name, Value::Null);
            let file = |s: &str| files.get(&(name.clone(), s.to_owned()));
            let Some(path) = file("trace") else { continue };
            let Ok(doc) = serde_json::from_slice::<Value>(&fs::read(path)?) else {
                continue;
            };
            let Some(row) = record(
                &doc,
                module.plugin_input,
                module.conditional_backends,
                module.extra_builds.len(),
            ) else {
                continue;
            };
            let mut parts = Vec::new();
            for (hash, suffix) in row["parts"]
                .as_array()
                .ok_or("missing parts")?
                .iter()
                .zip(PARTS)
            {
                let (Some(f), Some(sidecar)) = (file(suffix), file(&format!("{suffix}.hash")))
                else {
                    continue 'modules;
                };
                if fs::read(sidecar)? != hash.as_str().ok_or("missing hash")?.as_bytes() {
                    continue 'modules;
                }
                parts.push(f);
            }
            products.extend(parts);
            traces.push(path);
            pending.push((name, row));
        }
        if !pending.is_empty() {
            let actual = readings(&dir.0, &products, &traces)?;
            let (hashes, statuses) = actual.split_at(products.len());
            let mut hashes = hashes.iter();
            for ((name, row), status) in pending.into_iter().zip(statuses) {
                let expected = row["parts"].as_array().ok_or("missing parts")?;
                let verified = expected
                    .iter()
                    .zip(hashes.by_ref())
                    .filter(|(a, b)| a.as_str() == Some(b.as_str()))
                    .count();
                if verified_module(status == "valid", expected.len(), verified) {
                    result.insert(name, row);
                }
            }
        }
        Ok(json!({"archive":req.sha256,"modules":result}))
    }
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { read(serde_json::from_slice(&fs::read(path)?)?) };
        match request() {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler archive: {e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    struct Script {
        fault: &'static str,
        events: Vec<&'static str>,
        stdout: Vec<u8>,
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
            assert_eq!(
                data,
                r#"{"files":["z.olean","中/a.olean"],"localTraces":["a.trace"],"traces":[]}"#
                    .as_bytes()
            );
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
}
