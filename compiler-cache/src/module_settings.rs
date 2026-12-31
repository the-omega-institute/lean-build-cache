//! Lake configuration projection shared by the leaf reader and publication planner.
#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Checked<V, T> = std::result::Result<T, <V as Json>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Json:Sized{
    type Fault;
    spec fn failure(s:Text)->Self::Fault;
    fn error(s:&'static str)->(e:Self::Fault) ensures e==Self::failure(s@);
    spec fn member(&self,k:Text)->Option<&Self>;
    fn entry<'a>(&'a self,k:&str)->(v:Option<&'a Self>) ensures v==self.member(k@);
    spec fn items(&self)->Option<Seq<Self>>;
    fn array(&self)->(v:Option<&[Self]>) ensures self.items()==match v{None=>None,Some(xs)=>Some(xs@)};
}
spec fn elements<V:Json>(v:&V,k:Text)->Checked<V,Seq<V>>{
    match v.member(k){
        None=>Ok(Seq::empty()),
        Some(a)=>match a.items(){
            None=>Err(V::failure("expected Lake configuration array"@)),
            Some(xs)=>Ok(xs),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Json: Sized {
    type Fault;
    fn error(s: &'static str) -> Self::Fault;
    fn entry<'a>(&'a self, k: &str) -> Option<&'a Self>;
    fn array(&self) -> Option<&[Self]>;
}
#[cfg(not(verus_keep_ghost))]
impl Json for Value {
    type Fault = Box<dyn std::error::Error>;
    // verus-boundary dfda9fa252e06dafd03178a56ad73123f7e60efbb28c895ce9e039caaa993e3a Box the original static Lake diagnostic without rewriting it.
    fn error(s: &'static str) -> Self::Fault {
        s.into()
    }
    // verus-boundary e593a1a6e06d7f56bedc9fdf2405a21881ab89e21a12f6e6fc2363c4fc0a225b Observe field presence in serde_json, preserving an explicit null.
    fn entry<'a>(&'a self, k: &str) -> Option<&'a Self> {
        self.get(k)
    }
    // verus-boundary 3100da0050f8d22cbeb2d5b8ae6c31b4b95d8847e0c528ef6aaec2bbcf31c4ff Borrow an ordered array from serde_json without converting other kinds.
    fn array(&self) -> Option<&[Self]> {
        self.as_array().map(Vec::as_slice)
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    elements(v,field@)==match out{Err(e)=>Err(e),Ok(xs)=>Ok(xs@)},
))]
fn array_rows<'a, V: Json>(v: &'a V, field: &str) -> Checked<V, &'a [V]> {
    match v.entry(field) {
        None => {
            let empty: &[V] = &[];
            #[cfg(verus_keep_ghost)]
            proof! {assert(empty@==Seq::<V>::empty());}
            Ok(empty)
        }
        Some(a) => match a.array() {
            Some(xs) => Ok(xs),
            None => Err(V::error("expected Lake configuration array")),
        },
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 967701f76b0feb9eb767d596ee2613113bc2b37e337d0c5f1e47dd829c0b4216 Preserve the existing borrowed Value interface and delegate to verified array_rows.
pub(crate) fn rows<'a>(value: &'a Value, field: &str) -> Result<&'a [Value]> {
    array_rows(value, field)
}
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
verus! {
trait Selector:Json{
    spec fn text(&self)->Option<&str>;
    fn string(&self)->(s:Option<&str>) ensures s==self.text();
    spec fn field(&self,k:Text)->&Self;
    fn at<'a>(&'a self,k:&str)->(v:&'a Self) ensures v==self.field(k@);
    fn copy(&self)->(v:Self) ensures v==*self;
}
spec fn matches_component(p:Seq<u8>,name:Seq<u8>,glob:bool)->bool{
    let n=p.len() as int;
    let tail=glob && n>=2 && p[n-2]==46 && (p[n-1]==42 || p[n-1]==43);
    let k=if tail{n-2}else{n};
    &&& name.len()>=k
    &&& name.take(k)==p.take(k)
    &&& if name.len()==k{!tail || p[n-1]==42}
        else{(!glob || tail) && name[k]==46}
}
spec fn selected<V:Selector>(xs:Seq<V>,n:Seq<u8>,glob:bool)->Checked<V,bool>
    decreases xs.len()
{
    if xs.len()==0{Ok(false)}
    else{match xs[0].text(){
        None=>Err(V::failure(if glob{"invalid Lake library selector"@}else{"invalid Lake library root"@})),
        Some(p)=>if matches_component(p.spec_bytes(),n,glob){Ok(true)}else{selected(xs.drop_first(),n,glob)},
    }}
}
spec fn owns<V:Selector>(lib:&V,n:Seq<u8>)->Checked<V,bool>{
    let roots=match lib.member("roots"@){
        None=>Some(seq![*lib.field("name"@)]),
        Some(v)=>v.items(),
    };
    match roots{
        None=>Err(V::failure("invalid Lake roots"@)),
        Some(rs)=>match selected(rs,n,false){
            Ok(false)=>match elements(lib,"globs"@){
                Err(e)=>Err(e),Ok(gs)=>selected(gs,n,true),
            },
            r=>r,
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Selector: Json {
    fn string(&self) -> Option<&str>;
    fn at<'a>(&'a self, k: &str) -> &'a Self;
    fn copy(&self) -> Self;
}
#[cfg(not(verus_keep_ghost))]
impl Selector for Value {
    // verus-boundary 5dfbbfc86e57d1566e500706a70516686a9be8c8cc6391468554f8edfe251f7b Return the borrowed JSON string without converting any other JSON kind.
    fn string(&self) -> Option<&str> {
        self.as_str()
    }
    // verus-boundary da0f87dfcf5e617a98b7efbbdb60ae9fb96fe31d9690db587451ca74233f6377 Use serde_json indexing to preserve the null fallback for a missing name.
    fn at<'a>(&'a self, k: &str) -> &'a Self {
        &self[k]
    }
    // verus-boundary 86369f413e14f9cd5a9a6ebb565fe53bf03f35452526c81bbd29c283715037f0 Copy the exact native JSON value into the original owned configuration.
    fn copy(&self) -> Self {
        self.clone()
    }
}

// Roots include descendants. A literal glob selects only itself, and .+ excludes the root.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==matches_component(p@,name@,glob)))]
fn component(p: &[u8], name: &[u8], glob: bool) -> bool {
    let n = p.len();
    let suffix = glob && n >= 2 && p[n - 2] == b'.' && (p[n - 1] == b'*' || p[n - 1] == b'+');
    let k = if suffix { n - 2 } else { n };
    if name.len() < k {
        return false;
    }
    if name.len() == k {
        if suffix && p[n - 1] == b'+' {
            return false;
        }
    } else if (glob && !suffix) || name[k] != b'.' {
        return false;
    }
    prefix_equal(p, name, k)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>
    requires k<=p.len(), k<=name.len(),
    ensures ok==(p@.take(k as int)==name@.take(k as int)),
))]
fn prefix_equal(p: &[u8], name: &[u8], k: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=k,k<=p.len(),k<=name.len(),
            forall|j:int|0<=j<i ==> #[trigger] p@[j]==name@[j],
        decreases k-i,
    ))]
    while i < k {
        if p[i] != name[i] {
            #[cfg(verus_keep_ghost)]
            proof! {assert(p@.take(k as int)[i as int]!=name@.take(k as int)[i as int]);assert(p@.take(k as int)!=name@.take(k as int));}
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(p@.take(k as int),name@.take(k as int));}
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==selected(xs@,name.spec_bytes(),glob)))]
fn matches_any<V: Selector>(xs: &[V], name: &str, glob: bool) -> Checked<V, bool> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),selected(xs@,name.spec_bytes(),glob)==selected(xs@.skip(i as int),name.spec_bytes(),glob),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        let Some(pattern) = xs[i].string() else {
            return Err(V::error(if glob {
                "invalid Lake library selector"
            } else {
                "invalid Lake library root"
            }));
        };
        if component(pattern.as_bytes(), name.as_bytes(), glob) {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==owns(lib,name.spec_bytes())))]
fn library_owns<V: Selector>(lib: &V, name: &str) -> Checked<V, bool> {
    let fallback: &[V] = &[lib.at("name").copy()];
    #[cfg(verus_keep_ghost)]
    proof! {assert(fallback@==seq![*lib.field("name"@)]);}
    let roots = match lib.entry("roots") {
        None => fallback,
        Some(value) => match value.array() {
            None => return Err(V::error("invalid Lake roots")),
            Some(xs) => xs,
        },
    };
    if matches_any(roots, name, false)? {
        return Ok(true);
    }
    matches_any(array_rows(lib, "globs")?, name, true)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Project:Selector{
    spec fn object(&self)->bool;
    fn is_object_value(&self)->(r:bool) ensures r==self.object();
    spec fn excluding(self,k:Text)->Self;
    fn remove_field(&mut self,k:&str) ensures *final(self)==old(self).excluding(k@);
}
spec fn projected_libs<V:Project>(xs:Seq<V>,name:Seq<u8>,kept:Seq<V>)->Checked<V,Seq<V>>
    decreases xs.len()
{
    if xs.len()==0{Ok(kept)}else{
        let lib=xs[0];
        match owns(&lib,name){
            Err(e)=>Err(e),
            Ok(false)=>projected_libs(xs.drop_first(),name,kept),
            Ok(true)=>if !lib.object(){Err(V::failure("invalid lean_lib"@))}
            else{projected_libs(xs.drop_first(),name,kept.push(lib.excluding("roots"@).excluding("globs"@)))},
        }
    }
}
spec fn accepts_exe<V:Project>(e:&V,n:Text)->bool{
    let root=match e.member("root"@){None=>e.field("name"@),Some(r)=>r};
    root.text() matches Some(s) && s@==n
}
spec fn projected_exes<V:Project>(xs:Seq<V>,name:Text,kept:Seq<V>)->Seq<V>
    decreases xs.len()
{
    if xs.len()==0{kept}else{
        projected_exes(xs.drop_first(),name,if accepts_exe(&xs[0],name){kept.push(xs[0])}else{kept})
    }
}
spec fn projection<V:Project>(data:&V,n:&str)->Checked<V,(Seq<V>,Seq<V>)>{
    match elements(data,"lean_lib"@){
        Err(e)=>Err(e),
        Ok(libs)=>match projected_libs(libs,n.spec_bytes(),Seq::empty()){
            Err(e)=>Err(e),
            Ok(kept)=>match elements(data,"lean_exe"@){
                Err(e)=>Err(e),
                Ok(exes)=>Ok((kept,projected_exes(exes,n@,Seq::empty()))),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Project: Selector {
    fn is_object_value(&self) -> bool;
    fn remove_field(&mut self, k: &str);
}
#[cfg(not(verus_keep_ghost))]
impl Project for Value {
    // verus-boundary 21ebe8cea870b6c199d819a3beb7c0af8c10fe1890eed7580fa6671847375b87 Inspect the JSON kind without coercion.
    fn is_object_value(&self) -> bool {
        self.is_object()
    }
    // verus-boundary ece9460a3e520a5cde317ecf4c5f64da884a1540101b5c86433d3e6fcc8ebc3e Remove one named JSON member using the native map operation.
    fn remove_field(&mut self, k: &str) {
        let _ = self.as_object_mut().and_then(|fields| fields.remove(k));
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    projected_libs(xs@,name.spec_bytes(),Seq::empty())==match out{Err(e)=>Err(e),Ok(v)=>Ok(v@)},
))]
fn libraries<V: Project>(xs: &[V], name: &str) -> Checked<V, Vec<V>> {
    let mut kept = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),kept.len()<=i,projected_libs(xs@,name.spec_bytes(),Seq::empty())==projected_libs(xs@.skip(i as int),name.spec_bytes(),kept@),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        let lib = &xs[i];
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        if library_owns(lib, name)? {
            if !lib.is_object_value() {
                return Err(V::error("invalid lean_lib"));
            }
            let mut projected = lib.copy();
            projected.remove_field("roots");
            projected.remove_field("globs");
            kept.push(projected);
        }
        i += 1;
    }
    Ok(kept)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==projected_exes(xs@,name@,Seq::empty())))]
fn executables<V: Project>(xs: &[V], name: &str) -> Vec<V> {
    let mut kept = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),kept.len()<=i,projected_exes(xs@,name@,Seq::empty())==projected_exes(xs@.skip(i as int),name@,kept@),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        let e = &xs[i];
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        let declared = e.entry("root");
        let fallback = e.at("name");
        let root = match declared {
            Some(r) => r,
            None => fallback,
        };
        if let Some(label) = root.string() {
            if label == name {
                kept.push(e.copy());
            }
        }
        i += 1;
    }
    kept
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    projection(data,name)==match out{Err(e)=>Err(e),Ok((ls,es))=>Ok((ls@,es@))},
))]
fn targets<V: Project>(data: &V, name: &str) -> Checked<V, (Vec<V>, Vec<V>)> {
    let ls = libraries(array_rows(data, "lean_lib")?, name)?;
    let es = executables(array_rows(data, "lean_exe")?, name);
    Ok((ls, es))
}

#[cfg(verus_keep_ghost)]
verus! {
struct Fields<'a>{names:Ghost<Seq<&'a String>>}
trait Scope:Project{
    spec fn keys(&self)->Option<Seq<Text>>;
    spec fn remaining(it:&Fields<'_>)->Seq<Text>;
    fn fields(&self)->(r:Option<Fields<'_>>) ensures self.keys()==match r{
        None=>None,Some(it)=>Some(Self::remaining(&it)),
    };
    fn next<'a>(it:&mut Fields<'a>)->(k:Option<&'a String>) ensures match k{
        None=>Self::remaining(old(it)).len()==0,
        Some(n)=>Self::remaining(old(it)).len()>0 && n@==Self::remaining(old(it))[0]
            && Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
    };
}
spec fn ordinary_field(n:Text)->bool{
    n=="name"@ || n=="version"@ || n=="srcDir"@ || n=="buildDir"@ || n=="packagesDir"@
    || n=="leanOptions"@ || n=="weakLeanArgs"@ || n=="lean_lib"@ || n=="lean_exe"@ || n=="root"@
}
spec fn known_fields(xs:Seq<Text>)->bool
    decreases xs.len()
{
    xs.len()==0 || (ordinary_field(xs[0]) && known_fields(xs.drop_first()))
}
spec fn ordinary_args<V:Scope>(xs:Seq<V>)->bool{
    xs.len()==0 || (xs.len()==1 && (xs[0].text() matches Some(x) && x@=="-j1"@))
}
spec fn custom_scope<V:Scope>(v:&V)->Checked<V,bool>{
    match v.keys(){
        None=>Err(V::failure("invalid Lake scope"@)),
        Some(ks)=>match elements(v,"weakLeanArgs"@){
            Err(e)=>Err(e),
            Ok(xs)=>Ok(!known_fields(ks) || !ordinary_args(xs)),
        }
    }
}
spec fn inspected<V:Scope>(xs:Seq<V>,prior:bool)->Checked<V,bool>
    decreases xs.len()
{
    if xs.len()==0{Ok(prior)}
    else{match custom_scope(&xs[0]){
        Err(e)=>Err(e),Ok(b)=>inspected(xs.drop_first(),prior || b),
    }}
}
spec fn classification<V:Scope>(base:&V,ls:Seq<V>,es:Seq<V>)->Checked<V,bool>{
    match custom_scope(base){
        Err(e)=>Err(e),
        Ok(b)=>match inspected(ls,b){
            Err(e)=>Err(e),Ok(c)=>inspected(es,c),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
type Fields<'a> = serde_json::map::Keys<'a>;
#[cfg(not(verus_keep_ghost))]
trait Scope: Project {
    fn fields(&self) -> Option<Fields<'_>>;
    fn next<'a>(it: &mut Fields<'a>) -> Option<&'a String>;
}
#[cfg(not(verus_keep_ghost))]
impl Scope for Value {
    // verus-boundary 7e10604544f1b3b02711ef73dd77dec9d4806b68d3eabf469cec8002ddfba8a9 Borrow the native ordered JSON field names only for an object.
    fn fields(&self) -> Option<Fields<'_>> {
        self.as_object().map(Map::keys)
    }
    // verus-boundary dc9c4e853854a3a8231714b0cadd1c507ca857e13cecbfb7be1133390cc5adb8 Advance the serde_json map iterator by one original key.
    fn next<'a>(it: &mut Fields<'a>) -> Option<&'a String> {
        it.next()
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ordinary_field(k@)))]
fn ordinary(k: &str) -> bool {
    k == "name"
        || k == "version"
        || k == "srcDir"
        || k == "buildDir"
        || k == "packagesDir"
        || k == "leanOptions"
        || k == "weakLeanArgs"
        || k == "lean_lib"
        || k == "lean_exe"
        || k == "root"
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==known_fields(V::remaining(&fields))))]
fn all_ordinary<V: Scope>(fields: Fields<'_>) -> bool {
    let mut it = fields;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant known_fields(V::remaining(&it))==known_fields(V::remaining(&fields)),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some(key) = V::next(&mut it) else {
            return true;
        };
        if !ordinary(key.as_str()) {
            return false;
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==custom_scope(scope)))]
fn custom<V: Scope>(scope: &V) -> Checked<V, bool> {
    let Some(fields) = scope.fields() else {
        return Err(V::error("invalid Lake scope"));
    };
    let args = array_rows(scope, "weakLeanArgs")?;
    if !all_ordinary::<V>(fields) {
        return Ok(true);
    }
    Ok(!(args.is_empty() || (args.len() == 1 && args[0].string() == Some("-j1"))))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==inspected(xs@,prior)))]
fn inspect<V: Scope>(xs: &[V], prior: bool) -> Checked<V, bool> {
    let mut found = prior;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),inspected(xs@,prior)==inspected(xs@.skip(i as int),found),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        // A previous custom option does not exempt later scopes from validation.
        if custom(&xs[i])? {
            found = true;
        }
        i += 1;
    }
    Ok(found)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==classification(base,ls@,es@)))]
fn classify<V: Scope>(base: &V, ls: &[V], es: &[V]) -> Checked<V, bool> {
    let initial = custom(base)?;
    let libraries = inspect(ls, initial)?;
    inspect(es, libraries)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Settings:Scope{
    spec fn empty()->Self;
    fn object_value()->(v:Self) ensures v==Self::empty();
    spec fn with(self,k:Text,value:Self)->Self;
    fn put(&mut self,k:&str,value:Self) ensures *final(self)==old(self).with(k@,value);
    spec fn array_value(xs:Seq<Self>)->Self;
    fn list(xs:Vec<Self>)->(v:Self) ensures v==Self::array_value(xs@);
}
spec fn excluded(k:Text)->bool{
    k=="require"@ || k=="lean_lib"@ || k=="lean_exe"@ || k=="defaultTargets"@ ||
    k=="testDriver"@ || k=="lintDriver"@ || k=="keywords"@ || k=="version"@
}
spec fn retained<V:Settings>(v:&V,ks:Seq<Text>,base:V)->V
    decreases ks.len()
{
    if ks.len()==0{base}else{
        let k=ks[0];
        retained(v,ks.drop_first(),if excluded(k){base}else{base.with(k,*v.field(k))})
    }
}
spec fn baseline<V:Settings>(v:&V)->Checked<V,V>{
    match v.keys(){
        None=>Err(V::failure("invalid Lake project configuration"@)),
        Some(ks)=>Ok(retained(v,ks,V::empty())),
    }
}
spec fn projected<V:Settings>(v:&V,n:&str)->Checked<V,(V,bool)>{
    match baseline(v){
        Err(e)=>Err(e),
        Ok(base)=>match projection(v,n){
            Err(e)=>Err(e),
            Ok((ls,es))=>match classification(&base,ls,es){
                Err(e)=>Err(e),
                Ok(custom)=>Ok((base.with("lean_lib"@,V::array_value(ls)).with("lean_exe"@,V::array_value(es)),custom)),
            },
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Settings: Scope {
    fn object_value() -> Self;
    fn put(&mut self, k: &str, value: Self);
    fn list(xs: Vec<Self>) -> Self;
}
#[cfg(not(verus_keep_ghost))]
impl Settings for Value {
    // verus-boundary b5a5e54e86fddae2e72f90fcfcb2ec38eb63d185fb77dcd833dae398e9a7a9bf Construct an empty native JSON object for the projected settings.
    fn object_value() -> Self {
        Value::Object(Map::new())
    }
    // verus-boundary 0d01f1df0d97b8393079d5b45e32590c9bf56d3bda2093a279c01b193526559c Store one supplied value under the supplied JSON member name.
    fn put(&mut self, k: &str, value: Self) {
        self[k] = value;
    }
    // verus-boundary 9004f109e20853907bb1242bd4835a53531527edb964d3f3d4bcf7d902361a55 Wrap a native ordered vector as a JSON array without reordering its elements.
    fn list(xs: Vec<Self>) -> Self {
        Value::Array(xs)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==excluded(k@)))]
fn omit(k: &str) -> bool {
    k == "require"
        || k == "lean_lib"
        || k == "lean_exe"
        || k == "defaultTargets"
        || k == "testDriver"
        || k == "lintDriver"
        || k == "keywords"
        || k == "version"
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==baseline(config)))]
fn base_settings<V: Settings>(config: &V) -> Checked<V, V> {
    let Some(mut keys) = config.fields() else {
        return Err(V::error("invalid Lake project configuration"));
    };
    let mut base = V::object_value();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant baseline(config)==Ok(retained(config,V::remaining(&keys),base)),
        decreases V::remaining(&keys).len(),
    ))]
    loop {
        let Some(k) = V::next(&mut keys) else {
            return Ok(base);
        };
        if !omit(k.as_str()) {
            base.put(k.as_str(), config.at(k.as_str()).copy());
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==projected(config,name)))]
fn project_settings<V: Settings>(config: &V, name: &str) -> Checked<V, (V, bool)> {
    let mut settings = base_settings(config)?;
    let (libraries, executables) = targets(config, name)?;
    let custom = classify(&settings, &libraries, &executables)?;
    settings.put("lean_lib", V::list(libraries));
    settings.put("lean_exe", V::list(executables));
    Ok((settings, custom))
}
// Only the original multi-package installation published version-bearing
// keys. A default build can also run in an unrelated standalone checkout.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if repo is None || (repo is Some && repo->Some_0@ == "the-omega-institute/trureturing"@)
        { registration } else { Ok(false) },
))]
fn published_format<E>(
    repo: Option<&str>,
    registration: std::result::Result<bool, E>,
) -> std::result::Result<bool, E> {
    if repo.is_none() || repo == Some("the-omega-institute/trureturing") {
        registration
    } else {
        Ok(false)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e27d10526292914ed43290c92a52a8407a3c7635ff24eb03fc138449585970f2 Observe the same regular Reg pin as source discovery, distinguishing absence from malformed and unreadable pins.
pub(crate) fn workspace_format(root: &std::path::Path) -> Result<bool> {
    let registration = match std::fs::symlink_metadata(root.join("Reg/lakefile.toml")) {
        Ok(m) if m.is_file() => Ok(true),
        Ok(_) => Err("invalid release pin Reg/lakefile.toml".into()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.into()),
    };
    published_format(option_env!("LEAN_CACHE_REPOSITORY"), registration)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == match projected(config,name) {
        Ok((v,custom)) => match config.member("version"@) {
            Some(version) if published => Ok((v.with("version"@,*version),custom)),
            _ => Ok((v,custom)),
        },
        Err(e) => Err(e),
    },
))]
fn compiler_settings<V: Settings>(
    config: &V,
    name: &str,
    published: bool,
) -> Checked<V, (V, bool)> {
    let (mut settings, custom) = project_settings(config, name)?;
    if published {
        if let Some(version) = config.entry("version") {
            settings.put("version", version.copy());
        }
    }
    Ok((settings, custom))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 34f5ab27c9b8a294a3ae93960bb3a34ceaab993edfa4aaeb95731db0d1d0cf16 Forward the cached workspace format with the original JSON inputs to the verified settings projection.
pub(crate) fn project_for(config: &Value, name: &str, published: bool) -> Result<(Value, bool)> {
    compiler_settings(config, name, published)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 87dcb142a1b56aae3f779a8ebd50150c55e7de5e46eb5ca34fa1ca0b77399243 Bind the original JSON interface to the verified shared projection.
pub(crate) fn project(config: &Value, name: &str) -> Result<(Value, bool)> {
    project_settings(config, name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn rows_preserve_absence_and_array_order() {
        let v = json!({"require":[2,null,1,2],"globs":[]});
        assert_eq!(
            rows(&v, "require").unwrap(),
            &[json!(2), Value::Null, json!(1), json!(2)]
        );
        assert!(rows(&v, "globs").unwrap().is_empty());
        assert!(rows(&v, "roots").unwrap().is_empty());
        assert!(rows(&Value::Null, "require").unwrap().is_empty());
    }
    #[test]
    fn rows_reject_present_non_arrays_including_null() {
        for x in [
            Value::Null,
            json!(1),
            json!(true),
            json!({}),
            json!("value"),
        ] {
            let v = json!({"require":x});
            assert_eq!(
                rows(&v, "require").unwrap_err().to_string(),
                "expected Lake configuration array"
            );
        }
    }
    #[test]
    fn library_roots_override_fallback_and_stop_at_first_match() {
        let lib = json!({"name":"O","roots":["A",false],"globs":1});
        assert!(library_owns(&lib, "A").unwrap());
        assert!(library_owns(&lib, "A.B").unwrap());
        assert_eq!(
            library_owns(&lib, "O").unwrap_err().to_string(),
            "invalid Lake library root"
        );
        assert!(!library_owns(&json!({"name":"O","roots":[]}), "O").unwrap());
        let fallback = json!({"name":"O"});
        assert!(library_owns(&fallback, "O.N").unwrap());
        assert!(!library_owns(&fallback, "Other").unwrap());
    }
    #[test]
    fn globs_distinguish_star_plus_literal_and_component_boundaries() {
        for (pattern, root, child) in [
            ("α.*", true, true),
            ("α.+", false, true),
            ("α", true, false),
        ] {
            let lib = json!({"roots":[],"globs":[pattern]});
            assert_eq!(library_owns(&lib, "α").unwrap(), root);
            assert_eq!(library_owns(&lib, "α.X").unwrap(), child);
            assert!(!library_owns(&lib, "αβ.X").unwrap());
        }
        let lib = json!({"roots":[],"globs":[".*"]});
        assert!(library_owns(&lib, "").unwrap());
        assert!(library_owns(&lib, ".X").unwrap());
        assert!(!library_owns(&lib, "X").unwrap());
    }
    #[test]
    fn library_reports_the_first_invalid_root_or_glob() {
        for (lib, error) in [
            (json!({"roots":null,"globs":null}), "invalid Lake roots"),
            (json!({"globs":["A"]}), "invalid Lake library root"),
            (
                json!({"roots":[],"globs":42}),
                "expected Lake configuration array",
            ),
            (
                json!({"roots":[],"globs":[null,"A"]}),
                "invalid Lake library selector",
            ),
        ] {
            assert_eq!(library_owns(&lib, "A").unwrap_err().to_string(), error);
        }
        assert!(library_owns(&json!({"roots":[],"globs":["A",null]}), "A").unwrap());
    }
    #[test]
    fn projection_respects_explicit_executable_roots_and_order() {
        let a = json!({"name":"A","version":"1"});
        let b = json!({"name":"B","root":"A"});
        let cfg =
            json!({"lean_exe":[a,{"name":"A","root":"B"},b,{"name":"A","root":null},false,a]});
        let (libs, exes) = targets(&cfg, "A").unwrap();
        assert!(libs.is_empty());
        assert_eq!(exes, vec![a.clone(), b, a]);
    }
    #[test]
    fn projection_removes_only_library_selectors_and_reports_library_errors_first() {
        let cfg = json!({"lean_lib":[{"name":"B","globs":["A.*"],"roots":[],"version":"x"},{"name":"skip"},{"roots":["A"],"name":"C","other":8}]});
        let (libs, exes) = targets(&cfg, "A").unwrap();
        assert_eq!(
            libs,
            vec![
                json!({"name":"B","version":"x"}),
                json!({"name":"C","other":8})
            ]
        );
        assert!(exes.is_empty());
        let broken = json!({"lean_lib":[{"name":"A"},{"roots":null}],"lean_exe":42});
        assert_eq!(
            targets(&broken, "A").unwrap_err().to_string(),
            "invalid Lake roots"
        );
        assert_eq!(
            targets(&json!({"lean_exe":{}}), "A")
                .unwrap_err()
                .to_string(),
            "expected Lake configuration array"
        );
    }
    #[test]
    fn custom_checks_each_ordinary_field_and_only_allows_empty_or_single_j1() {
        let base = json!({"name":"a","version":"v","srcDir":"s","buildDir":"b","packagesDir":"p","leanOptions":{},"lean_lib":[],"lean_exe":[],"root":"r"});
        assert!(!custom(&base).unwrap());
        for (args, expected) in [
            (json!([]), false),
            (json!(["-j1"]), false),
            (json!(["-j1", "-j1"]), true),
            (json!(["-j4"]), true),
            (json!([1]), true),
            (json!([null]), true),
        ] {
            assert_eq!(custom(&json!({"weakLeanArgs":args})).unwrap(), expected)
        }
        assert!(custom(&json!({"other":false})).unwrap());
        assert_eq!(
            custom(&json!({"other":false,"weakLeanArgs":null}))
                .unwrap_err()
                .to_string(),
            "expected Lake configuration array"
        );
    }
    #[test]
    fn custom_scopes_still_validate_all_later_argument_lists() {
        let base = json!({"custom":1});
        let invalid = json!({"weakLeanArgs":true});
        let plain = json!({"weakLeanArgs":["-j1"]});
        for (lib, exe) in [(invalid.clone(), Value::Null), (plain.clone(), invalid)] {
            assert_eq!(
                classify(&base, &[lib], &[exe]).unwrap_err().to_string(),
                "expected Lake configuration array"
            );
        }
        assert_eq!(
            classify(&base, &[Value::Null], &[])
                .unwrap_err()
                .to_string(),
            "invalid Lake scope"
        );
        assert!(classify(&plain, &[base], &[plain.clone()]).unwrap());
        assert!(classify(&plain, &[], &[json!({"weakLeanArgs":["-j2"]})]).unwrap());
    }
    #[test]
    fn project_combines_scopes_without_build_only_fields() {
        let original = json!({
            "name":"proj","version":"v","require":[{"name":"dependency"}],"defaultTargets":["A"],
            "keywords":["one"],"testDriver":"tests","lintDriver":"lint","weakLeanArgs":["-j1"],
            "lean_lib":[{"name":"X","roots":["A"],"globs":[]},{"name":"ignored","weakLeanArgs":null}],
            "lean_exe":[{"name":"exe","root":"A"},{"name":"ignored","weakLeanArgs":null}]
        });
        let before = original.clone();
        let expected = json!({"name":"proj","weakLeanArgs":["-j1"],
        "lean_lib":[{"name":"X"}],"lean_exe":[{"name":"exe","root":"A"}]});
        assert_eq!(project(&original, "A").unwrap(), (expected, false));
        assert_eq!(original, before);
        assert_eq!(
            project(&json!({"extra":true}), "A").unwrap(),
            (json!({"extra":true,"lean_lib":[],"lean_exe":[]}), true)
        );
        let custom = json!({"lean_exe":[{"name":"A","weakLeanArgs":["-j2"]}]});
        assert!(project(&custom, "A").unwrap().1);
        assert!(!project(&custom, "B").unwrap().1);
    }
    #[test]
    fn package_version_does_not_change_module_settings() {
        let original = json!({
            "name":"proj","version":"0.7.0","leanOptions":{"maxRecDepth":512},
            "lean_lib":[{"name":"A","version":"nested"}]
        });
        let baseline = project(&original, "A").unwrap();
        let mut changed = original.clone();
        changed["version"] = json!("0.7.1");
        assert_eq!(project(&changed, "A").unwrap(), baseline);
        changed.as_object_mut().unwrap().remove("version");
        assert_eq!(project(&changed, "A").unwrap(), baseline);
        changed["leanOptions"]["maxRecDepth"] = json!(1024);
        assert_ne!(project(&changed, "A").unwrap(), baseline);
        let mut changed = original.clone();
        changed["lean_lib"][0]["version"] = json!("different");
        assert_ne!(project(&changed, "A").unwrap(), baseline);

        let old = Some("the-omega-institute/trureturing");
        for repo in [None, old] {
            assert_eq!(published_format::<()>(repo, Ok(true)), Ok(true));
            assert_eq!(published_format::<()>(repo, Ok(false)), Ok(false));
            assert_eq!(published_format(repo, Err("bad pin")), Err("bad pin"));
        }
        assert_eq!(
            published_format::<()>(Some("example/other"), Ok(true)),
            Ok(false)
        );

        // Names alone never select the format, including in an unbound build.
        for package in ["trureturing", "reg", "standalone"] {
            let mut config = original.clone();
            config["name"] = json!(package);
            let standalone = project(&config, "A").unwrap();
            assert!(standalone.0.get("version").is_none());
            assert_eq!(project_for(&config, "A", false).unwrap(), standalone);
            let prior = project_for(&config, "A", true).unwrap();
            assert!(!prior.1);
            assert_eq!(prior.0["lean_lib"][0]["version"], "nested");
            assert_eq!(prior.0["version"], "0.7.0");
            config["version"] = json!("0.7.1");
            assert_ne!(project_for(&config, "A", true).unwrap(), prior);
            assert_eq!(project_for(&config, "A", false).unwrap(), standalone);
            config["version"] = Value::Null;
            let explicit = project_for(&config, "A", true).unwrap();
            assert_eq!(explicit.0.get("version"), Some(&Value::Null));
            config.as_object_mut().unwrap().remove("version");
            assert_eq!(project_for(&config, "A", true).unwrap(), standalone);
        }
    }
    #[test]
    fn project_preserves_selection_before_scope_validation_and_first_error() {
        for (config, error) in [
            (Value::Null, "invalid Lake project configuration"),
            (
                json!({"weakLeanArgs":null,"lean_lib":[{"roots":42}],"lean_exe":42}),
                "invalid Lake roots",
            ),
            (
                json!({"custom":true,"lean_lib":[{"name":"A","weakLeanArgs":42}]}),
                "expected Lake configuration array",
            ),
            (
                json!({"name":"A","weakLeanArgs":false,"lean_lib":[{"name":"A","globs":42}]}),
                "expected Lake configuration array",
            ),
        ] {
            assert_eq!(project(&config, "A").unwrap_err().to_string(), error);
        }
    }
}
