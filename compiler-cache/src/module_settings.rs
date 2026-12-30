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

#[cfg(not(verus_keep_ghost))]
pub(crate) fn project(config: &Value, name: &str) -> Result<(Value, bool)> {
    let config = config
        .as_object()
        .ok_or("invalid Lake project configuration")?;
    let fields = [
        "require",
        "lean_lib",
        "lean_exe",
        "defaultTargets",
        "testDriver",
        "lintDriver",
        "keywords",
    ];
    let mut settings: Map<_, _> = config
        .iter()
        .filter(|(k, _)| !fields.contains(&k.as_str()))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut libraries = Vec::new();
    let project = Value::Object(config.clone());
    for library in rows(&project, "lean_lib")? {
        if library_owns(library, name)? {
            let mut projected = library.as_object().ok_or("invalid lean_lib")?.clone();
            projected.remove("roots");
            projected.remove("globs");
            libraries.push(Value::Object(projected));
        }
    }
    let executables: Vec<_> = rows(&project, "lean_exe")?
        .iter()
        .filter(|e| e.get("root").unwrap_or(&e["name"]).as_str() == Some(name))
        .cloned()
        .collect();
    let ordinary = [
        "name",
        "version",
        "srcDir",
        "buildDir",
        "packagesDir",
        "leanOptions",
        "weakLeanArgs",
        "lean_lib",
        "lean_exe",
        "root",
    ];
    let mut custom = false;
    let base = Value::Object(settings.clone());
    for scope in std::iter::once(&base).chain(&libraries).chain(&executables) {
        let fields = scope.as_object().ok_or("invalid Lake scope")?;
        let args = rows(scope, "weakLeanArgs")?;
        if fields.keys().any(|k| !ordinary.contains(&k.as_str()))
            || !(args.is_empty() || (args.len() == 1 && args[0] == "-j1"))
        {
            custom = true;
        }
    }
    settings.insert("lean_lib".into(), Value::Array(libraries));
    settings.insert("lean_exe".into(), Value::Array(executables));
    Ok((Value::Object(settings), custom))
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
}
