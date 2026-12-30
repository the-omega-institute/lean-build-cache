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
#[cfg(not(verus_keep_ghost))]
fn library_owns(lib: &Value, name: &str) -> Result<bool> {
    let fallback = [lib["name"].clone()];
    let roots = lib
        .get("roots")
        .map(|r| r.as_array().ok_or("invalid Lake roots"))
        .transpose()?
        .map_or(fallback.as_slice(), |v| v.as_slice());
    for root in roots {
        let prefix = root.as_str().ok_or("invalid Lake library root")?;
        if name == prefix || name.starts_with(&format!("{prefix}.")) {
            return Ok(true);
        }
    }
    for entry in rows(lib, "globs")? {
        let glob = entry.as_str().ok_or("invalid Lake library selector")?;
        let (prefix, select_root) = if let Some(p) = glob.strip_suffix(".*") {
            (p, true)
        } else if let Some(p) = glob.strip_suffix(".+") {
            (p, false)
        } else {
            if glob == name {
                return Ok(true);
            }
            continue;
        };
        if (select_root && name == prefix) || name.starts_with(&format!("{prefix}.")) {
            return Ok(true);
        }
    }
    Ok(false)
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
}
