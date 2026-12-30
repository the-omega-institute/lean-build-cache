//! Read-only legacy generation checkpoint discovery for the compiler planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(next => ensures
    next == (reserved || (!found && count >= 980))
))]
fn descend(reserved: bool, found: bool, count: usize) -> bool {
    reserved || (!found && count >= 980)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size<=134217728)
))]
fn index_length(size: u64) -> bool {
    size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (uploaded && digest && id>0 && size==expected)
))]
fn immutable(uploaded: bool, digest: bool, id: u64, size: u64, expected: u64) -> bool {
    uploaded && digest && id > 0 && size == expected
}

use crate::publication_policy::lowercase_hex;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
type Bucket<V> = BTreeMap<String, V>;
const INVALID_BUCKET: &str = "invalid immutable object bucket";
const NO_ASSETS: &str = "missing bucket assets";
const BAD_NAME: &str = "invalid bucket asset name";
const DUPLICATE: &str = "duplicate bucket asset";

#[cfg(verus_keep_ghost)]
verus! {
type Name=Seq<char>;
trait Metadata:Sized{
    type Error;
    spec fn field(&self,k:Name)->Self;
    spec fn string(&self)->Option<&str>;
    spec fn number(&self)->Option<u64>;
    spec fn boolean(&self)->Option<bool>;
    spec fn array(&self)->Option<Seq<Self>>;
    spec fn reason(s:Name)->Self::Error;
    spec fn digest_label(s:Name)->Name;
    spec fn objects(bucket:&Bucket<Self>)->Map<Name,Self>;
    fn at(&self,key:&str)->(r:&Self) ensures *r==self.field(key@);
    fn text(&self)->(r:Option<&str>) ensures r==self.string();
    fn unsigned(&self)->(r:Option<u64>) ensures r==self.number();
    fn flag(&self)->(r:Option<bool>) ensures r==self.boolean();
    fn assets(self)->(r:Option<Vec<Self>>) ensures match r{
        None=>self.field("assets"@).array()==None,
        Some(v)=>self.field("assets"@).array()==Some(v@),
    };
    fn error(msg:&'static str)->(e:Self::Error) ensures e==Self::reason(msg@);
    fn label(s:&str)->(r:String) ensures r@==Self::digest_label(s@);
    fn empty()->(b:Bucket<Self>) ensures Self::objects(&b)==Map::empty();
    fn put(bucket:&mut Bucket<Self>,name:String,item:Self)->(dup:bool)
        ensures dup==Self::objects(old(bucket)).contains_key(name@),
                Self::objects(final(bucket))==Self::objects(old(bucket)).insert(name@,item);
    fn take(entry:&mut Self)->(r:Self) ensures r==*old(entry);
    fn owned(s:&str)->(r:String) ensures r@==s@;
}
spec fn is_text<V:Metadata>(v:V,s:Name)->bool{
    match v.string(){Some(x)=>x@==s,None=>false}
}
spec fn listed<V:Metadata>(xs:Seq<V>,seen:Map<Name,V>)->Result<Map<Name,V>,V::Error>
    decreases xs.len()
{
    if xs.len()==0{Ok(seen)}else{
        match xs[0].field("name"@).string(){
            None=>Err(V::reason(BAD_NAME@)),
            Some(s)=>if seen.contains_key(s@){Err(V::reason(DUPLICATE@))}
                else{listed(xs.drop_first(),seen.insert(s@,xs[0]))},
        }
    }
}
spec fn bucket_result<V:Metadata>(tag:Name,release:Option<V>)->Result<Option<Map<Name,V>>,V::Error>{
    match release{
        None=>Ok(None),
        Some(row)=>if !is_text(row.field("tag_name"@),tag) || row.field("draft"@).boolean()!=Some(false)
            || !(row.field("id"@).number() matches Some(id) && id>0){Err(V::reason(INVALID_BUCKET@))}
            else{match row.field("assets"@).array(){
                None=>Err(V::reason(NO_ASSETS@)),
                Some(xs)=>match listed(xs,Map::empty()){
                    Err(e)=>Err(e),Ok(table)=>Ok(Some(table))
                }
            }}
    }
}
spec fn checked_id<V:Metadata>(v:V,digest:Name,expected:u64)->Option<u64>{
    match v.field("id"@).number(){
        Some(id) if id>0 && v.field("size"@).number()==Some(expected)
            && is_text(v.field("state"@),"uploaded"@)
            && is_text(v.field("digest"@),V::digest_label(digest))=>Some(id),
        _=>None,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Metadata: Sized {
    type Error;
    fn at(&self, key: &str) -> &Self;
    fn text(&self) -> Option<&str>;
    fn unsigned(&self) -> Option<u64>;
    fn flag(&self) -> Option<bool>;
    fn assets(self) -> Option<Vec<Self>>;
    fn error(msg: &'static str) -> Self::Error;
    fn label(s: &str) -> String;
    fn empty() -> Bucket<Self>;
    fn put(bucket: &mut Bucket<Self>, name: String, item: Self) -> bool;
    fn take(entry: &mut Self) -> Self;
    fn owned(s: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==is_text(*v,s@),))]
fn text_is<V: Metadata>(v: &V, s: &str) -> bool {
    match v.text() {
        Some(a) => a == s,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    listed(assets@,Map::empty())==match out{Ok(table)=>Ok(V::objects(&table)),Err(e)=>Err(e)},
))]
fn index_assets<V: Metadata>(assets: Vec<V>) -> Result<Bucket<V>, V::Error> {
    #[cfg(verus_keep_ghost)]
    proof! {assert(assets@.skip(0)==assets@);}
    let mut items = assets;
    let mut out = V::empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(), listed(items@.skip(i as int),V::objects(&out))==listed(assets@,Map::empty()),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        let Some(name) = items[i].at("name").text() else {
            return Err(V::error(BAD_NAME));
        };
        let key = V::owned(name);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<V>> = verus_exec_expr!(Ghost(items@.skip(i as int)));
        let item = V::take(&mut items[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(prior@.drop_first()==items@.skip(i+1));}
        if V::put(&mut out, key, item) {
            return Err(V::error(DUPLICATE));
        }
        i += 1;
    }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    bucket_result(tag@,release)==match out{
        Ok(Some(table))=>Ok(Some(V::objects(&table))),Ok(None)=>Ok(None),Err(e)=>Err(e)
    },
))]
fn fetch_bucket<V: Metadata>(tag: &str, release: Option<V>) -> Result<Option<Bucket<V>>, V::Error> {
    let Some(row) = release else { return Ok(None) };
    if !text_is(row.at("tag_name"), tag)
        || row.at("draft").flag() != Some(false)
        || match row.at("id").unsigned() {
            None => true,
            Some(id) => id == 0,
        }
    {
        return Err(V::error(INVALID_BUCKET));
    }
    let Some(items) = row.assets() else {
        return Err(V::error(NO_ASSETS));
    };
    Ok(Some(index_assets(items)?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==checked_id(*asset,digest@,expected),))]
fn checked<V: Metadata>(asset: &V, digest: &str, expected: u64) -> Option<u64> {
    let id = asset.at("id").unsigned()?;
    if immutable(
        text_is(asset.at("state"), "uploaded"),
        text_is(asset.at("digest"), V::label(digest).as_str()),
        id,
        asset.at("size").unsigned()?,
        expected,
    ) {
        Some(id)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{api, gh, optional};

    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    impl Metadata for Value {
        type Error = Box<dyn Error>;
        // verus-boundary 52b2cbfb2dbcd6ff7ba61860c82828d23b771e5fd6f26ddc2253082471a34f4f Borrow the original JSON field using the serde_json indexing convention.
        fn at(&self, key: &str) -> &Self {
            &self[key]
        }
        // verus-boundary 1f5b57213b2f67e600a05d87a866be48001338d1fa65887283ab8ac22de3f865 Observe the JSON string representation.
        fn text(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 52a254a041c2c451132eded99c41ad347076c87b4d180f69906c398e32bd5afd Observe serde_json Value::as_u64.
        fn unsigned(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary 74d2aedb16e63d9d4e8d43ada2b0735508dc335e3f90f3259299258864bbfe25 Observe serde_json Value::as_bool.
        fn flag(&self) -> Option<bool> {
            self.as_bool()
        }
        // verus-boundary daabf9cafe3e0cc180c9886a6ca8d87d21ef78d8f7a1720241f05dd7a2d07dc7 Take the original JSON array storage without copying its contents.
        fn assets(mut self) -> Option<Vec<Self>> {
            self["assets"].as_array_mut().map(std::mem::take)
        }
        // verus-boundary 9bda894caad0949409d67ff16ddfe2f3692bca032e31145b9290d2f5b1b9abbf Convert a static diagnostic to the boxed error type.
        fn error(msg: &'static str) -> Self::Error {
            msg.into()
        }
        // verus-boundary 29de542928f4ce5e5110d46cdbf47555cafd387da90e1e51f050b0feece996d7 Format the original GitHub SHA-256 digest label.
        fn label(s: &str) -> String {
            format!("sha256:{s}")
        }
        // verus-boundary 6ff502ed461d75c87e0f8092c52fa5458af6b036d79d35eeb8552bdf9b373910 Create the native empty BTreeMap.
        fn empty() -> Bucket<Self> {
            BTreeMap::new()
        }
        // verus-boundary 650aff3e85d07d984278f57387d70b065f4df0a2a87285e585ba9015c68f4725 Observe the previous value returned by native BTreeMap insertion.
        fn put(bucket: &mut Bucket<Self>, name: String, item: Self) -> bool {
            bucket.insert(name, item).is_some()
        }
        // verus-boundary bee6f1831bd4b8ddf26fb1551840b74c8ad148ac7eb5698f01adfcd4f8747323 Move the original indexed JSON entry out of the array.
        fn take(entry: &mut Self) -> Self {
            entry.take()
        }
        // verus-boundary 30ec288ff65f8aef885b73aaed15aaeb073f71a52ecaa87291770c06afbf833e Copy a borrowed key into its native String.
        fn owned(s: &str) -> String {
            s.to_owned()
        }
    }

    type Volumes = BTreeMap<String, u64>;
    #[derive(Default)]
    struct Remote {
        buckets: BTreeMap<String, Option<Bucket<Value>>>,
        runs: BTreeMap<String, Value>,
    }
    impl Remote {
        fn locate(&mut self, digest: &str, index: bool) -> Result<Option<&Value>> {
            if !lowercase_hex(digest.as_bytes(), 64) {
                return Err("invalid generation address".into());
            }
            let name = if index {
                format!("checkpoint-{digest}")
            } else {
                digest.to_owned()
            };
            let mut tag = "lean-cache-objects-v1".to_owned();
            for depth in 0..=64 {
                if depth > 0 {
                    tag = format!("lean-cache-objects-v1-{}", &digest[..depth])
                }
                if !self.buckets.contains_key(&tag) {
                    self.buckets.insert(
                        tag.clone(),
                        fetch_bucket(&tag, optional(&format!("releases/tags/{tag}"))?)?,
                    );
                }
                let Some(assets) = &self.buckets[&tag] else {
                    return Ok(None);
                };
                let asset = assets.get(&name);
                let reserved = asset.is_some_and(|v| v["state"] == "starter" && v["size"] == 0);
                if !descend(reserved, asset.is_some(), assets.len()) {
                    return Ok(self.buckets[&tag].as_ref().and_then(|b| b.get(&name)));
                }
            }
            Err("generation bucket address exhausted".into())
        }
        fn confirm(&mut self, sizes: &Volumes) -> Result<Volumes> {
            let mut confirmed = Volumes::new();
            for (digest, &size) in sizes {
                let Some(asset) = self.locate(digest, false)? else {
                    continue;
                };
                checked(asset, digest, size).ok_or("changed generation volume")?;
                confirmed.insert(digest.clone(), size);
            }
            Ok(confirmed)
        }
        fn publisher(&mut self, run: &str, attempt: &str) -> Result<Value> {
            let path = format!("actions/runs/{run}/attempts/{attempt}");
            if let Some(record) = self.runs.get(&path) {
                return Ok(record.clone());
            }
            let record = optional(&path)?.ok_or("missing checkpoint publisher")?;
            self.runs.insert(path, record.clone());
            Ok(record)
        }
        fn receipt(&mut self, metadata: &Value) -> Result<Option<Value>> {
            let digest = metadata["digest"]
                .as_str()
                .ok_or("missing receipt address")?;
            let Some(asset) = self.locate(digest, true)? else {
                return Ok(None);
            };
            let Some(size) = asset["size"].as_u64().filter(|s| index_length(*s)) else {
                return Ok(None);
            };
            let Some(id) = checked(asset, digest, size) else {
                return Ok(None);
            };
            let out = api(&format!("releases/assets/{id}"))
                .args(["-H", "Accept: application/octet-stream"])
                .output()?;
            if !out.status.success() {
                if String::from_utf8_lossy(&out.stderr).contains("(HTTP 404)") {
                    return Ok(None);
                }
                return Err("generation index download failed".into());
            }
            if out.stdout.len() as u64 != size {
                return Ok(None);
            }
            crate::legacy_receipt::runtime::read_index(metadata, &out.stdout, |r, a| {
                self.publisher(r, a)
            })
        }
    }
    fn descriptor(row: &Value, prefix: &str, wanted: &BTreeSet<&str>) -> Option<Value> {
        let digest = row["name"].as_str()?.strip_prefix(prefix)?;
        let source = row["target"]["target"]["oid"].as_str()?;
        if !lowercase_hex(digest.as_bytes(), 64) || !lowercase_hex(source.as_bytes(), 40) {
            return None;
        }
        let keys: Vec<String> = serde_json::from_str(row["target"]["message"].as_str()?).ok()?;
        if keys.iter().any(|k| !lowercase_hex(k.as_bytes(), 64))
            || !keys.iter().any(|k| wanted.contains(k.as_str()))
        {
            return None;
        }
        Some(json!({"digest":digest,"source":source,"advertised":keys}))
    }
    fn page(prefix: &str, cursor: Option<&str>) -> Result<Value> {
        const QUERY: &str = r#"query($owner:String!, $name:String!, $prefix:String!, $cursor:String){repository(owner:$owner, name:$name){refs(refPrefix:"refs/tags/",query:$prefix,first:100,after:$cursor){nodes{name target{... on Tag{message target{oid}}}} pageInfo{endCursor hasNextPage}}}}"#;
        let (owner, name) = crate::publication_policy::REPO
            .split_once('/')
            .ok_or("invalid publisher repository")?;
        let mut cmd = gh();
        cmd.args([
            "api",
            "graphql",
            "-f",
            &format!("query={QUERY}"),
            "-f",
            &format!("owner={owner}"),
            "-f",
            &format!("name={name}"),
            "-f",
            &format!("prefix={prefix}"),
        ]);
        if let Some(c) = cursor {
            cmd.args(["-f", &format!("cursor={c}")]);
        }
        let out = cmd.output()?;
        if !out.status.success() {
            return Err("failed to list generation checkpoint tags".into());
        }
        let mut body: Value = serde_json::from_slice(&out.stdout)?;
        if body
            .get("errors")
            .is_some_and(|e| !e.is_null() && e.as_array().is_none_or(|a| !a.is_empty()))
        {
            return Err("generation checkpoint query failed".into());
        }
        Ok(body["data"]["repository"]["refs"].take())
    }
    pub(crate) fn discover(mut req: Value) -> Result<Value> {
        let domain = req["domain"]
            .as_str()
            .filter(|s| lowercase_hex(s.as_bytes(), 64))
            .ok_or("invalid checkpoint domain")?;
        let prefix = format!("lean-checkpoint-v1-{domain}-");
        let mut remote = Remote::default();
        let mut snapshots = Vec::new();
        let wanted = req["targets"]
            .as_object()
            .ok_or("missing compiler targets")?
            .values()
            .map(|row| {
                row["key"]
                    .as_str()
                    .filter(|k| lowercase_hex(k.as_bytes(), 64))
                    .ok_or("invalid target key")
            })
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        if !wanted.is_empty() {
            let mut cursor = None::<String>;
            let mut seen = BTreeSet::new();
            loop {
                let refs = page(&prefix, cursor.as_deref())?;
                for row in refs["nodes"].as_array().ok_or("missing ref list")? {
                    if let Some(meta) = descriptor(row, &prefix, &wanted) {
                        if let Some(index) = remote.receipt(&meta)? {
                            snapshots.push(index)
                        }
                    }
                }
                let info = &refs["pageInfo"];
                if !info["hasNextPage"].as_bool().ok_or("missing pagination")? {
                    break;
                }
                let after = info["endCursor"]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .ok_or("missing cursor")?;
                if !seen.insert(after.to_owned()) {
                    return Err("repeated checkpoint cursor".into());
                }
                cursor = Some(after.to_owned());
            }
        }
        req["snapshots"] = Value::Array(snapshots);
        req["confirmed"] = json!({});
        crate::compiler_legacy::runtime::select(serde_json::from_value(req)?, |sizes| {
            remote.confirm(sizes)
        })
    }
    pub fn run(path: &OsStr) -> ExitCode {
        let exec = || -> Result<Value> { discover(serde_json::from_slice(&fs::read(path)?)?) };
        match exec() {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("discover historical checkpoints: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn bucket_preserves_release_and_asset_first_errors() {
            let release =
                |assets: Value| json!({"tag_name":"t","id":1,"draft":false,"assets":assets});
            assert!(fetch_bucket::<Value>("t", None).unwrap().is_none());
            for (row, reason) in [
                (json!({"draft":true}), "invalid immutable object bucket"),
                (
                    json!({"tag_name":"t","id":0,"draft":false}),
                    "invalid immutable object bucket",
                ),
                (
                    json!({"tag_name":"t","id":1,"draft":0}),
                    "invalid immutable object bucket",
                ),
                (release(Value::Null), "missing bucket assets"),
                (
                    release(json!([null,{"name":"x"},{"name":"x"}])),
                    "invalid bucket asset name",
                ),
                (
                    release(json!([{"name":"x"},{"name":"x"},null])),
                    "duplicate bucket asset",
                ),
            ] {
                assert_eq!(
                    fetch_bucket("t", Some(row)).unwrap_err().to_string(),
                    reason
                );
            }
            let rows = json!([{"name":"","id":1},{"name":"b","other":[false]}]);
            let table = fetch_bucket("t", Some(release(rows.clone())))
                .unwrap()
                .unwrap();
            assert_eq!(table[""], rows[0]);
            assert_eq!(table["b"], rows[1]);
        }
        #[test]
        fn checkpoint_asset_requires_positive_id_uploaded_digest_and_exact_size() {
            let digest = "e".repeat(64);
            let good =
                json!({"id":42,"state":"uploaded","digest":format!("sha256:{digest}"),"size":8});
            assert_eq!(checked(&good, &digest, 8), Some(42));
            for (key, value) in [
                ("id", json!(0)),
                ("id", json!("42")),
                ("digest", json!(digest)),
                ("state", json!("starter")),
                ("size", json!(8.0)),
                ("size", json!(7)),
                ("size", Value::Null),
            ] {
                let mut row = good.clone();
                row[key] = value;
                assert_eq!(checked(&row, &digest, 8), None);
            }
            assert!(!index_length(0));
            assert!(index_length(134_217_728));
            assert!(!index_length(134_217_729));
        }
    }
}
