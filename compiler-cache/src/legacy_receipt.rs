//! Generation checkpoint receipts may cover only part of the requested graph.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(end => ensures
    end.is_some() == (size > 0 && 0 < length && start + length <= size && size <= 1610612736),
    end.is_some() ==> end.unwrap() == start + length
))]
fn extent(start: u64, length: u64, size: u64) -> Option<u64> {
    if size > 1610612736 || start >= size || length == 0 || length > size - start {
        None
    } else {
        Some(start + length)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (prior <= start)
))]
fn disjoint(prior: u64, start: u64) -> bool {
    prior <= start
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (repository && dev && publisher && (manual || scheduled) && source@==advertised@)
))]
fn trusted(
    repository: bool,
    dev: bool,
    publisher: bool,
    manual: bool,
    scheduled: bool,
    source: &[u8],
    advertised: &[u8],
) -> bool {
    repository && dev && publisher && (manual || scheduled) && equal_bytes(source, advertised)
}

use crate::publication_policy::lowercase_hex;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
const BAD_PRODUCER: &str = "invalid checkpoint producer";
#[cfg(verus_keep_ghost)]
verus! {
trait Field:Sized{
    type Error;
    spec fn text(&self)->Option<&str>;
    spec fn array(&self)->Option<&[Self]>;
    spec fn reason(s:Seq<char>)->Self::Error;
    fn string(&self)->(r:Option<&str>) ensures r==self.text();
    fn elements(&self)->(r:Option<&[Self]>) ensures r==self.array();
    fn error(s:&'static str)->(e:Self::Error) ensures e==Self::reason(s@);
}
spec fn hexadecimal(s:&str,n:int)->bool{
    s.spec_bytes().len()==n && forall |i:int|0<=i<n==>
        (48<=#[trigger] s.spec_bytes()[i]<=57 || 97<=s.spec_bytes()[i]<=102)
}
spec fn address<V:Field>(v:&V)->Option<&str>{
    match v.text(){Some(s) if hexadecimal(s,64)=>Some(s),_=>None}
}
spec fn producer(s:&str)->bool{
    s.spec_bytes().len()>0 && s.spec_bytes()[0]!=48 &&
        forall |i:int|0<=i<s.spec_bytes().len()==>48<=#[trigger] s.spec_bytes()[i]<=57
}
spec fn identifier<V:Field>(v:&V)->Result<&str,V::Error>{
    match v.text(){Some(s) if producer(s)=>Ok(s),_=>Err(V::reason(BAD_PRODUCER@))}
}
spec fn string_values<V:Field>(rows:&[V])->Option<Seq<&str>>{
    if forall|i:int|0<=i<rows.len()==>(#[trigger] rows@[i].text()).is_some(){
        Some(rows@.map(|i:int,v:V|rows@[i].text().unwrap()))
    }else{None}
}
spec fn list<V:Field>(v:&V)->Option<Seq<&str>>{
    match v.array(){None=>None,Some(rows)=>string_values(rows)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Field: Sized {
    type Error;
    fn string(&self) -> Option<&str>;
    fn elements(&self) -> Option<&[Self]>;
    fn error(s: &'static str) -> Self::Error;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==address(v)))]
fn digest<V: Field>(v: &V) -> Option<&str> {
    let s = v.string()?;
    if lowercase_hex(s.as_bytes(), 64) {
        Some(s)
    } else {
        None
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==identifier(v)))]
fn valid_id<V: Field>(v: &V) -> Result<&str, V::Error> {
    if let Some(s) = v.string() {
        let bytes = s.as_bytes();
        if !bytes.is_empty() && bytes[0] != b'0' && crate::utility_inputs::digits_only(bytes) {
            return Ok(s);
        }
    }
    Err(V::error(BAD_PRODUCER))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{None=>None,Some(xs)=>Some(xs@)})==list(v),
))]
fn strings<V: Field>(v: &V) -> Option<Vec<&str>> {
    let rows = v.elements()?;
    let mut values = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),values.len()==i,v.array()==Some(rows),
            forall |j:int|0<=j<i==>rows@[j].text()==Some(#[trigger] values@[j]),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        values.push(rows[i].string()?);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int|0<=j<rows.len() implies (#[trigger] rows@[j].text()).is_some() by {assert(rows@[j].text()==Some(values@[j]));}
        vstd::assert_seqs_equal!(values@,rows@.map(|i:int,x:V|rows@[i].text().unwrap()));
    }
    Some(values)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::sparse_manifest::{ArrayReader, ObjectReader, unique_array, unique_object};
    use serde::{
        Deserialize, Deserializer,
        de::{self, MapAccess, SeqAccess, Visitor},
    };
    use serde_json::{Map, Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fmt, fs,
        io::Read,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const LIMIT: u64 = 128 * 1024 * 1024;

    // serde_json::Value alone keeps the last duplicate. Enforce uniqueness
    // even in extension objects that are not used by this reader.
    struct Unique(Value);
    impl<'de> Deserialize<'de> for Unique {
        // verus-boundary 101c998227a05048d9b8df634b7ec53d2ecda16bae924f79f1dfbce5f9132983 Direct serde tokens to the recursive index visitor and wrap the resulting JSON value.
        fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            d.deserialize_any(Reader).map(Self)
        }
    }
    // Keep recursive decoding and the index diagnostic specific to this
    // visitor. The manifest reader supplies the duplicate-before-value order.
    struct IndexAccess<A>(A);
    impl<'de, M: MapAccess<'de>> ObjectReader<'de, Value, M::Error> for IndexAccess<M> {
        type Object = Map<String, Value>;
        // verus-boundary e85e1bbbc934a9545297326003fb1b6bc8d60504f8944f7308ac62466828b8bb Create an empty native serde_json object.
        fn empty() -> Self::Object {
            Map::new()
        }
        // verus-boundary 981865465ce0266d1099bf549f5b6b0adfbd049cf347338e8d79051de33669a6 Request the next decoded string key from serde without consuming its value.
        fn key(&mut self) -> std::result::Result<Option<String>, M::Error> {
            self.0.next_key::<String>()
        }
        // verus-boundary 8260f949b6f03fbede49127fb3ffc4b6f4f4755a9da86fc3c0b5556f6e52cf2a Read the pending value with the same recursive Unique visitor.
        fn value(&mut self) -> std::result::Result<Value, M::Error> {
            self.0.next_value::<Unique>().map(|u| u.0)
        }
        // verus-boundary 31f2ceb4ff835c8216822832aafa26f503549d80d5dd7f9df58487ac79ebf0d8 Observe native JSON map membership of the supplied decoded name.
        fn contains(object: &Self::Object, key: &String) -> bool {
            object.contains_key(key)
        }
        // verus-boundary d737bc1835017a8f0f67966311a85af0dc30d2713e15af9d2af3405baca406d9 Insert the supplied name and value into the native JSON object.
        fn insert(object: &mut Self::Object, key: String, value: Value) {
            object.insert(key, value);
        }
        // verus-boundary 0963ac2b143e7562d433a4114d3ec9a7b6f0e0fe23b4ebfeabad562c229c6ee1 Construct the original serde diagnostic for a repeated index name.
        fn duplicate(_: &String) -> M::Error {
            de::Error::custom("duplicate index field")
        }
    }
    impl<'de, S: SeqAccess<'de>> ArrayReader<'de, Value, S::Error> for IndexAccess<S> {
        // verus-boundary 4f227b2a8835c1b6a36de63124ac3b13dff3397d56f7681f69e064d0dc8006a8 Read one recursively decoded element or the original array error from serde.
        fn element(&mut self) -> std::result::Result<Option<Value>, S::Error> {
            self.0.next_element::<Unique>().map(|v| v.map(|u| u.0))
        }
    }
    struct Reader;
    impl<'de> Visitor<'de> for Reader {
        type Value = Value;
        // verus-boundary 1a6bfa6340fd03735c5ba2218726bd2b853643a64ea54917a543ccf7bddf8ddd Write the original index value description to the native formatter.
        fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str("a unique-key JSON value")
        }
        // verus-boundary 66eed64409d3f4b2c81f670078a4cda1d21521032d444cadd2e785b080d1b956 Forward the index map adapter to the verified unique_object traversal and wrap its result.
        fn visit_map<M: MapAccess<'de>>(self, m: M) -> std::result::Result<Value, M::Error> {
            unique_object::<Value, M::Error, _>(&mut IndexAccess(m)).map(Value::Object)
        }
        // verus-boundary d62e28c473e4c10ac6a9bd49d2aef43a20fe66ede8bb6c6178a1c064eea47cae Forward the index array adapter to the verified unique_array traversal and wrap its result.
        fn visit_seq<S: SeqAccess<'de>>(self, s: S) -> std::result::Result<Value, S::Error> {
            unique_array::<Value, S::Error, _>(&mut IndexAccess(s)).map(Value::Array)
        }
        // verus-boundary e0e4f9a8b081ba2f160749ee382969af5d12fd56fdba8af6bea0a4348444fb08 Construct the native serde_json string.
        fn visit_str<E: de::Error>(self, s: &str) -> std::result::Result<Value, E> {
            Ok(json!(s))
        }
        // verus-boundary eee4ee0429aeb18b65f60f816f2eedaa55e8679f02083100fa57393be8e7a843 Use the native serde_json unsigned integer conversion.
        fn visit_u64<E: de::Error>(self, n: u64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        // verus-boundary 54479f2906df48fc59dc41334c2a0b2c79a404fd56af97b86c9658bd7dba57b5 Use the native serde_json signed integer conversion.
        fn visit_i64<E: de::Error>(self, n: i64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        // verus-boundary 7305716a5e89d325afd4165640d0adedae15c495f87ab9db85782bddc74ad380 Use the native serde_json floating point conversion.
        fn visit_f64<E: de::Error>(self, n: f64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        // verus-boundary 0821f79d9295a2a3ade603809db310b26910afa5a1288b0abf0048e7c515410a Use the native serde_json boolean conversion.
        fn visit_bool<E: de::Error>(self, b: bool) -> std::result::Result<Value, E> {
            Ok(json!(b))
        }
        // verus-boundary b36156a437a1f4144ac32750e839019e1ee7186b8838f083de6b59a2c69af1b5 Return the JSON null token for a unit value.
        fn visit_unit<E: de::Error>(self) -> std::result::Result<Value, E> {
            Ok(Value::Null)
        }
    }

    impl Field for Value {
        type Error = Box<dyn Error>;
        // verus-boundary 5dfbbfc86e57d1566e500706a70516686a9be8c8cc6391468554f8edfe251f7b Borrow a JSON string without converting other JSON types.
        fn string(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 5d5dc384f074c55cf1348c07e5b41cbc17939ec4112d5a129fabcefc5442bf36 Borrow the native JSON array as a slice.
        fn elements(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary e29680ffe243fa81e430662529b4f1603d751b024f2c6dda8d61fa8278b641b8 Convert the supplied static message to the original boxed error.
        fn error(s: &'static str) -> Self::Error {
            s.into()
        }
    }
    enum Inventory<'a> {
        Keys(Vec<&'a str>),
        Conflict,
    }
    fn inventory(index: &Value) -> Option<Inventory<'_>> {
        if !lowercase_hex(index["source"].as_str()?.as_bytes(), 40)
            || index
                .get("schema")
                .is_some_and(|s| s != "lean-cache-generation-v1")
        {
            return None;
        }
        let rows = index["targets"].as_object()?;
        let volumes = index["volumes"].as_object()?;
        let mut ranges = BTreeMap::<&str, Vec<(u64, u64)>>::new();
        let mut owners = BTreeSet::new();
        let mut contents = BTreeMap::new();
        let mut graph = BTreeMap::new();
        let mut keys = Vec::new();
        for (name, row) in rows {
            let key = digest(&row["key"])?;
            let volume = digest(&row["volume"])?;
            let sha = digest(&row["sha256"])?;
            let offset = row["offset"].as_u64()?;
            let length = row["bytes"].as_u64()?;
            let end = extent(offset, length, volumes.get(volume)?.as_u64()?)?;
            let deps = strings(&row["deps"])?;
            let mut paths = strings(&row["paths"])?;
            if name.is_empty()
                || paths.is_empty()
                || deps.iter().collect::<BTreeSet<_>>().len() != deps.len()
            {
                return None;
            }
            paths.sort_unstable();
            let content = (sha, length, paths.clone());
            if contents.get(key).is_some_and(|prior| prior != &content) {
                return Some(Inventory::Conflict);
            }
            contents.insert(key, content);
            for p in paths {
                if p.split('/').any(|part| matches!(part, "" | "." | "..")) || !owners.insert(p) {
                    return None;
                }
            }
            ranges.entry(volume).or_default().push((offset, end));
            keys.push(key);
            // External dependencies can be supplied by another receipt.
            graph.insert(
                name.clone(),
                deps.into_iter()
                    .filter(|d| rows.contains_key(*d))
                    .map(str::to_owned)
                    .collect(),
            );
        }
        for path in &owners {
            if path
                .match_indices('/')
                .any(|(i, _)| owners.contains(&path[..i]))
            {
                return None;
            }
        }
        if ranges.len() != volumes.len() {
            return None;
        }
        for frames in ranges.values_mut() {
            frames.sort_unstable();
            if frames.windows(2).any(|w| !disjoint(w[0].1, w[1].0)) {
                return None;
            }
        }
        crate::compiler_keys::runtime::dependency_order(&graph).ok()?;
        keys.sort_unstable();
        Some(Inventory::Keys(keys))
    }
    pub(crate) fn read_index(
        meta: &Value,
        bytes: &[u8],
        lookup: impl FnOnce(&str, &str) -> Result<Value>,
    ) -> Result<Option<Value>> {
        if bytes.len() as u64 > LIMIT
            || digest(&meta["digest"]) != Some(format!("{:x}", Sha256::digest(bytes)).as_str())
        {
            return Ok(None);
        }
        let Ok(Unique(index)) = serde_json::from_slice(bytes) else {
            return Ok(None);
        };
        let keys = match inventory(&index) {
            None => return Ok(None),
            Some(Inventory::Conflict) => {
                return Err("conflicting artifacts for one input key".into());
            }
            Some(Inventory::Keys(keys)) => keys,
        };
        let Some(mut advertised) = strings(&meta["advertised"]) else {
            return Ok(None);
        };
        advertised.sort_unstable();
        if advertised.is_empty() || advertised != keys {
            return Ok(None);
        }
        let producer = &index["producer"];
        let run = lookup(valid_id(&producer["run"])?, valid_id(&producer["attempt"])?)?;
        if !trusted(
            run["repository"]["full_name"] == crate::publication_policy::REPO,
            run["head_branch"] == crate::publication_policy::BRANCH,
            run["path"] == ".github/workflows/cache-release-publish.yml",
            run["event"] == "workflow_dispatch",
            run["event"] == "schedule",
            index["source"].as_str().ok_or("missing source")?.as_bytes(),
            meta["source"]
                .as_str()
                .ok_or("missing advertised source")?
                .as_bytes(),
        ) {
            return Err("untrusted checkpoint producer".into());
        }
        Ok(Some(index))
    }
    fn verify(descriptor: &OsStr, path: &OsStr) -> Result<Option<Value>> {
        let Unique(meta) = serde_json::from_reader(fs::File::open(descriptor)?.take(LIMIT + 1))?;
        let mut bytes = Vec::new();
        fs::File::open(path)?
            .take(LIMIT + 1)
            .read_to_end(&mut bytes)?;
        read_index(&meta, &bytes, |_, _| Ok(meta["run"].clone()))
    }
    pub fn run(descriptor: &OsStr, path: &OsStr) -> ExitCode {
        match verify(descriptor, path) {
            Ok(v) => {
                println!("{}", json!(v));
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("generation checkpoint: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn index_fields_require_exact_digest_and_preserve_string_order() {
            let d = "0e".repeat(32);
            assert_eq!(digest(&json!(d)), Some(d.as_str()));
            for bad in [
                json!(d.to_uppercase()),
                json!("a".repeat(63)),
                json!("a".repeat(65)),
                json!(["f".repeat(64)]),
                json!(0),
            ] {
                assert_eq!(digest(&bad), None);
            }
            assert_eq!(strings(&json!([])), Some(vec![]));
            assert_eq!(
                strings(&json!(["b", "", "α", "b"])),
                Some(vec!["b", "", "α", "b"])
            );
            for bad in [
                json!("a"),
                json!(["ok", null]),
                json!(["ok", 2]),
                json!([[]]),
            ] {
                assert_eq!(strings(&bad), None);
            }
        }
        #[test]
        fn producer_ids_accept_unbounded_decimal_text_but_never_zero_or_leading_zero() {
            for id in ["1", "10", "18446744073709551616000000000000000"] {
                assert_eq!(valid_id(&json!(id)).unwrap(), id);
            }
            for bad in [
                json!(0),
                json!(1),
                Value::Null,
                json!(""),
                json!("0"),
                json!("01"),
                json!("-1"),
                json!("+1"),
                json!("1 "),
                json!("2０"),
            ] {
                assert_eq!(
                    valid_id(&bad).unwrap_err().to_string(),
                    "invalid checkpoint producer"
                );
            }
        }
        #[test]
        fn unique_rejects_decoded_duplicate_names_before_reading_the_second_value() {
            for text in [
                r#"{"x":1,"x":2}"#,
                r#"{"offset":0,"off\u0073et":}"#,
                r#"{"extension":[{},{"name":1,"name":2}]}"#,
            ] {
                let err = serde_json::from_str::<Unique>(text).err().unwrap();
                assert!(
                    err.to_string().starts_with("duplicate index field"),
                    "{err}"
                );
            }
            for bad in [r#"{"x":}"#, r#"{"x":0,"y":[}"#, r#"{"x":1,2:1}"#] {
                let err = serde_json::from_str::<Unique>(bad).err().unwrap();
                assert!(!err.to_string().contains("duplicate index field"), "{err}");
            }
        }
        #[test]
        fn unique_preserves_nested_values_and_the_original_type_diagnostic() {
            let text = r#"{"nested":[{"x":"\u2603"},{"x":null},[1,-1,1.25,true,false],18446744073709551615]}"#;
            let Unique(decoded) = serde_json::from_str(text).unwrap();
            assert_eq!(decoded, serde_json::from_str::<Value>(text).unwrap());
            let expected: &dyn de::Expected = &Reader;
            assert_eq!(expected.to_string(), "a unique-key JSON value");
        }
    }
}
