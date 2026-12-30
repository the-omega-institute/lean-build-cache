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
    const V3: &str = "compiler-checkpoints-v3";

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

    impl Sources {
        fn actions(&mut self) -> Result<()> {
            let units = compiler_inventory("unit")?;
            inventory(&units)?;
            for row in units.as_array().ok_or("missing compiler units")? {
                let id = row["id"].as_str().ok_or("invalid compiler unit")?;
                self.archives.entry(id.to_owned()).or_insert_with(|| {
                    json!({
                    "version":"actions-cache","sha256":row["sha256"],"bytes":row["bytes"]})
                });
            }
            if self.archives.is_empty() {
                return Ok(());
            }
            let catalogs = compiler_inventory("catalog")?;
            let mut seen = BTreeSet::new();
            let mut ordered = Vec::new();
            for row in catalogs.as_array().ok_or("missing compiler catalogs")? {
                let id = row["id"].as_str().ok_or("invalid catalog id")?;
                let sha = row["sha256"].as_str().ok_or("invalid catalog digest")?;
                let bytes = row["bytes"].as_u64().unwrap_or(0);
                if !catalog_address(id.as_bytes(), sha.as_bytes(), bytes) {
                    return Err("invalid compiler cache catalog".into());
                }
                if seen.insert(id) {
                    ordered.push((id, bytes));
                }
            }
            for (id, bytes) in ordered.into_iter().rev() {
                if let Some(catalog) = cache_catalog(id, bytes)? {
                    self.catalogs.push(decode(&catalog)?);
                }
            }
            Ok(())
        }

        fn release(&mut self, version: &str, name: &str, asset: &Value) -> Result<()> {
            let raw = asset["digest"].as_str().unwrap_or_default();
            let sha = raw.strip_prefix("sha256:").unwrap_or(raw);
            let bytes = asset["size"].as_u64().unwrap_or(0);
            if let Some(id) = address(name, "compiler-units-", ".json") {
                if !catalog_address(id.as_bytes(), sha.as_bytes(), bytes) {
                    return Err("invalid compiler unit catalog".into());
                }
                self.catalogs.push(decode(&read_bytes(asset)?)?);
            } else if let Some(id) = address(name, "compiler-unit-", ".tar.gz") {
                self.archives.entry(id.to_owned()).or_insert_with(|| {
                    json!({
                    "version":version,"sha256":sha,"bytes":bytes})
                });
            }
            Ok(())
        }
    }

    // Normalize legacy rows for the same dependency and checkpoint selector used
    // by physical assembly. A v1 identity has no compatible archive.
    pub(crate) fn units(catalog: &Value, coherent: bool) -> Result<Rows> {
        let mut result = Rows::new();
        let mathlib = &catalog["mathlib"];
        for (key, row) in catalog["units"]
            .as_object()
            .ok_or("invalid checkpoint units")?
        {
            let inputs = if coherent { &row["inputs"] } else { row };
            let inputs = inputs.as_object().ok_or("invalid checkpoint inputs")?;
            let mut pairs = inputs.iter().collect::<Vec<_>>();
            pairs.sort_unstable_by_key(|(n, _)| *n);
            let members = pairs.iter().map(|(name, _)| *name).collect::<Vec<_>>();
            let mut unit = json!({"members":members,"deps":[]});
            let expected = if coherent {
                let context = row["context"]
                    .as_str()
                    .ok_or("missing checkpoint context")?;
                if !lowercase_hex(context.as_bytes(), 64) {
                    return Err("invalid checkpoint context".into());
                }
                unit["context"] = json!(context);
                unit["deps"] = row["deps"].clone();
                fingerprint(&json!(["lean-compiler-unit-v3", mathlib, pairs, context]))?
            } else {
                fingerprint(&json!(["lean-compiler-unit-v2", mathlib, pairs]))?
            };
            if &expected != key {
                if !coherent
                    && &fingerprint(&json!(["lean-compiler-unit-v1", mathlib, pairs]))? == key
                {
                    continue;
                }
                return Err("compiler unit inputs differ from catalog".into());
            }
            result.insert(key.clone(), unit);
        }
        Ok(result)
    }

    pub(crate) fn recover(mut request: Value) -> Result<Value> {
        let mut schedule = request["schedule"].take();
        let plan = &request["plan"];
        let mathlib = plan["mathlib"].as_str().ok_or("missing mathlib")?;
        let mut cold = BTreeMap::new();
        for unit in schedule["units"]
            .as_object()
            .ok_or("invalid compiler schedule")?
            .values()
        {
            for member in unit["members"]
                .as_array()
                .ok_or("invalid compiler members")?
            {
                let name = member.as_str().ok_or("invalid compiler member")?;
                let wanted = plan["targets"][name]["key"]
                    .as_str()
                    .ok_or("missing compiler input")?;
                if cold.insert(name.to_owned(), wanted).is_some() {
                    return Err("duplicate compiler member".into());
                }
            }
        }
        if cold.is_empty() {
            return Ok(schedule);
        }
        let seeds = &mut schedule["seeds"];
        if !seeds["owners"].is_object() || !seeds["rows"].is_object() {
            return Err("missing seed maps".into());
        }
        let mut sources = Sources::default();
        sources.actions()?;
        compiler_assets(plan, |v, n, a| sources.release(v, n, a))?;
        sources.catalogs.sort_by_key(|c| c["format"] != V3);
        let cache = sources
            .archives
            .iter()
            .filter_map(|(id, row)| {
                let sha = row["sha256"].as_str()?;
                (lowercase_hex(sha.as_bytes(), 64) && row["bytes"].as_u64()? > 0)
                    .then(|| (id.clone(), sha.to_owned()))
            })
            .collect();
        let mut taken = BTreeSet::new();
        let mut fallbacks = Rows::new();
        for catalog in sources.catalogs {
            if catalog["mathlib"]
                .as_str()
                .ok_or("missing catalog mathlib")?
                != mathlib
            {
                continue;
            }
            let coherent = catalog["format"] == V3;
            let dag = json!({"compiler_dag":{"units":units(&catalog,coherent)?}});
            for (key, (id, _)) in select(&dag, &cache, &Physical::default())? {
                let archive = &sources.archives[&id];
                let version = archive["version"]
                    .as_str()
                    .ok_or("missing compiler version")?;
                let asset = format!("compiler-unit-{key}.tar.gz");
                let owner = format!("{version}/{asset}");
                let unit = &catalog["units"][&key];
                let inputs = if coherent { &unit["inputs"] } else { unit };
                let mut used = false;
                for (name, input) in inputs.as_object().ok_or("invalid checkpoint inputs")? {
                    let Some(wanted) = cold.get(name) else {
                        continue;
                    };
                    let input = input.as_str().ok_or("invalid compiler input")?;
                    let previous = &seeds["owners"][name];
                    let existing = previous.as_str().is_some_and(|s| !s.is_empty());
                    let accepted = eligible(
                        wanted.as_bytes(),
                        input.as_bytes(),
                        taken.contains(name),
                        existing,
                        coherent,
                    );
                    if fallback(accepted, existing, coherent) {
                        fallbacks.insert(name.clone(), previous.clone());
                    }
                    if accepted {
                        used = true;
                        taken.insert(name.clone());
                        seeds["owners"][name] = json!(owner);
                    }
                }
                if used {
                    let mut row = archive.clone();
                    row["key"] = json!(asset);
                    row["asset"] = json!(asset);
                    row["fingerprint"] = json!(key);
                    row["artifact_kind"] = json!("compiler");
                    row["members"] = dag["compiler_dag"]["units"][&key]["members"].clone();
                    if coherent {
                        row["cache_id"] = json!(id);
                    }
                    seeds["rows"][&owner] = row;
                }
            }
        }
        if !fallbacks.is_empty() {
            seeds["fallbacks"] = Value::Object(fallbacks);
        }
        Ok(schedule)
    }

    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { recover(serde_json::from_slice(&fs::read(path)?)?) };
        match request() {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler recovery: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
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
