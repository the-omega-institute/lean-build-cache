//! Reconstruct the compiler coordinator's pending lanes for one source.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> planned && fresh && id@.len() == 64,
    ok ==> forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] id@[i]) <= ('9' as u8) || ('a' as u8) <= id@[i] <= ('f' as u8))
))]
fn pending_key(id: &[u8], planned: bool, fresh: bool) -> bool {
    planned && fresh && crate::publication_policy::lowercase_hex(id, 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (index < count && fresh && mapped)
))]
fn physical_lane(index: u64, count: u64, fresh: bool, mapped: bool) -> bool {
    index < count && fresh && mapped
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fresh && (scheduled || received))
))]
fn covered_dependency(fresh: bool, scheduled: bool, received: bool) -> bool {
    fresh && (scheduled || received)
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (resume && !coherent && members > 0 && recovered == members)
))]
fn omit_unit(resume: bool, coherent: bool, members: usize, recovered: usize) -> bool {
    resume && !coherent && members > 0 && recovered == members
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (missing > 0)
))]
fn pending_lane(missing: usize) -> bool {
    missing > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (count > 0 && count == distinct && units != shards)
))]
fn valid_scope(count: usize, distinct: usize, units: bool, shards: bool) -> bool {
    count > 0 && count == distinct && units != shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (groups > 0 && groups <= 256 && received == distinct)
))]
fn scope_request(groups: usize, received: usize, distinct: usize) -> bool {
    groups > 0 && groups <= 256 && received == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (lane < count && groups > 0 && groups == distinct)
))]
fn assigned_lane(lane: usize, count: usize, groups: usize, distinct: usize) -> bool {
    lane < count && groups > 0 && groups == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (count > 0 && count == distinct && last < lanes)
))]
fn assigned_batch(count: usize, distinct: usize, last: usize, lanes: usize) -> bool {
    count > 0 && count == distinct && last < lanes
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!coherent && valid_digest && installed)
))]
fn historical_worker(coherent: bool, valid_digest: bool, installed: bool) -> bool {
    !coherent && valid_digest && installed
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (requested > 0 && completed == requested)
))]
fn complete_batch(requested: usize, completed: usize) -> bool {
    requested > 0 && completed == requested
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (!complete && (!coherent || assembled))
))]
fn needs_assembly(complete: bool, coherent: bool, assembled: bool) -> bool {
    !complete && (!coherent || assembled)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (coherent && unique && assigned == completed + pending)
))]
fn worker_layout(
    coherent: bool,
    unique: bool,
    assigned: usize,
    completed: usize,
    pending: usize,
) -> bool {
    coherent && unique && completed <= assigned && assigned - completed == pending
}

pub(crate) mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use crate::compiler_receipts::runtime::{
        Selected, assembly_rows, checked_results, complete_rows,
    };
    #[cfg(not(verus_keep_ghost))]
    use crate::module_promotion::runtime::{
        checked_compiler_plan, coherent_units, expand, load_splits, recover_rows, unit_entries,
        verify_checkout,
    };
    #[cfg(not(verus_keep_ghost))]
    use crate::staged_compiler::runtime::matches_plan;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Map, Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(not(verus_keep_ghost))]
    use std::{ffi::OsString, io::Write, process::ExitCode};
    #[cfg(verus_keep_ghost)]
    use vstd::{
        assert_seqs_equal_internal, assert_sets_equal_internal, map::assert_maps_equal_internal,
    };

    #[cfg(not(verus_keep_ghost))]
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    #[cfg(not(verus_keep_ghost))]
    type Rows = Map<String, Value>;
    #[cfg(not(verus_keep_ghost))]
    type Splits = BTreeMap<String, Value>;
    type Owners<'a> = BTreeMap<&'a str, &'a str>;
    type Checked<V, T> = std::result::Result<T, <V as PendingValue>::Fault>;

    #[cfg(verus_keep_ghost)]
    verus! {
    type Name=Seq<char>;
    type Owned=Map<Name,Name>;
    type Items<'a,V>=Seq<(&'a String,&'a V)>;

    trait PendingValue: Sized {
        type Fault;
        type Rows;
        spec fn message(msg:Name)->Self::Fault;
        spec fn as_rows(&self)->Option<&Self::Rows>;
        spec fn as_name(&self)->Option<&str>;
        spec fn as_list(&self)->Option<&[Self]>;
        spec fn at(&self,key:Name)->&Self;
        fn error(s:&'static str)->(r:Self::Fault) ensures r==Self::message(s@);
        fn object(&self)->(r:Option<&Self::Rows>) ensures r==self.as_rows();
        fn string(&self)->(r:Option<&str>) ensures r==self.as_name();
        fn list(&self)->(r:Option<&[Self]>) ensures r==self.as_list();
        fn field<'a>(&'a self,key:&str)->(r:&'a Self) ensures r==self.at(key@);
        fn assign<'a>(owners:&mut Owners<'a>,name:&'a str,key:&'a str)->(r:Option<&'a str>)
            ensures final(owners).deep_view()==old(owners).deep_view().insert(name@,key@),
                (r is Some)==old(owners).deep_view().contains_key(name@);
        spec fn table(rows:&Self::Rows)->Map<Name,Self>;
        spec fn item(&self,key:Name)->Option<&Self>;
        spec fn equal_json(&self,other:&Self)->bool;
        spec fn string_value(value:Name)->Self;
        fn new_map() -> (r: Self::Rows)
            ensures Self::table(&r)==Map::<Name,Self>::empty();
        fn lookup<'a>(&'a self,key:&str) -> (r: Option<&'a Self>)
            ensures r==self.item(key@);
        fn same(&self,other:&Self) -> (r: bool)
            ensures r==self.equal_json(other);
        fn archive_key(version:&str,asset:&str) -> (r: String)
            ensures r@==version@ + "/"@ + asset@;
        fn address(key:&String) -> (r: Self)
            ensures r==Self::string_value(key@);
        fn put(rows:&mut Self::Rows,key:String,value:Self) -> (r: ())
            ensures Self::table(final(rows))==Self::table(old(rows)).insert(key@,value);
        fn or_insert(rows:&mut Self::Rows,key:&String,row:&Self) -> (r: ())
            ensures Self::table(final(rows))==if Self::table(old(rows)).contains_key(key@){Self::table(old(rows))}else{Self::table(old(rows)).insert(key@,*row)};

        fn row<'a>(rows:&'a Self::Rows,name:&str) -> (r: Option<&'a Self>)
            ensures match r {Some(v)=>Self::table(rows).contains_key(name@) && *v==Self::table(rows)[name@],None=>!Self::table(rows).contains_key(name@)};
        fn visit<'a>(set:&mut Needed<'a>,name:&'a str) -> (r: bool)
            ensures final(set).deep_view()==old(set).deep_view().insert(name@), r==!old(set).deep_view().contains(name@);
        spec fn split_at(splits:&BTreeMap<String,Self>,name:Name)->Option<&Self>;
        spec fn keys(rows:&Self::Rows)->Seq<&str>;
        fn owner<'a>(owners:&Owners<'a>,name:&str) -> (r: Option<&'a str>)
            ensures match r {Some(k)=>owners.deep_view().contains_key(name@) && k@==owners.deep_view()[name@],None=>!owners.deep_view().contains_key(name@)};
        fn has(rows:&Self::Rows,key:&str) -> (r: bool)
            ensures r==Self::table(rows).contains_key(key@);
        fn split<'a>(splits:&'a BTreeMap<String,Self>,key:&str) -> (r: Option<&'a Self>)
            ensures r==Self::split_at(splits,key@);
        fn key_names(rows:&Self::Rows) -> (r: Vec<&str>)
            ensures r@==Self::keys(rows);
        spec fn decimal_key(i:usize)->Name;
        spec fn ordered_set(needed:Set<Name>)->Self;
        spec fn encoded(lanes:Seq<usize>,units:Set<Name>,lane_units:Map<Name,Self>)->Self;
        fn decimal(i:usize) -> (r: String)
            ensures r@==Self::decimal_key(i);
        fn unit_list(needed:&Needed<'_>) -> (r: Self)
            ensures r==Self::ordered_set(needed.deep_view());
        fn merge<'a>(units:&mut Needed<'a>,needed:Needed<'a>) -> (r: ())
            ensures final(units).deep_view()==old(units).deep_view().union(needed.deep_view());
        fn pending_json(lanes:Vec<usize>,units:Needed<'_>,lane_units:Self::Rows) -> (r: Self)
            ensures r==Self::encoded(lanes@,units.deep_view(),Self::table(&lane_units));
    }
    trait Entries<'a>:PendingValue+'a {
        type Iter;
        spec fn ordered(rows:&'a Self::Rows)->Items<'a,Self>;
        spec fn remaining(it:&Self::Iter)->Items<'a,Self>;
        fn entries(rows:&'a Self::Rows)->(r:Self::Iter)
            ensures Self::remaining(&r)==Self::ordered(rows);
        fn next(it:&mut Self::Iter)->(r:Option<(&'a String,&'a Self)>)
            ensures match r {
                None=>Self::remaining(old(it)).len()==0,
                Some(pair)=>Self::remaining(old(it)).len()>0 && Self::remaining(old(it))[0]==pair &&
                    Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
            };
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait PendingValue: Sized {
        type Fault;
        type Rows;
        fn error(s: &'static str) -> Self::Fault;
        fn object(&self) -> Option<&Self::Rows>;
        fn string(&self) -> Option<&str>;
        fn list(&self) -> Option<&[Self]>;
        fn field<'a>(&'a self, key: &str) -> &'a Self;
        fn assign<'a>(owners: &mut Owners<'a>, name: &'a str, key: &'a str) -> Option<&'a str>;
        fn new_map() -> Self::Rows;
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self>;
        fn same(&self, other: &Self) -> bool;
        fn archive_key(version: &str, asset: &str) -> String;
        fn address(key: &String) -> Self;
        fn put(rows: &mut Self::Rows, key: String, value: Self) -> ();
        fn or_insert(rows: &mut Self::Rows, key: &String, row: &Self) -> ();
        fn row<'a>(rows: &'a Self::Rows, name: &str) -> Option<&'a Self>;
        fn visit<'a>(set: &mut Needed<'a>, name: &'a str) -> bool;
        fn owner<'a>(owners: &Owners<'a>, name: &str) -> Option<&'a str>;
        fn has(rows: &Self::Rows, key: &str) -> bool;
        fn split<'a>(splits: &'a BTreeMap<String, Self>, key: &str) -> Option<&'a Self>;
        fn key_names(rows: &Self::Rows) -> Vec<&str>;
        fn decimal(i: usize) -> String;
        fn unit_list(needed: &Needed<'_>) -> Self;
        fn merge<'a>(units: &mut Needed<'a>, needed: Needed<'a>) -> ();
        fn pending_json(lanes: Vec<usize>, units: Needed<'_>, lane_units: Self::Rows) -> Self;
    }

    #[cfg(not(verus_keep_ghost))]
    trait Entries<'a>: PendingValue + 'a {
        type Iter;
        fn entries(rows: &'a Self::Rows) -> Self::Iter;
        fn next(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl PendingValue for Value {
        type Fault = Box<dyn std::error::Error>;
        type Rows = Rows;
        // verus-boundary dfda9fa252e06dafd03178a56ad73123f7e60efbb28c895ce9e039caaa993e3a Box the original static diagnostic via the standard error conversion.
        fn error(s: &'static str) -> Self::Fault {
            s.into()
        }
        // verus-boundary 5f1af0a095063a3d7470691bf66b8a4bb7447d70b2b113d69fa9c453908357e3 Observe the optional borrowed serde_json object.
        fn object(&self) -> Option<&Self::Rows> {
            self.as_object()
        }
        // verus-boundary 5dfbbfc86e57d1566e500706a70516686a9be8c8cc6391468554f8edfe251f7b Observe the optional borrowed serde_json string.
        fn string(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary ce70ca97b46eb639dbd33a22b57f42b9da99b1e64733597348be4c035dbb5d62 Borrow the original serde_json array as a slice, preserving element order.
        fn list(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 3fda317d82ca64cc3f51543a1659a0a958101109a76228b56d96f22318253150 Use serde_json string indexing, returning JSON null for a missing field.
        fn field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary eaa1fc26e403fa75e8668a7c3e57dd41cd9ad8b36e08618e6e9dc34579d394f3 Insert borrowed member and owner strings and return the previous std BTreeMap entry, if any.
        fn assign<'a>(owners: &mut Owners<'a>, name: &'a str, key: &'a str) -> Option<&'a str> {
            owners.insert(name, key)
        }
        // verus-boundary 23b9ae091451bf024def30aa3392e29d5844dd0c3506c61f2ea74e637ed8616e Construct the empty serde_json object map.
        fn new_map() -> Self::Rows {
            Rows::new()
        }
        // verus-boundary 9d8408f5632942a05efd489bc805c256f52da9ccc8cd83fdd4f9d4f94a32f835 Use serde_json get to distinguish a missing field from a present null.
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self> {
            self.get(key)
        }
        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Observe serde_json Value equality without a coercion.
        fn same(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary b6650112f98bfef843aed512876b0766198e0aba24c40643c78f5730cdb2dd62 Format the recovered archive address with the original slash separator using std formatting.
        fn archive_key(version: &str, asset: &str) -> String {
            format!("{version}/{asset}")
        }
        // verus-boundary 5a0e202667d9442ef9c9a965fd8db19776438580158bb7306aa846c902d31128 Serialize a checked archive address as a serde_json string.
        fn address(key: &String) -> Self {
            json!(key)
        }
        // verus-boundary 5c119d0c6793121e5dc4600cc03ab07fd646154907295c1ab91409f91bc425dc Insert a supplied owned String key and value into the serde_json object without an extra allocation.
        fn put(rows: &mut Self::Rows, key: String, value: Self) -> () {
            rows.insert(key, value);
        }
        // verus-boundary 672e4065dab1c8b8008cf4ffc42aeeb1b840fe632dec52c22d922560a2742ab3 Use serde_json entry.or_insert_with to retain the first archive row under each address.
        fn or_insert(rows: &mut Self::Rows, key: &String, row: &Self) -> () {
            rows.entry(key.clone()).or_insert_with(|| row.clone());
        }
        // verus-boundary edd933875c3c0996616ff1c123e54582f1bddca4823a18ea31c48fc96c62bb58 Observe the optional borrowed serde_json row at a key.
        fn row<'a>(rows: &'a Self::Rows, name: &str) -> Option<&'a Self> {
            rows.get(name)
        }
        // verus-boundary ed113c23b84859e919541313e3e1822bf3abb4ec5b360c1fb4bfd02606da3462 Insert a borrowed str in std BTreeSet and return freshness. The pinned vstd does not derive the required borrowed str ordering laws.
        fn visit<'a>(set: &mut Needed<'a>, name: &'a str) -> bool {
            set.insert(name)
        }
        // verus-boundary c10f1104aec9bb27c81aecc62bbdc2cf5c0f6997ae856edd5ea9dc393c246365 Look up a borrowed str in the std BTreeMap and copy its optional borrowed value.
        fn owner<'a>(owners: &Owners<'a>, name: &str) -> Option<&'a str> {
            owners.get(name).copied()
        }
        // verus-boundary 9718808c9091826b67b9736353f23e69c4163bb2c40f5dfdeb863f3478856725 Observe serde_json object key presence, including a present null.
        fn has(rows: &Self::Rows, key: &str) -> bool {
            rows.contains_key(key)
        }
        // verus-boundary 22b8576e9bc1c4a4d2f26fc32b525d6650f165c089e79da2067f11a956adfad4 Borrow the std BTreeMap split entry selected by the supplied string.
        fn split<'a>(splits: &'a BTreeMap<String, Self>, key: &str) -> Option<&'a Self> {
            splits.get(key)
        }
        // verus-boundary 1a4e148ffd23a8f7d09600a715a94acf82e62180d6fb5289acc8d76436ff0d2d Collect borrowed serde_json keys in the existing map iteration order.
        fn key_names(rows: &Self::Rows) -> Vec<&str> {
            rows.keys().map(String::as_str).collect()
        }
        // verus-boundary 7a01a0837d9514a1e3165ea55278b63285783e09bdaa1b0c64c9c31f010294e0 Format the physical index with standard unsigned decimal formatting.
        fn decimal(i: usize) -> String {
            i.to_string()
        }
        // verus-boundary e6e12a82f3db2a124619011a747ce821c5be63524c0fe6ad2a6144ae46be0baa Serialize the sorted borrowed BTreeSet via serde_json without changing its iteration order.
        fn unit_list(needed: &Needed<'_>) -> Self {
            json!(needed)
        }
        // verus-boundary 7722cfe3dc42bc2361f7afc9bbb740b2d43eb005af53e3e7b589c8dbbef7f11d Extend the ordered std set with the supplied unit set using its native deduplication.
        fn merge<'a>(units: &mut Needed<'a>, needed: Needed<'a>) -> () {
            units.extend(needed);
        }
        // verus-boundary b8ebb237570edbd6d1fcd36c64df96d1f0aa5262d18b4fef6318ce0a6a89d398 Serialize the three already computed collections into the original serde_json envelope.
        fn pending_json(lanes: Vec<usize>, units: Needed<'_>, lane_units: Self::Rows) -> Self {
            json!({"lanes":lanes,"units":units,"lane_units":lane_units})
        }
    }

    #[cfg(not(verus_keep_ghost))]
    impl<'a> Entries<'a> for Value {
        type Iter = serde_json::map::Iter<'a>;
        // verus-boundary 9fa1b3ee5605fc65558fa3ddd2558697fc5d4e346dce8178867d0b6d38ce36af Borrow the installed serde_json map iterator in its native key order.
        fn entries(rows: &'a Self::Rows) -> Self::Iter {
            rows.iter()
        }
        // verus-boundary 8d5788e22699561922fb22d496a37f2c411302eea222ced75f6e9332b162feaf Observe one pair and consume the head of the borrowed serde_json iterator.
        fn next(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==match v.as_rows(){Some(r)=>Ok(r),None=>Err(V::message("expected compiler map"@))},
    ))]
    fn rows<V: PendingValue>(v: &V) -> Checked<V, &V::Rows> {
        match v.object() {
            Some(r) => Ok(r),
            None => Err(V::error("expected compiler map")),
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==match v.as_name(){Some(r)=>Ok(r),None=>Err(V::message("expected compiler name"@))},
    ))]
    fn text<V: PendingValue>(v: &V) -> Checked<V, &str> {
        match v.string() {
            Some(r) => Ok(r),
            None => Err(V::error("expected compiler name")),
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn listed<V:PendingValue>(values:Seq<V>,prefix:Seq<&str>)->Result<Seq<&str>,V::Fault>
        decreases values.len()
    {
        if values.len()==0 {Ok(prefix)}
        else {match values[0].as_name() {
            None=>Err(V::message("expected compiler name"@)),
            Some(n)=>listed(values.drop_first(),prefix.push(n)),
        }}
    }

    spec fn parsed<V:PendingValue>(v:&V)->Result<Seq<&str>,V::Fault> {
        match v.as_list() {
            None=>Err(V::message("expected compiler list"@)),
            Some(l)=>listed(l@,Seq::empty()),
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        parsed(v)==match out {Ok(items)=>Ok(items@),Err(e)=>Err(e)},
    ))]
    fn names<V: PendingValue>(v: &V) -> Checked<V, Vec<&str>> {
        let Some(values) = v.list() else {
            return Err(V::error("expected compiler list"));
        };
        let mut result = Vec::with_capacity(values.len());
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(values@.skip(0)==values@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=values.len(), listed(values@.skip(i as int),result@)==parsed(v),
            decreases values.len()-i,
        ))]
        while i < values.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(values@.skip(i as int)[0]==values@[i as int]);
                assert(values@.skip(i as int).drop_first()==values@.skip(i+1));
            }
            result.push(text(&values[i])?);
            i += 1;
        }
        Ok(result)
    }

    #[cfg(not(verus_keep_ghost))]
    fn recover(plan: &mut Value, selected: Option<&Selected>) -> Result<(Splits, Rows)> {
        plan["source_only"] = json!(true);
        let original = if let Some(units) = selected {
            let ready = assembly_rows(plan, units, true)?;
            Some(std::mem::replace(&mut plan["shards"], ready))
        } else {
            None
        };
        let splits = if rows(&plan["shards"])?.is_empty() {
            Splits::new()
        } else {
            load_splits(plan)?
        };
        if let Some(original) = original {
            plan["shards"] = original;
        }
        expand(plan, splits.clone())?;
        // An unassembled child still belongs to a pending lane, but has no
        // content address to look up until its inputs are known.
        let mut ready = if let Some(units) = selected {
            assembly_rows(plan, units, true)?
        } else {
            plan["shards"].clone()
        };
        if selected.is_some() {
            let scoped = plan["shards"]
                .as_object_mut()
                .ok_or("missing compiler shards")?;
            for (group, row) in rows(&ready)? {
                scoped.insert(group.clone(), row.clone());
            }
        }
        let mut complete = Rows::new();
        let inherited = rows(&plan["inherited"])?;
        let remaining = ready.as_object_mut().ok_or("missing compiler shards")?;
        remaining.retain(|name, shard| {
            if let Some(row) = inherited
                .get(name)
                .filter(|r| matches_plan(r, shard, false))
            {
                complete.insert(name.clone(), row.clone());
                return false;
            }
            true
        });
        if !remaining.is_empty() {
            let all = std::mem::replace(&mut plan["shards"], ready);
            let recovered = recover_rows(plan)?;
            for (name, row) in rows(&recovered)? {
                if matches_plan(row, &plan["shards"][name], false) {
                    complete.insert(name.clone(), row.clone());
                }
            }
            plan["shards"] = all;
        }
        Ok((splits, complete))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Seeds<V>=(Map<Name,V>,Map<Name,V>);
    spec fn original_input<V:PendingValue>(target:&V)->bool {
        match target.item("compiler_input"@) { None=>true,Some(value)=>value.equal_json(target.at("key"@)) }
    }

    spec fn assign_seeds<V:PendingValue>(plan:&V,row:&V,group:Name,key:Name,members:Seq<&str>,state:Seeds<V>)->Result<Seeds<V>,V::Fault>
        decreases members.len()
    {
        if members.len()==0 {Ok(state)}
        else {
            let name=members[0]@;
            let target=plan.at("targets"@).at(name);
            if !(target.at("shard"@).as_name() matches Some(s) && s@==group) {
                Err(V::message("invalid compiler shard assignment"@))
            } else {
                let archives=if state.0.contains_key(key) {state.0} else {state.0.insert(key,*row)};
                let owners=state.1.insert(name,V::string_value(key));
                let after=if original_input(target) {(archives,owners)} else {state};
                assign_seeds(plan,row,group,key,members.drop_first(),after)
            }
        }
    }

    spec fn restored<V:PendingValue>(plan:&V,items:Items<V>,state:Seeds<V>)->Result<Seeds<V>,V::Fault>
        decreases items.len()
    {
        if items.len()==0 {Ok(state)}
        else {
            let (group,row)=items[0];
            let version=row.at("version"@).as_name();
            let asset=row.at("asset"@).as_name();
            if version is None || asset is None {Err(V::message("expected compiler name"@))}
            else {
                let key=version->Some_0@ + "/"@ + asset->Some_0@;
                match parsed(row.at("members"@)) {
                    Err(e)=>Err(e),
                    Ok(xs)=>match assign_seeds(plan,row,group@,key,xs,state) {
                        Err(e)=>Err(e),
                        Ok(next)=>restored(plan,items.drop_first(),next),
                    }
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        assign_seeds(plan,row,group@,key@,members@,(V::table(old(archives)),V::table(old(owners))))==
            match out {Ok(())=>Ok((V::table(final(archives)),V::table(final(owners)))),Err(e)=>Err(e)},
    ))]
    fn seed_members<V: PendingValue>(
        plan: &V,
        row: &V,
        group: &String,
        key: &String,
        members: Vec<&str>,
        archives: &mut V::Rows,
        owners: &mut V::Rows,
    ) -> Checked<V, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(members@.skip(0)==members@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=members.len(),
                assign_seeds(plan,row,group@,key@,members@.skip(i as int),(V::table(archives),V::table(owners)))==
                    assign_seeds(plan,row,group@,key@,members@,(V::table(old(archives)),V::table(old(owners)))),
            decreases members.len()-i,
        ))]
        while i < members.len() {
            let name = members[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(members@.skip(i as int)[0]==name);
                assert(members@.skip(i as int).drop_first()==members@.skip(i+1));
            }
            let target = plan.field("targets").field(name);
            if target.field("shard").string() != Some(group.as_str()) {
                return Err(V::error("invalid compiler shard assignment"));
            }
            let keep = match target.lookup("compiler_input") {
                Some(previous) => previous.same(target.field("key")),
                None => true,
            };
            if keep {
                V::or_insert(archives, key, row);
                V::put(owners, name.to_string(), V::address(key));
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        restored(plan,V::ordered(complete),(Map::empty(),Map::empty()))==
            match out {Ok((a,o))=>Ok((V::table(&a),V::table(&o))),Err(e)=>Err(e)},
    ))]
    fn recovered_seeds<'a, V: Entries<'a>>(
        plan: &V,
        complete: &'a V::Rows,
    ) -> Checked<V, (V::Rows, V::Rows)> {
        let mut archives = V::new_map();
        let mut owners = V::new_map();
        let mut it = V::entries(complete);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant restored(plan,V::remaining(&it),(V::table(&archives),V::table(&owners)))==
                restored(plan,V::ordered(complete),(Map::empty(),Map::empty())),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((group, row)) = V::next(&mut it) else {
                return Ok((archives, owners));
            };
            let key = V::archive_key(text(row.field("version"))?, text(row.field("asset"))?);
            let members = names(row.field("members"))?;
            seed_members(plan, row, group, &key, members, &mut archives, &mut owners)?;
        }
    }

    // Traverse breadth-first in dependency order so each retained unit's
    // list of direct successors follows the coordinator's original order.
    #[cfg(not(verus_keep_ghost))]
    fn collapse(units: &Rows, warm: &Rows, resume: bool, coherent: bool) -> Result<Rows> {
        let mut reverse = BTreeMap::<&str, Vec<&str>>::new();
        let mut pending = BTreeMap::new();
        let mut queue = std::collections::VecDeque::new();
        for (key, unit) in units {
            let deps = names(&unit["deps"])?;
            let mut unique = BTreeSet::new();
            for dep in &deps {
                if !units.contains_key(*dep) || !unique.insert(*dep) {
                    return Err("invalid compiler dependency".into());
                }
                reverse.entry(dep).or_default().push(key);
            }
            if deps.is_empty() {
                queue.push_back(key.as_str())
            }
            pending.insert(key.as_str(), deps.len());
        }
        let mut kept = Rows::new();
        let mut forwarded = BTreeMap::<&str, BTreeSet<&str>>::new();
        while let Some(key) = queue.pop_front() {
            let unit = &units[key];
            let mut parents = BTreeSet::new();
            for dep in names(&unit["deps"])? {
                parents.extend(
                    forwarded
                        .get(dep)
                        .ok_or("missing compiler prerequisite")?
                        .iter()
                        .copied(),
                );
            }
            let members = names(&unit["members"])?;
            if members.is_empty() {
                return Err("empty compiler unit".into());
            }
            let count = members.iter().filter(|m| warm.contains_key(**m)).count();
            if omit_unit(resume, coherent, members.len(), count) {
                forwarded.insert(key, parents);
            } else {
                let mut row = unit.clone();
                row["deps"] = json!(parents);
                row["next"] = json!([]);
                for parent in parents {
                    kept.get_mut(parent).ok_or("unknown compiler parent")?["next"]
                        .as_array_mut()
                        .ok_or("missing successors")?
                        .push(json!(key));
                }
                kept.insert(key.into(), row);
                forwarded.insert(key, BTreeSet::from([key]));
            }
            for &child in reverse.get(key).into_iter().flatten() {
                let n = pending.get_mut(child).ok_or("unknown dependent")?;
                *n -= 1;
                if *n == 0 {
                    queue.push_back(child)
                }
            }
        }
        if forwarded.len() != units.len() {
            return Err("compiler dependency cycle".into());
        }
        Ok(kept)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn claimed<V:PendingValue>(xs:Seq<&str>,key:Name,prior:Owned)->Result<Owned,V::Fault>
        decreases xs.len()
    {
        if xs.len()==0 {Ok(prior)}
        else if prior.contains_key(xs[0]@) {Err(V::message("duplicate compiler owner"@))}
        else {claimed::<V>(xs.drop_first(),key,prior.insert(xs[0]@,key))}
    }
    spec fn owner_map<V:PendingValue>(items:Items<V>,prior:Owned)->Result<Owned,V::Fault>
        decreases items.len()
    {
        if items.len()==0 {Ok(prior)}
        else {
            let row=items[0];
            match parsed(row.1.at("members"@)) {
                Err(e)=>Err(e),
                Ok(xs)=>match claimed::<V>(xs,row.0@,prior) {
                    Err(e)=>Err(e),
                    Ok(next)=>owner_map(items.drop_first(),next),
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        claimed::<V>(xs@,key@,old(owners).deep_view())==match out {Ok(())=>Ok(final(owners).deep_view()),Err(e)=>Err(e)},
    ))]
    fn claim_members<'a, V: PendingValue>(
        owners: &mut Owners<'a>,
        key: &'a str,
        xs: Vec<&'a str>,
    ) -> Checked<V, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(0)==xs@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),
                claimed::<V>(xs@.skip(i as int),key@,owners.deep_view())==claimed::<V>(xs@,key@,old(owners).deep_view()),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.skip(i as int)[0]==xs@[i as int]);
                assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));
            }
            if V::assign(owners, xs[i], key).is_some() {
                return Err(V::error("duplicate compiler owner"));
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        owner_map(V::ordered(remaining),Map::empty())==match out {Ok(owners)=>Ok(owners.deep_view()),Err(e)=>Err(e)},
    ))]
    fn member_owners<'a, V: Entries<'a>>(remaining: &'a V::Rows) -> Checked<V, Owners<'a>> {
        let mut owners = Owners::new();
        let mut it = V::entries(remaining);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(owners);
            vstd::assert_maps_equal!(owners.deep_view(),Map::<Name,Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant owner_map(V::remaining(&it),owners.deep_view())==owner_map(V::ordered(remaining),Map::empty()),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((key, row)) = V::next(&mut it) else {
                return Ok(owners);
            };
            let members = names(row.field("members"))?;
            claim_members::<V>(&mut owners, key.as_str(), members)?;
        }
    }

    type Needed<'a> = BTreeSet<&'a str>;

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn labels(xs:Seq<&str>)->Seq<Name> { xs.map_values(|x:&str| x@) }

    proof fn visit_decreases(all:Set<Name>,seen:Set<Name>,name:Name)
        requires all.contains(name),!seen.contains(name),
        ensures all.difference(seen.insert(name)).len()<all.difference(seen).len(),
    {
        assert(all.difference(seen).contains(name));
        vstd::assert_sets_equal!(all.difference(seen.insert(name)),all.difference(seen).remove(name));
    }

    // Receipt scopes also use this walk. Revisited nodes are skipped here;
    // dependency cycle rejection belongs to collapse.
    spec fn walk<V:PendingValue>(graph:Map<Name,V>,stack:Seq<Name>,seen:Set<Name>)->Result<Set<Name>,V::Fault>
        decreases graph.dom().difference(seen).len(),stack.len()
        via walk_terminates::<V>
    {
        if stack.len()==0 {Ok(seen)}
        else {
            let key=stack.last();
            let rest=stack.drop_last();
            if seen.contains(key) {walk(graph,rest,seen)}
            else if !graph.contains_key(key) {Err(V::message("unknown compiler prerequisite"@))}
            else {
                match parsed(graph[key].at("deps"@)) {
                    Err(e)=>Err(e),
                    Ok(deps)=>walk(graph,rest+labels(deps),seen.insert(key)),
                }
            }
        }
    }

    #[via_fn]
    proof fn walk_terminates<V:PendingValue>(graph:Map<Name,V>,stack:Seq<Name>,seen:Set<Name>) {
        if stack.len()>0 && !seen.contains(stack.last()) && graph.contains_key(stack.last()) {
            visit_decreases(graph.dom(),seen,stack.last());
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        walk(V::table(units),labels(roots@),Set::empty())==match out {Ok(needed)=>Ok(needed.deep_view()),Err(e)=>Err(e)},
    ))]
    fn ancestors<'a, V: PendingValue + 'a>(
        units: &'a V::Rows,
        roots: Vec<&'a str>,
    ) -> Checked<V, Needed<'a>> {
        let mut stack = roots;
        let mut needed = Needed::new();
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(needed.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant walk(V::table(units),labels(stack@),needed.deep_view())==walk(V::table(units),labels(roots@),Set::empty()),
            decreases V::table(units).dom().difference(needed.deep_view()).len(),stack.len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Set<Name>, Seq<&str>)> =
                verus_exec_expr!(Ghost((needed.deep_view(),stack@)));
            let Some(unit) = stack.pop() else {
                return Ok(needed);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(labels(before@.1).last()==unit@);
                vstd::assert_seqs_equal!(labels(before@.1).drop_last(),labels(stack@));
            }
            if V::visit(&mut needed, unit) {
                let Some(row) = V::row(units, unit) else {
                    return Err(V::error("unknown compiler prerequisite"));
                };
                #[cfg(verus_keep_ghost)]
                proof! {visit_decreases(V::table(units).dom(),before@.0,unit@);}
                let mut deps = names(row.field("deps"))?;
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(labels(stack@+deps@),labels(stack@)+labels(deps@));}
                stack.append(&mut deps);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_sets_equal!(before@.0,needed.deep_view());}
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Roots=(bool,Seq<Name>);

    spec fn mapped(xs:Seq<&str>,owners:Owned,stack:Seq<Name>)->Seq<Name>
        decreases xs.len()
    {
        if xs.len()==0 {stack}
        else {
            let name=xs[0]@;
            let next=if owners.contains_key(name) {stack.push(owners[name])} else {stack};
            mapped(xs.drop_first(),owners,next)
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        labels(final(stack)@)==mapped(xs@,owners.deep_view(),labels(old(stack)@)),
    ))]
    fn push_members<'a, V: PendingValue>(
        stack: &mut Vec<&'a str>,
        owners: &Owners<'a>,
        xs: Vec<&str>,
    ) {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(0)==xs@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),
                mapped(xs@.skip(i as int),owners.deep_view(),labels(stack@))==mapped(xs@,owners.deep_view(),labels(old(stack)@)),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.skip(i as int)[0]==xs@[i as int]);
                assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));
            }
            if let Some(key) = V::owner(owners, xs[i]) {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(labels(stack@.push(key)),labels(stack@).push(key@));}
                stack.push(key);
            }
            i += 1;
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn cold_children<V:PendingValue>(plan:&V,owners:Owned,complete:Map<Name,V>,children:Seq<&str>,state:Roots)->Result<Roots,V::Fault>
        decreases children.len()
    {
        if children.len()==0 {Ok(state)}
        else {
            let child=children[0]@;
            if complete.contains_key(child) {
                cold_children(plan,owners,complete,children.drop_first(),state)
            } else {
                match parsed(plan.at("shards"@).at(child).at("members"@)) {
                    Err(e)=>Err(e),
                    Ok(xs)=>cold_children(plan,owners,complete,children.drop_first(),(true,mapped(xs,owners,state.1))),
                }
            }
        }
    }

    spec fn expanded<'a,V:PendingValue+'a>(splits:&'a BTreeMap<String,V>,group:&'a str)->Result<Seq<&'a str>,V::Fault> {
        match V::split_at(splits,group@) {
            None=>Ok(seq![group]),
            Some(split)=>match split.as_rows() {
                None=>Err(V::message("expected compiler map"@)),
                Some(r)=>Ok(V::keys(r)),
            }
        }
    }

    spec fn cold_groups<V:PendingValue>(plan:&V,owners:Owned,complete:Map<Name,V>,splits:&BTreeMap<String,V>,groups:Seq<&str>,state:Roots)->Result<Roots,V::Fault>
        decreases groups.len()
    {
        if groups.len()==0 {Ok(state)}
        else {
            match expanded(splits,groups[0]) {
                Err(e)=>Err(e),
                Ok(xs)=>match cold_children(plan,owners,complete,xs,state) {
                    Err(e)=>Err(e),
                    Ok(next)=>cold_groups(plan,owners,complete,splits,groups.drop_first(),next),
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        cold_children(plan,owners.deep_view(),V::table(complete),children@,(pending,labels(old(stack)@)))==
            match out {Ok(more)=>Ok((more,labels(final(stack)@))),Err(e)=>Err(e)},
    ))]
    fn group_roots<'a, V: PendingValue>(
        plan: &V,
        owners: &Owners<'a>,
        complete: &V::Rows,
        children: Vec<&str>,
        pending: bool,
        stack: &mut Vec<&'a str>,
    ) -> Checked<V, bool> {
        // A lane needs work iff some group has a missing child. Count per
        // group, including children whose members all came from seeds.
        let mut missing = 0;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(children@.skip(0)==children@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant missing<=i<=children.len(),
                cold_children(plan,owners.deep_view(),V::table(complete),children@.skip(i as int),(pending||missing>0,labels(stack@)))==
                    cold_children(plan,owners.deep_view(),V::table(complete),children@,(pending,labels(old(stack)@))),
            decreases children.len()-i,
        ))]
        while i < children.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(children@.skip(i as int)[0]==children@[i as int]);
                assert(children@.skip(i as int).drop_first()==children@.skip(i+1));
            }
            let child = children[i];
            if !V::has(complete, child) {
                missing += 1;
                let members = names(plan.field("shards").field(child).field("members"))?;
                push_members::<V>(stack, owners, members);
            }
            i += 1;
        }
        Ok(pending || pending_lane(missing))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        cold_groups(plan,owners.deep_view(),V::table(complete),splits,groups@,(false,Seq::empty()))==
            match out {Ok((pending,stack))=>Ok((pending,labels(stack@))),Err(e)=>Err(e)},
    ))]
    fn lane_roots<'a, V: PendingValue>(
        plan: &V,
        owners: &Owners<'a>,
        complete: &V::Rows,
        splits: &BTreeMap<String, V>,
        groups: Vec<&str>,
    ) -> Checked<V, (bool, Vec<&'a str>)> {
        let mut stack = Vec::new();
        let mut pending = false;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(groups@.skip(0)==groups@);
            vstd::assert_seqs_equal!(labels(stack@),Seq::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),
                cold_groups(plan,owners.deep_view(),V::table(complete),splits,groups@.skip(i as int),(pending,labels(stack@)))==
                    cold_groups(plan,owners.deep_view(),V::table(complete),splits,groups@,(false,Seq::empty())),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(groups@.skip(i as int)[0]==groups@[i as int]);
                assert(groups@.skip(i as int).drop_first()==groups@.skip(i+1));
            }
            let group = groups[i];
            let children = match V::split(splits, group) {
                Some(split) => V::key_names(rows(split)?),
                None => {
                    let mut one = Vec::with_capacity(1);
                    one.push(group);
                    #[cfg(verus_keep_ghost)]
                    proof! {vstd::assert_seqs_equal!(one@,seq![group]);}
                    one
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {assert(expanded(splits,group)==Ok(children@));}
            pending = group_roots(plan, owners, complete, children, pending, &mut stack)?;
            i += 1;
        }
        Ok((pending, stack))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn lane_work<V:PendingValue>(plan:&V,lane:&V,owners:Owned,graph:Map<Name,V>,splits:&BTreeMap<String,V>,complete:Map<Name,V>)->Result<Option<Set<Name>>,V::Fault> {
        match parsed(lane) {
            Err(e)=>Err(e),
            Ok(groups)=>match cold_groups(plan,owners,complete,splits,groups,(false,Seq::empty())) {
                Err(e)=>Err(e),
                Ok((false,_))=>Ok(None),
                Ok((true,roots))=>match walk(graph,roots,Set::empty()) {
                    Err(e)=>Err(e),
                    Ok(needed)=>Ok(Some(needed)),
                }
            }
        }
    }

    // Preserve physical lane indices. A pending lane with no cold owner
    // still contributes its decimal key and an empty dependency list.
    spec fn scheduled_lanes<V:PendingValue>(
        plan:&V,owners:Owned,graph:Map<Name,V>,splits:&BTreeMap<String,V>,complete:Map<Name,V>,
        lanes:Seq<V>,i:nat,indices:Seq<usize>,units:Set<Name>,lane_units:Map<Name,V>,
    )->Result<V,V::Fault>
        decreases lanes.len()-i
    {
        if i>=lanes.len() {Ok(V::encoded(indices,units,lane_units))}
        else {
            match lane_work(plan,&lanes[i as int],owners,graph,splits,complete) {
                Err(e)=>Err(e),
                Ok(None)=>scheduled_lanes(plan,owners,graph,splits,complete,lanes,i+1,indices,units,lane_units),
                Ok(Some(needed))=>scheduled_lanes(plan,owners,graph,splits,complete,lanes,i+1,indices.push(i as usize),
                    units.union(needed),lane_units.insert(V::decimal_key(i as usize),V::ordered_set(needed))),
            }
        }
    }

    spec fn scheduled<'a,V:Entries<'a>>(plan:&V,remaining:&'a V::Rows,splits:&BTreeMap<String,V>,complete:&V::Rows)->Result<V,V::Fault> {
        match owner_map(V::ordered(remaining),Map::empty()) {
            Err(e)=>Err(e),
            Ok(owners)=>match plan.at("lanes"@).as_list() {
                None=>Err(V::message("missing lanes"@)),
                Some(lanes)=>scheduled_lanes(plan,owners,V::table(remaining),splits,V::table(complete),lanes@,0,Seq::empty(),Set::empty(),Map::empty()),
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==scheduled::<V>(plan,remaining,splits,complete),
    ))]
    fn schedule<'a, V: Entries<'a>>(
        plan: &V,
        remaining: &'a V::Rows,
        splits: &BTreeMap<String, V>,
        complete: &V::Rows,
    ) -> Checked<V, V> {
        let owners = member_owners::<V>(remaining)?;
        let mut lanes = Vec::new();
        let mut units = Needed::new();
        let mut lane_units = V::new_map();
        let Some(physical) = plan.field("lanes").list() else {
            return Err(V::error("missing lanes"));
        };
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(units.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=physical.len(),
                scheduled_lanes(plan,owners.deep_view(),V::table(remaining),splits,V::table(complete),
                    physical@,i as nat,lanes@,units.deep_view(),V::table(&lane_units))==scheduled::<V>(plan,remaining,splits,complete),
            decreases physical.len()-i,
        ))]
        while i < physical.len() {
            let (pending, stack) =
                lane_roots(plan, &owners, complete, splits, names(&physical[i])?)?;
            if pending {
                let needed = ancestors::<V>(remaining, stack)?;
                lanes.push(i);
                V::put(&mut lane_units, V::decimal(i), V::unit_list(&needed));
                V::merge(&mut units, needed);
            }
            i += 1;
        }
        Ok(V::pending_json(lanes, units, lane_units))
    }

    #[cfg(not(verus_keep_ghost))]
    fn lane_layout(args: &[OsString], run: bool) -> Result<Value> {
        let [path, lane, receipts] = args else {
            return Err("usage: compiler-lane-layout PLAN LANE RECEIPTS".into());
        };
        let (source, mut plan) = checked_compiler_plan(path)?;
        let lane = lane
            .to_str()
            .ok_or("invalid compiler lane")?
            .parse::<usize>()?;
        let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
        let groups = names(lanes.get(lane).ok_or("unknown compiler lane")?)?;
        let mut scoped = Rows::new();
        for group in &groups {
            let row = plan["shards"].get(*group).ok_or("unknown assigned shard")?;
            scoped.insert(group.to_string(), row.clone());
        }
        if !assigned_lane(lane, lanes.len(), groups.len(), scoped.len()) {
            return Err("invalid compiler lane".into());
        }
        let groups: Vec<String> = groups.into_iter().map(str::to_owned).collect();
        let checked = crate::compiler_receipts::runtime::checked(
            &plan,
            &serde_json::from_slice(&std::fs::read(receipts)?)?,
        )?;
        let coherent = plan["compiler_dag"]["coherent"] == true;
        let mut selected = Selected::new();
        if coherent {
            for (key, row) in rows(&checked)? {
                let id = row.get("cache_id").map(text).transpose()?.unwrap_or(key);
                selected.insert(
                    key.clone(),
                    (id.to_owned(), text(&row["sha256"])?.to_owned()),
                );
            }
        }
        let all = std::mem::replace(&mut plan["shards"], Value::Object(scoped));
        let (splits, complete) = recover(&mut plan, coherent.then_some(&selected))?;
        let mut assigned = Vec::new();
        for group in &groups {
            if let Some(split) = splits.get(group) {
                assigned.extend(rows(split)?.keys());
            } else {
                assigned.push(group);
            }
        }
        let mut pending = Vec::new();
        for &name in &assigned {
            let done = complete.contains_key(name);
            if needs_assembly(
                done,
                coherent,
                plan["shards"][name].get("assembly").is_some(),
            ) {
                pending.push(name);
            } else if !done {
                return Err(format!("missing receipts for compiler shard {name}").into());
            }
        }
        verify_checkout(&source)?;
        if run {
            let mut seen = BTreeSet::new();
            let mut unique = true;
            for entry in plan["lanes"].as_array().ok_or("missing compiler lanes")? {
                for group in names(entry)? {
                    unique &= seen.insert(group);
                }
            }
            if !worker_layout(
                coherent,
                unique,
                assigned.len(),
                complete.len(),
                pending.len(),
            ) {
                return Err("invalid coherent compiler lane".into());
            }
            let mut saved = 0;
            if !pending.is_empty() {
                crate::module_publication::runtime::check_compiler_worker()?;
                let scoped = std::mem::replace(&mut plan["shards"], all);
                // Recovery already expanded the selected targets. Keep other lanes reserved.
                let remaining = plan["shards"].as_object_mut().ok_or("missing shards")?;
                for group in &groups {
                    remaining.remove(group);
                }
                for (group, row) in rows(&scoped)? {
                    if remaining.insert(group.clone(), row.clone()).is_some() {
                        return Err("recovered shard collides with another lane".into());
                    }
                }
                plan["lanes"][lane] = json!(assigned);
                let mut inputs = crate::compiler_receipts::runtime::restore_inputs(
                    &plan,
                    &json!([]),
                    checked.clone(),
                )?;
                let dag = &plan["compiler_dag"];
                let modules = crate::compiler_workers::runtime::checked_modules(dag)?;
                let archive = crate::module_promotion::runtime::ArchivePlan {
                    source: source.clone(),
                    dag: dag.clone(),
                    rows: inputs["rows"].take(),
                    owners: inputs["owners"].take(),
                    fallbacks: inputs["fallbacks"].take(),
                };
                let mut installed = Vec::new();
                for group in pending {
                    let members: Vec<String> =
                        serde_json::from_value(plan["shards"][group]["members"].clone())?;
                    if !crate::assigned_units::runtime::install(
                        &archive,
                        &modules,
                        &mut installed,
                        &members,
                        false,
                        false,
                    )? {
                        return Err("missing compiler shard input".into());
                    }
                    let published = crate::module_promotion::runtime::publish_group(
                        &plan, &checked, &modules, group, &args[1],
                    )?;
                    saved += rows(&published)?.len();
                }
            }
            return Ok(json!({"compiled_modules":0,"saved_shards":saved}));
        }
        Ok(
            json!({"lane":lane,"assigned":assigned,"pending":pending,"shards":plan["shards"],"complete":complete,"splits":splits}),
        )
    }

    #[cfg(not(verus_keep_ghost))]
    fn execute(args: &[OsString]) -> Result<Value> {
        let (path, resume) = match args {
            [path] => (path, false),
            [path, option] if option == "--resume" => (path, true),
            _ => return Err("usage: compiler-pending-shards PLAN [--resume]".into()),
        };
        let (source, mut original) = checked_compiler_plan(path)?;
        let mut plan = original.clone();
        let coherent = plan["compiler_dag"]["coherent"] == true;
        let mut receipts = None;
        let selected = if coherent {
            let entries = unit_entries(&plan)?;
            let mut parts = Vec::new();
            let selected = coherent_units(&mut plan, &entries, &mut parts)?;
            if resume {
                receipts = Some(complete_rows(&plan, &selected, &entries, &parts)?);
            }
            Some(selected)
        } else {
            None
        };
        let (splits, complete) = recover(&mut plan, selected.as_ref())?;
        let (archives, warm) = recovered_seeds(&plan, &complete)?;
        let empty = Rows::new();
        let units = plan["compiler_dag"]
            .get("units")
            .map(rows)
            .transpose()?
            .unwrap_or(&empty);
        let remaining = collapse(units, &warm, resume, coherent)?;
        let mut pending = schedule(&plan, &remaining, &splits, &complete)?;
        if let Some(receipts) = receipts {
            pending["receipts"] = receipts;
        }
        if resume && !coherent && original["compiler_dag"].get("seeds").is_some() {
            let dag = &mut original["compiler_dag"];
            dag["units"] = Value::Object(remaining);
            for (field, entries) in [("rows", archives), ("owners", warm)] {
                dag["seeds"][field]
                    .as_object_mut()
                    .ok_or("invalid compiler seeds")?
                    .extend(entries);
            }
        }
        verify_checkout(&source)?;
        if resume {
            Ok(json!({"pending":pending,"resume_plan":original}))
        } else {
            Ok(pending)
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString]) -> ExitCode {
        write_result(execute(args))
    }

    #[cfg(not(verus_keep_ghost))]
    fn check_schedule(input: &Value) -> Result<()> {
        let (units, receipts) = checked_results(input)?;
        let pending = &input["pending"];
        let mut keys = BTreeSet::new();
        for key in names(&pending["units"])? {
            if !pending_key(key.as_bytes(), units.contains_key(key), keys.insert(key)) {
                return Err("unknown or duplicate pending compiler unit".into());
            }
        }
        let count = input["lane_count"]
            .as_u64()
            .ok_or("invalid physical lane count")?;
        let lane_units = rows(&pending["lane_units"])?;
        let lanes = pending["lanes"]
            .as_array()
            .ok_or("expected pending lanes")?;
        // Check canonical decimal keys before using cardinality to exclude extra rows.
        let mut seen = BTreeSet::new();
        for lane in lanes {
            let index = lane.as_u64().ok_or("invalid physical lane")?;
            if !physical_lane(
                index,
                count,
                seen.insert(index),
                lane_units.contains_key(&index.to_string()),
            ) {
                return Err("unknown, duplicate or unmapped pending physical lane".into());
            }
        }
        if lanes.len() != lane_units.len() {
            return Err("missing or unexpected physical lane dependency list".into());
        }
        for deps in keys
            .iter()
            .map(|&key| &units[key]["deps"])
            .chain(lane_units.values())
        {
            let mut distinct = BTreeSet::new();
            for dep in names(deps)? {
                if !covered_dependency(
                    distinct.insert(dep),
                    keys.contains(dep),
                    receipts.contains_key(dep),
                ) {
                    return Err("physical plan omits a compiler prerequisite".into());
                }
            }
        }
        Ok(())
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn schedule_command(path: &OsString) -> ExitCode {
        let check = || check_schedule(&serde_json::from_slice(&std::fs::read(path)?)?);
        match check() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    fn receipt_scopes(input: &Value) -> Result<Value> {
        let units = rows(&input["units"])?;
        let receipts = names(&input["received"])?;
        let received: BTreeSet<_> = receipts.iter().copied().collect();
        let groups = input["groups"]
            .as_array()
            .ok_or("missing compiler groups")?;
        if !scope_request(groups.len(), receipts.len(), received.len()) {
            return Err("invalid compiler scope request".into());
        }
        let mut owners = None;
        let mut scopes = Vec::new();
        for group in groups {
            let [phase, values] = group.as_array().ok_or("invalid compiler group")?.as_slice()
            else {
                return Err("expected phase and assignment".into());
            };
            let assignment = values.as_array().ok_or("missing assignment")?;
            let mut roots = Vec::new();
            let mut distinct = BTreeSet::new();
            for value in assignment {
                if phase == "units" {
                    let key = text(value)?;
                    distinct.insert(key.to_owned());
                    roots.push(key);
                } else if phase == "shards" {
                    let lane = usize::try_from(value.as_u64().ok_or("invalid compiler lane")?)?;
                    distinct.insert(lane.to_string());
                    if owners.is_none() {
                        owners = Some(member_owners::<Value>(units)?);
                    }
                    let by_name = owners.as_ref().ok_or("missing compiler owners")?;
                    // Include assembled pieces: their receipts identify physical splits on retry.
                    for shard in names(&input["lanes"][lane])? {
                        for name in names(&input["shards"][shard]["members"])? {
                            if let Some(&key) = by_name.get(name) {
                                roots.push(key);
                            }
                        }
                    }
                }
            }
            if !valid_scope(
                assignment.len(),
                distinct.len(),
                phase == "units",
                phase == "shards",
            ) {
                return Err("invalid receipt assignment".into());
            }
            let needed = ancestors::<Value>(units, roots)?;
            scopes.push(needed.intersection(&received).copied().collect::<Vec<_>>());
        }
        Ok(json!(scopes))
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn scope_command(path: &OsString) -> ExitCode {
        let select = || receipt_scopes(&serde_json::from_slice(&std::fs::read(path)?)?);
        write_result(select())
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn lane_command(args: &[OsString]) -> ExitCode {
        write_result(lane_layout(args, false))
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn worker_command(args: &[OsString]) -> ExitCode {
        write_result(lane_layout(args, true))
    }

    #[cfg(not(verus_keep_ghost))]
    fn batch(args: &[OsString]) -> Result<Value> {
        #[cfg(not(verus_keep_ghost))]
        use crate::module_promotion::runtime::Scratch;
        use std::{fs, path::Path, process::Command};
        let [path, assignment, receipts, result] = args else {
            return Err("usage: run-compiler-shard-batch PLAN ASSIGNMENT RECEIPTS RESULT".into());
        };
        let (source, plan) = checked_compiler_plan(path)?;
        let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
        let requested: Vec<usize> = serde_json::from_slice(&fs::read(assignment)?)?;
        let unique: BTreeSet<_> = requested.iter().copied().collect();
        if !assigned_batch(
            requested.len(),
            unique.len(),
            unique.last().copied().unwrap_or(0),
            lanes.len(),
        ) {
            return Err("invalid assigned compiler batch".into());
        }
        let coherent = match plan["compiler_dag"].get("coherent") {
            Some(Value::Bool(value)) => *value,
            None => false,
            _ => return Err("invalid compiler assembly mode".into()),
        };
        let script = "tools/scripts/worktree/lean_module_cache.py";
        if !coherent {
            let pin = "Meta/tools-release.json";
            let stamp = "tools/.release-sha256";
            for folder in ["Meta", "tools", "tools/scripts", "tools/scripts/worktree"] {
                if !fs::symlink_metadata(folder)?.is_dir() {
                    return Err("invalid historical compiler directory".into());
                }
            }
            for file in [pin, stamp, script] {
                if !fs::symlink_metadata(file)?.is_file() {
                    return Err("invalid historical compiler input".into());
                }
            }
            let manifest: Value = serde_json::from_slice(&fs::read(pin)?)?;
            let digest = text(&manifest["sha256"])?;
            let valid = digest.len() == 64
                && digest
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
            if !historical_worker(coherent, valid, fs::read_to_string(stamp)?.trim() == digest) {
                return Err("unmatched historical compiler worker".into());
            }
        }
        let result = std::path::absolute(result)?;
        if result.try_exists()? {
            return Err("compiler batch receipt already exists".into());
        }
        let scratch = Scratch::named(result.parent().ok_or("missing receipt parent")?, "batch")?;
        let mut completed = Vec::new();
        for lane in &requested {
            if coherent {
                lane_layout(
                    &[path.clone(), lane.to_string().into(), receipts.clone()],
                    true,
                )?;
            } else {
                let directory = Path::new(path)
                    .parent()
                    .ok_or("missing compiler plan parent")?;
                let status = Command::new("python3")
                    .args(["-B", script, "worker", "--plan"])
                    .arg(path)
                    .arg("--lane")
                    .arg(lane.to_string())
                    .arg("--receipts")
                    .arg(receipts)
                    .arg("--output")
                    .arg(directory.join(format!("compiler-shards-{lane}")))
                    .status()?;
                if !status.success() {
                    return Err("historical compiler worker failed".into());
                }
            }
            completed.push(*lane);
        }
        verify_checkout(&source)?;
        if !complete_batch(requested.len(), completed.len()) {
            return Err("incomplete compiler batch".into());
        }
        let receipt = json!({"lanes":completed});
        let temporary = scratch.0.join("result.json");
        fs::write(&temporary, serde_json::to_vec(&receipt)?)?;
        fs::hard_link(temporary, result)?;
        Ok(receipt)
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn batch_command(args: &[OsString]) -> ExitCode {
        write_result(batch(args))
    }

    #[cfg(not(verus_keep_ghost))]
    fn write_result(result: Result<Value>) -> ExitCode {
        match result.and_then(|data| {
            Ok(std::io::stdout()
                .lock()
                .write_all(&serde_json::to_vec(&data)?)?)
        }) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn pending_lanes_retain_their_index_across_empty_splits_and_completed_groups() {
            let dag = json!({"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]}});
            let splits = Splits::from([
                ("split".into(), json!({"done":{},"right":{}})),
                ("empty".into(), json!({})),
            ]);
            let done = json!({"done":{}});
            let shards = json!({"right":{"members":["B"]},"only":{"members":["Seed"]}});
            let plan = json!({"lanes":[["split","done"],["empty"],["done"],[],[],[],[],[],[],[],["only","empty"]],"shards":shards});
            assert_eq!(
                schedule(&plan, rows(&dag).unwrap(), &splits, rows(&done).unwrap()).unwrap(),
                json!({"lanes":[0,10],"units":["a","b"],"lane_units":{"0":["a","b"],"10":[]}})
            );
            let missing = json!({"lanes":[["split","missing"]],"shards":shards});
            assert_eq!(
                schedule(&missing, rows(&dag).unwrap(), &splits, rows(&done).unwrap())
                    .unwrap_err()
                    .to_string(),
                "expected compiler list"
            );
        }

        #[test]
        fn ancestry_revisits_once_and_reports_the_last_pushed_bad_root_first() {
            let dag = json!({"a":{"deps":["b","c"]},"b":{"deps":["a"]},"c":{"deps":["b"]},"bad":{"deps":false}});
            let units = rows(&dag).unwrap();
            assert_eq!(
                ancestors::<Value>(units, vec!["a", "b", "a"]).unwrap(),
                BTreeSet::from(["a", "b", "c"])
            );
            assert_eq!(
                ancestors::<Value>(units, vec!["missing", "bad"])
                    .unwrap_err()
                    .to_string(),
                "expected compiler list"
            );
            assert_eq!(
                ancestors::<Value>(units, vec!["bad", "missing"])
                    .unwrap_err()
                    .to_string(),
                "unknown compiler prerequisite"
            );
            assert!(ancestors::<Value>(units, vec![]).unwrap().is_empty());
        }

        #[test]
        fn duplicate_members_precede_bad_lanes_and_complete_children_do_not_require_members() {
            let dag = json!({"a":{"members":["A","A"],"deps":[]}});
            let splits = Splits::from([("g".into(), json!({"x":{},"y":{}}))]);
            let empty = Rows::new();
            let done = json!({"x":{},"y":{}});
            let plan = json!({"lanes":[["g"]],"shards":{"x":{},"y":{"members":["Seed"]}}});
            assert_eq!(
                schedule(&Value::Null, rows(&dag).unwrap(), &splits, &empty)
                    .unwrap_err()
                    .to_string(),
                "duplicate compiler owner"
            );
            assert_eq!(
                schedule(&plan, &empty, &splits, rows(&done).unwrap()).unwrap(),
                json!({"lanes":[],"units":[],"lane_units":{}})
            );
            assert_eq!(
                schedule(&plan, &empty, &splits, &empty)
                    .unwrap_err()
                    .to_string(),
                "expected compiler list"
            );
            let partial = json!({"x":{}});
            assert_eq!(
                schedule(&plan, &empty, &splits, rows(&partial).unwrap()).unwrap(),
                json!({"lanes":[0],"units":[],"lane_units":{"0":[]}})
            );
            assert_eq!(
                schedule(
                    &plan,
                    &empty,
                    &Splits::from([("g".into(), Value::Null)]),
                    &empty
                )
                .unwrap_err()
                .to_string(),
                "expected compiler map"
            );
        }

        #[test]
        fn seeds_check_shard_first_and_skip_only_changed_compiler_inputs() {
            let mut plan = json!({"targets":{"A":{"shard":"x","key":"a"},"B":{"shard":"x","key":"b","compiler_input":"old"},
                "C":{"shard":"y","key":"c","compiler_input":"c"}}});
            let complete = json!({"x":{"version":"v","asset":"part","members":["A","B"]},
                "y":{"version":"v","asset":"part","members":["C"]}});
            let (archives, owners) = recovered_seeds(&plan, rows(&complete).unwrap()).unwrap();
            assert_eq!(json!(archives), json!({"v/part":complete["x"]}));
            assert_eq!(json!(owners), json!({"A":"v/part","C":"v/part"}));
            plan["targets"]["B"]["shard"] = json!("y");
            assert_eq!(
                recovered_seeds(&plan, rows(&complete).unwrap())
                    .unwrap_err()
                    .to_string(),
                "invalid compiler shard assignment"
            );
            for (bad, reason) in [
                (
                    json!({"x":{"version":null,"members":[false]}}),
                    "expected compiler name",
                ),
                (
                    json!({"x":{"version":"v","asset":"a","members":null}}),
                    "expected compiler list",
                ),
                (
                    json!({"x":{"version":"v","asset":"a","members":["B",1]}}),
                    "expected compiler name",
                ),
            ] {
                assert_eq!(
                    recovered_seeds(&plan, rows(&bad).unwrap())
                        .unwrap_err()
                        .to_string(),
                    reason
                );
            }
        }

        #[test]
        fn owner_map_keeps_borrowed_keys_and_stops_on_the_first_bad_row() {
            let units = json!({"b":{"members":["B","C"]},"a":{"members":["A"]},"z":{"members":[]}});
            assert_eq!(
                member_owners::<Value>(rows(&units).unwrap()).unwrap(),
                BTreeMap::from([("A", "a"), ("B", "b"), ("C", "b")])
            );
            for (bad, expected) in [
                (
                    json!({"a":{"members":["A","A"]}}),
                    "duplicate compiler owner",
                ),
                (
                    json!({"a":{"members":["A"]},"b":{"members":["A"]}}),
                    "duplicate compiler owner",
                ),
                (
                    json!({"a":{"members":["A","A",false]}}),
                    "expected compiler name",
                ),
                (
                    json!({"a":{"members":["A","A"]},"b":{"members":false}}),
                    "duplicate compiler owner",
                ),
                (json!({"a":{}}), "expected compiler list"),
            ] {
                assert_eq!(
                    member_owners::<Value>(rows(&bad).unwrap())
                        .unwrap_err()
                        .to_string(),
                    expected
                );
            }
            assert_eq!(
                rows(&json!([])).unwrap_err().to_string(),
                "expected compiler map"
            );
        }

        #[test]
        fn resumed_lanes_skip_completed_children_and_keep_every_cold_parent() {
            let dag = json!({"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]},"c":{"members":["C"],"deps":["b"]}});
            let plan = json!({"lanes":[["done"],["parent"],["late"]],"shards":{
                "left":{"members":["A"]},"right":{"members":["B","Seed"]},"late":{"members":["C"]}
            }});
            let splits = Splits::from([("parent".into(), json!({"left":{},"right":{}}))]);
            let done = json!({"done":{},"left":{}});
            let warm = json!({"B":"v/b"});
            for (resume, coherent, omitted) in [
                (false, false, false),
                (true, false, true),
                (true, true, false),
            ] {
                let remaining =
                    collapse(rows(&dag).unwrap(), rows(&warm).unwrap(), resume, coherent).unwrap();
                assert_eq!(!remaining.contains_key("b"), omitted);
                let out = schedule(&plan, &remaining, &splits, rows(&done).unwrap()).unwrap();
                if omitted {
                    assert_eq!(
                        out,
                        json!({"lanes":[1,2],"units":["a","c"],"lane_units":{"1":[],"2":["a","c"]}})
                    );
                } else {
                    assert_eq!(
                        out,
                        json!({"lanes":[1,2],"units":["a","b","c"],"lane_units":{"1":["a","b"],"2":["a","b","c"]}})
                    );
                }
            }
        }
    }
}
