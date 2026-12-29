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
    use vstd::{assert_sets_equal_internal, map::assert_maps_equal_internal};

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
        fn put(rows:&mut Self::Rows,key:&str,value:Self) -> (r: ())
            ensures Self::table(final(rows))==Self::table(old(rows)).insert(key@,value);
        fn or_insert(rows:&mut Self::Rows,key:&String,row:&Self) -> (r: ())
            ensures Self::table(final(rows))==if Self::table(old(rows)).contains_key(key@){Self::table(old(rows))}else{Self::table(old(rows)).insert(key@,*row)};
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
        fn put(rows: &mut Self::Rows, key: &str, value: Self) -> ();
        fn or_insert(rows: &mut Self::Rows, key: &String, row: &Self) -> ();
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
        // verus-boundary fb9adfcad693e4473fe98f2b160ded7b26a79ce9293ec5abed2e6842d58aef49 Store one supplied value under its owned String key in the serde_json object.
        fn put(rows: &mut Self::Rows, key: &str, value: Self) -> () {
            rows.insert(key.into(), value);
        }
        // verus-boundary 672e4065dab1c8b8008cf4ffc42aeeb1b840fe632dec52c22d922560a2742ab3 Use serde_json entry.or_insert_with to retain the first archive row under each address.
        fn or_insert(rows: &mut Self::Rows, key: &String, row: &Self) -> () {
            rows.entry(key.clone()).or_insert_with(|| row.clone());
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
                V::put(owners, name, V::address(key));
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

    #[cfg(not(verus_keep_ghost))]
    fn ancestors<'a>(units: &'a Rows, mut stack: Vec<&'a str>) -> Result<BTreeSet<&'a str>> {
        let mut needed = BTreeSet::new();
        while let Some(unit) = stack.pop() {
            if needed.insert(unit) {
                let row = units.get(unit).ok_or("unknown compiler prerequisite")?;
                stack.extend(names(&row["deps"])?);
            }
        }
        Ok(needed)
    }

    #[cfg(not(verus_keep_ghost))]
    fn schedule(plan: &Value, remaining: &Rows, splits: &Splits, complete: &Rows) -> Result<Value> {
        let owners = member_owners::<Value>(remaining)?;
        let mut lanes = Vec::new();
        let mut units = BTreeSet::new();
        let mut lane_units = Rows::new();
        for (i, lane) in plan["lanes"]
            .as_array()
            .ok_or("missing lanes")?
            .iter()
            .enumerate()
        {
            let mut stack = Vec::new();
            let mut missing = 0;
            for group in names(lane)? {
                let children = match splits.get(group) {
                    Some(split) => rows(split)?.keys().map(String::as_str).collect(),
                    None => vec![group],
                };
                for child in children {
                    if complete.contains_key(child) {
                        continue;
                    }
                    missing += 1;
                    for name in names(&plan["shards"][child]["members"])? {
                        if let Some(&key) = owners.get(name) {
                            stack.push(key)
                        }
                    }
                }
            }
            if pending_lane(missing) {
                let needed = ancestors(remaining, stack)?;
                lanes.push(i);
                lane_units.insert(i.to_string(), json!(needed));
                units.extend(needed);
            }
        }
        Ok(json!({"lanes":lanes,"units":units,"lane_units":lane_units}))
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
            let needed = ancestors(units, roots)?;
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
