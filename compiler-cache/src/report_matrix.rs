//! Report publication from explicit or live release observations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (1 <= workers && workers <= 256)
))]
fn matrix_limit(workers: u64) -> bool {
    workers > 0 && workers <= 256
}

#[cfg_attr(verus_keep_ghost, verus_spec(reuse => ensures
    reuse == (matches && (confirmed || partial))
))]
fn reusable(matches: bool, confirmed: bool, partial: bool) -> bool {
    matches && (confirmed || partial)
}

#[cfg_attr(verus_keep_ghost, verus_spec(emit => ensures
    emit == (!finished && !resumed)
))]
fn new_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}

#[cfg_attr(verus_keep_ghost, verus_spec(scan => ensures
    scan == (!finished && !checkpoint)
))]
fn historical_scan(finished: bool, checkpoint: bool) -> bool {
    !finished && !checkpoint
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_source && lanes <= 20 && lanes <= shards)
))]
fn job_plan(same_source: bool, lanes: usize, shards: usize) -> bool {
    same_source && lanes <= 20 && lanes <= shards
}

use crate::publication_policy::lowercase_hex;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait ReportValue:Sized {
    type Rows;
    spec fn lookup(rows:&Self::Rows,key:Text)->Option<&Self>;
    fn get_field(&self,key:&str)->(r:Option<&Self>) ensures r==self.item(key@);
    fn same(&self,other:&Self)->(r:bool) ensures r==self.same_json(other);
    fn find<'a>(rows:&'a Self::Rows,key:&str)->(r:Option<&'a Self>) ensures r==Self::lookup(rows,key@);
    spec fn at(&self,key:Text)->&Self;
    spec fn item(&self,key:Text)->Option<&Self>;
    spec fn same_json(&self,other:&Self)->bool;
    spec fn as_name(&self)->Option<&str>;
    spec fn as_number(&self)->Option<u64>;
    // The caller supplies staged_compiler's plan comparison for its own revision.
    spec fn fits(&self,shard:&Self,report:bool)->bool{
        self.at("members"@).same_json(shard.at("members"@))
        && self.at("fingerprint"@).same_json(shard.at("fingerprint"@))
        && (shard.item("assembly"@).is_none() || self.at("assembly"@).same_json(shard.at("assembly"@)))
        && (!report || (shard.at("key"@).as_name().is_some() && self.at("key"@).same_json(shard.at("key"@))))
    }
    fn matches(&self,shard:&Self,report:bool)->(ok:bool) ensures ok==self.fits(shard,report);
    fn field(&self,key:&str)->(v:&Self) ensures v==self.at(key@);
    fn text(&self)->(v:Option<&str>) ensures v==self.as_name();
    fn number(&self)->(v:Option<u64>) ensures v==self.as_number();
}
spec fn hex(bytes:Seq<u8>,width:nat)->bool{
    bytes.len()==width && forall|i:int|0<=i<width ==> (48<=#[trigger] bytes[i]<=57 || 97<=bytes[i]<=102)
}
spec fn accepted<V:ReportValue>(row:&V,shard:&V,confirmed:bool,partial:bool)->bool{
    row.fits(shard,true) && (confirmed || partial)
    && row.at("version"@).as_name().is_some()
    && (match row.at("bytes"@).as_number(){Some(n)=>n>0,None=>false})
    && (match row.at("sha256"@).as_name(){Some(s)=>hex(s.spec_bytes(),64),None=>false})
}
}
#[cfg(not(verus_keep_ghost))]
trait ReportValue: Sized {
    type Rows;
    fn get_field(&self, key: &str) -> Option<&Self>;
    fn same(&self, other: &Self) -> bool;
    fn find<'a>(rows: &'a Self::Rows, key: &str) -> Option<&'a Self>;
    fn matches(&self, shard: &Self, report: bool) -> bool;
    fn field(&self, key: &str) -> &Self;
    fn text(&self) -> Option<&str>;
    fn number(&self) -> Option<u64>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==accepted(row,shard,confirmed,partial)))]
fn eligible<V: ReportValue>(row: &V, shard: &V, confirmed: bool, partial: bool) -> bool {
    if !reusable(row.matches(shard, true), confirmed, partial)
        || row.field("version").text().is_none()
    {
        return false;
    }
    let Some(n) = row.field("bytes").number() else {
        return false;
    };
    if n == 0 {
        return false;
    }
    let Some(digest) = row.field("sha256").text() else {
        return false;
    };
    lowercase_hex(digest.as_bytes(), 64)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prior<'a,V:ReportValue>(resumed:bool,checkpoint:&'a V,previous:&'a V,key:Text)->&'a V{
    match checkpoint.at("partials"@).item(key) {
        Some(saved) if resumed=>saved,
        _=>previous.at(key),
    }
}
spec fn selected<'a,V:ReportValue>(shard:&V,old:&V,confirmed:&'a V::Rows,partials:&'a V::Rows,key:Text)->Option<&'a V>{
    match V::lookup(confirmed,key){
        Some(row) if accepted(row,shard,row.same_json(old),false)=>Some(row),
        _=>match V::lookup(partials,key){
            Some(row) if accepted(row,shard,false,true)=>Some(row),
            _=>None,
        }
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(row=>ensures row==prior(resumed,checkpoint,previous,key@)))]
fn original<'a, V: ReportValue>(
    resumed: bool,
    checkpoint: &'a V,
    previous: &'a V,
    key: &str,
) -> &'a V {
    let saved = if resumed {
        checkpoint.field("partials").get_field(key)
    } else {
        None
    };
    saved.unwrap_or(previous.field(key))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==selected(shard,old,confirmed,partials,key@)))]
fn choose<'a, V: ReportValue>(
    shard: &V,
    old: &V,
    confirmed: &'a V::Rows,
    partials: &'a V::Rows,
    key: &str,
) -> Option<&'a V> {
    if let Some(row) = V::find(confirmed, key) {
        if eligible(row, shard, row.same(old), false) {
            return Some(row);
        }
    }
    if let Some(row) = V::find(partials, key) {
        if eligible(row, shard, false, true) {
            return Some(row);
        }
    }
    None
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{validate_base, validate_layout};
    use crate::shard_plan::runtime::bind_report;
    use crate::staged_compiler::runtime::{fingerprint, matches_plan};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, error::Error, ffi::OsStr, fs, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        source: String,
        mathlib: String,
        mathlib_version: String,
        capacity: u64,
        workers: u64,
        compiler_index: Value,
        targets: Rows,
        #[serde(default)]
        base: Value,
        #[serde(default)]
        checkpoint: Value,
        #[serde(default)]
        confirmed: Rows,
        #[serde(default)]
        partials: Rows,
    }

    impl ReportValue for Value {
        type Rows = Rows;
        // verus-boundary 227e80fa2145bdc1f54d85751188ca713fd0a566abdb2e888920d8a5e2e470fe Preserve the difference between a missing JSON field and an explicit null.
        fn get_field(&self, key: &str) -> Option<&Self> {
            self.get(key)
        }
        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Compare complete native JSON values, including receipt metadata.
        fn same(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary 98d30b25312e02004f0585d4a2737028354e41a06335e6983d3caa1ae7701c37 Borrow the exact entry in the ordered observation table.
        fn find<'a>(rows: &'a Rows, key: &str) -> Option<&'a Self> {
            rows.get(key)
        }
        // verus-boundary efdad667ccdb5d378a813072a51c2f543c9526eac6edba74eabeb1d90b858fb2 Forward the requested mode and both JSON values to staged_compiler's plan comparison.
        fn matches(&self, shard: &Self, report: bool) -> bool {
            matches_plan(self, shard, report)
        }
        // verus-boundary ddeaaca825af0808c9423c5babaddca24d10a6b0f82bee1f2122e709cbee9dcb Index the native JSON value, retaining serde_json's null sentinel for absent fields.
        fn field(&self, key: &str) -> &Self {
            &self[key]
        }
        // verus-boundary 1f5b57213b2f67e600a05d87a866be48001338d1fa65887283ab8ac22de3f865 Borrow the native JSON string without coercing other variants.
        fn text(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary b8cbc06b3991f584466556d63d98ee588a2607fe04c254d77584c3ecea7dbd50 Read only an unsigned integer through serde_json.
        fn number(&self) -> Option<u64> {
            self.as_u64()
        }
    }

    fn compose(req: Request, live: bool) -> Result<Value> {
        let Request {
            source,
            mathlib,
            mathlib_version,
            capacity,
            workers,
            compiler_index,
            mut targets,
            base,
            checkpoint,
            mut confirmed,
            mut partials,
        } = req;
        if !matrix_limit(workers) || capacity == 0 || !lowercase_hex(source.as_bytes(), 40) {
            return Err("invalid report source or planning limits".into());
        }
        validate_base(&base, "report")?;
        let version = format!("lean-modules-{source}-report");
        let finished = base["source"] == source
            && base["targets"]
                .as_object()
                .is_some_and(|prior| prior.keys().eq(targets.keys()));
        let resumed = !checkpoint.is_null() && !finished;
        let mut inputs = Vec::new();
        for (name, row) in &targets {
            if !row["report_inputs"].is_array() || !row["key"].is_string() {
                return Err("report keys are required for every target".into());
            }
            inputs.push(json!([name, row["key"]]));
        }
        let previous = if base.is_null() {
            json!({})
        } else {
            base["shards"].clone()
        };
        let mut request = json!({"source":source,"kind":"report","mathlib":mathlib,"mathlib_version":mathlib_version,
            "compiler_index":compiler_index,"capacity":capacity,"workers":workers,"targets":targets,"previous":previous});
        if resumed {
            validate_layout(&checkpoint, &request, &version)?;
            if checkpoint.get("base_version") != Some(&base["version"]) {
                return Err("original report base not restored".into());
            }
            request["capacity"] = checkpoint["capacity"].clone();
            request["groups"] = checkpoint["groups"].clone();
        }
        let mut allocation = bind_report(request.clone())?;
        if live {
            use crate::module_promotion::runtime::{confirmed_rows, recover_rows};
            let planned = allocation["shards"]
                .as_object()
                .ok_or("missing planned shards")?;
            let mut candidates = Rows::new();
            for (name, shard) in planned {
                let old = original(resumed, &checkpoint, &previous, name);
                if matches_plan(old, shard, true) {
                    candidates.insert(name.clone(), old.clone());
                }
            }
            confirmed = confirmed_rows(&candidates, true)?;
            let mut missing = Rows::new();
            for (name, shard) in planned {
                if !confirmed
                    .get(name)
                    .is_some_and(|r| eligible(r, shard, true, false))
                {
                    missing.insert(name.clone(), shard.clone());
                }
            }
            if !missing.is_empty() {
                let recovery = json!({"schema":"lean-module-shards-v1","version":version,"kind":"report",
                    "source":source,"mathlib":mathlib,"shards":missing,"base_version":base["version"],
                    "source_only":!historical_scan(finished,resumed)});
                partials = serde_json::from_value(recover_rows(&recovery)?)?;
            }
        }
        let mut inherited = Rows::new();
        let mut groups = Rows::new();
        let mut saved = Rows::new();

        for (name, shard) in allocation["shards"]
            .as_object()
            .ok_or("missing planned shards")?
        {
            let members = &shard["members"];
            groups.insert(name.clone(), members.clone());
            for member in members.as_array().ok_or("missing members")? {
                let target = targets
                    .get_mut(member.as_str().ok_or("invalid member")?)
                    .ok_or("unknown member")?;
                target["shard"] = json!(name);
            }
            let old = original(resumed, &checkpoint, &previous, name);
            let selected = choose(shard, old, &confirmed, &partials, name);
            if let Some(row) = selected {
                inherited.insert(name.clone(), row.clone());
                if previous[name] != *row {
                    saved.insert(name.clone(), row.clone());
                }
            }
        }
        if !inherited.is_empty() {
            request["confirmed"] = json!(inherited.keys().collect::<Vec<_>>());
            allocation = bind_report(request.clone())?;
        }
        let layout = if new_layout(finished, resumed) {
            let digest = fingerprint(&json!([
                ["lean-module-shards-v1", "report"],
                mathlib,
                inputs
            ]))?;
            json!({"version":version,"kind":"report","mathlib_version":mathlib_version,"base_version":base["version"],
               "capacity":request["capacity"],"partials":saved,"groups":groups,"fingerprint":digest})
        } else {
            Value::Null
        };
        let plan = json!({"schema":"lean-module-shards-v1","source":source,"version":version,"kind":"report","mathlib":mathlib,
            "mathlib_version":mathlib_version,"base_version":base["version"],"compiler_version":allocation["compiler_version"],
            "source_only":true,"capacity":request["capacity"],"targets":targets,"shards":allocation["shards"],
            "inherited":inherited,"lanes":allocation["lanes"]});
        Ok(json!({"plan":plan,"layout":layout}))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Checkout {
        mathlib: String,
        mathlib_version: String,
        targets: Rows,
        base_version: Option<String>,
        capacity: u64,
        workers: u64,
    }
    fn observed(input: Checkout) -> Result<Value> {
        use crate::compiler_keys::runtime::checkout_reports;
        use crate::module_promotion::runtime::{baseline, publication_inputs};
        use std::process::Command;
        let Checkout {
            targets,
            base_version,
            mathlib,
            mathlib_version,
            workers,
            capacity,
        } = input;
        if !matrix_limit(workers) || capacity == 0 {
            return Err("invalid report planning limits".into());
        }
        let head = Command::new("git")
            .args(["rev-parse", "--verify", "HEAD"])
            .output()?;
        let source = std::str::from_utf8(&head.stdout)?.trim().to_owned();
        if !head.status.success() || !lowercase_hex(source.as_bytes(), 40) {
            return Err("invalid checkout HEAD".into());
        }
        let mut projected = checkout_reports(&serde_json::to_vec(&json!({"targets":targets}))?)?;
        let mut targets: Rows = serde_json::from_value(projected["targets"].take())?;
        targets.retain(|_, row| row.get("report_inputs").is_some());
        let compiler = baseline(&["compiler".into(), format!("lean-modules-{source}").into()])?
            .ok_or("missing published compiler index for checkout")?;
        let mut args = vec!["report".into()];
        let explicit = base_version.is_some();
        if let Some(version) = base_version {
            args.push(version.into())
        }
        let base = match baseline(&args)? {
            Some(bytes) => serde_json::from_slice(&bytes)?,
            None if explicit => return Err("missing requested report baseline".into()),
            None => Value::Null,
        };
        let mut recovered =
            publication_inputs(json!({"kind":"report","source":source,"mathlib":mathlib,
            "mathlib_version":mathlib_version,"capacity":capacity,"targets":targets,"base":base}))?;
        compose(
            Request {
                source,
                mathlib,
                mathlib_version,
                capacity,
                workers,
                compiler_index: serde_json::from_slice(&compiler)?,
                targets,
                base: recovered["base"].take(),
                checkpoint: recovered["layout"].take(),
                confirmed: Rows::new(),
                partials: Rows::new(),
            },
            true,
        )
    }

    pub fn observe(path: &OsStr) -> ExitCode {
        output(
            fs::read(path)
                .map_err(Into::into)
                .and_then(|data| observed(serde_json::from_slice(&data)?)),
        )
    }

    pub fn publish(path: &OsStr) -> ExitCode {
        let result = (|| -> Result<String> {
            let observed = observed(serde_json::from_slice(&fs::read(path)?)?)?;
            let plan = &observed["plan"];
            crate::module_promotion::runtime::publish_report_layout(plan, &observed["layout"])?;
            crate::staged_compiler::runtime::wire_json(plan)
        })();
        match result {
            Ok(plan) => {
                println!("{plan}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("publish report plan: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn checkout_plan() -> Result<Value> {
        use crate::module_promotion::runtime::{
            publish_report_layout, report_source, verify_checkout,
        };
        use std::{env, io::Write, path::PathBuf};
        let capacity = crate::module_publication::runtime::report_capacity()?;
        let source = report_source()?;
        let dir = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?);
        if !dir.is_absolute() || !dir.is_dir() {
            return Err("expected an absolute runner temp directory".into());
        }
        let (mathlib, mathlib_version) =
            crate::module_page::runtime::mathlib()?.ok_or("missing mathlib manifest")?;
        let targets = crate::compiler_keys::runtime::checkout_targets()?.0["targets"].take();
        let result = observed(Checkout {
            mathlib,
            mathlib_version,
            targets: serde_json::from_value(targets)?,
            base_version: None,
            capacity,
            workers: 20,
        })?;
        let plan = &result["plan"];
        let lanes = plan["lanes"]
            .as_array()
            .ok_or("missing report lanes")?
            .len();
        let shards = plan["shards"]
            .as_object()
            .ok_or("missing report shards")?
            .len();
        if !job_plan(plan["source"] == source, lanes, shards) {
            return Err("report plan differs from checkout or worker limit".into());
        }
        let bytes = crate::staged_compiler::runtime::wire_json(plan)?;
        let partial = dir.join(format!("module-plan.{}.partial", std::process::id()));
        let mut file = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&partial)?;
        let persist = (|| -> Result<()> {
            writeln!(file, "{bytes}")?;
            file.sync_all()?;
            drop(file);
            verify_checkout(&source)?;
            publish_report_layout(plan, &result["layout"])?;
            verify_checkout(&source)?;
            fs::rename(&partial, dir.join("module-plan.json"))?;
            Ok(())
        })();
        if persist.is_err() {
            let _ = fs::remove_file(&partial);
        }
        persist?;
        if let Some(output) = env::var_os("GITHUB_OUTPUT").filter(|s| !s.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)?;
            let matrix = (0..lanes).collect::<Vec<_>>();
            writeln!(
                file,
                "matrix={{\"lane\": {matrix:?}}}\nhas_work={}",
                lanes > 0
            )?;
        }
        Ok(json!({"shards":shards,"lanes":lanes}))
    }

    pub fn job() -> ExitCode {
        output(checkout_plan())
    }

    pub fn run(path: &OsStr) -> ExitCode {
        output(
            fs::read(path)
                .map_err(Into::into)
                .and_then(|data| compose(serde_json::from_slice(&data)?, false)),
        )
    }

    fn output(result: Result<Value>) -> ExitCode {
        match result {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("report publication: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn receipt() -> (Value, Value) {
            let shard = json!({"members":["A","B"],"fingerprint":"F","key":"report-key"});
            let mut row = shard.clone();
            row["version"] = json!("");
            row["bytes"] = json!(1);
            row["sha256"] = json!("b1".repeat(32));
            (row, shard)
        }
        #[test]
        fn eligibility_requires_report_identity_and_either_source_of_evidence() {
            let (mut row, mut shard) = receipt();
            for (confirmed, partial) in [(false, false), (true, false), (false, true), (true, true)]
            {
                assert_eq!(
                    eligible(&row, &shard, confirmed, partial),
                    confirmed || partial
                );
            }
            row["assembly"] = json!("old");
            assert!(eligible(&row, &shard, true, false));
            shard["assembly"] = json!("new");
            assert!(!eligible(&row, &shard, true, true));
            shard["assembly"] = json!("old");
            for (key, bad) in [
                ("members", json!(["B", "A"])),
                ("fingerprint", json!("G")),
                ("key", json!("other")),
            ] {
                let mut changed = row.clone();
                changed[key] = bad;
                assert!(!eligible(&changed, &shard, false, true), "{key}");
            }
            shard["key"] = Value::Null;
            row["key"] = Value::Null;
            assert!(!eligible(&row, &shard, true, true));
        }
        #[test]
        fn eligibility_checks_version_type_positive_integer_bytes_and_lowercase_digest() {
            let (row, shard) = receipt();
            for (field, values) in [
                ("version", vec![Value::Null, json!(0)]),
                (
                    "bytes",
                    vec![Value::Null, json!(0), json!(-1), json!(1.0), json!("1")],
                ),
                (
                    "sha256",
                    vec![
                        Value::Null,
                        json!(1),
                        json!("a".repeat(63)),
                        json!("b".repeat(65)),
                        json!("A".repeat(64)),
                        json!("g".repeat(64)),
                    ],
                ),
            ] {
                for value in values {
                    let mut bad = row.clone();
                    bad[field] = value;
                    assert!(!eligible(&bad, &shard, true, false), "{bad}");
                }
            }
            let mut largest = row;
            largest["bytes"] = json!(u64::MAX);
            assert!(eligible(&largest, &shard, false, true));
        }
        #[test]
        fn checkpoint_rows_override_previous_only_on_resume_and_even_when_null() {
            let previous = json!({"A":"base","B":"fallback","C":"prior"});
            let checkpoint = json!({"partials":{"A":"saved","C":null}});
            assert_eq!(original(false, &checkpoint, &previous, "A"), "base");
            assert_eq!(original(true, &checkpoint, &previous, "A"), "saved");
            assert_eq!(original(true, &checkpoint, &previous, "B"), "fallback");
            assert!(original(true, &checkpoint, &previous, "C").is_null());
            assert!(original(true, &checkpoint, &previous, "D").is_null());
        }
        #[test]
        fn selection_requires_the_exact_confirmed_row_before_falling_back_to_eligible_partials() {
            let (row, shard) = receipt();
            let mut replacement = row.clone();
            replacement["bytes"] = json!(2);
            let confirmed = Rows::from([("A".to_owned(), row.clone())]);
            let mut partials = Rows::from([("A".to_owned(), replacement.clone())]);
            assert_eq!(choose(&shard, &row, &confirmed, &partials, "A"), Some(&row));
            assert_eq!(
                choose(&shard, &replacement, &confirmed, &partials, "A"),
                Some(&replacement)
            );
            assert_eq!(
                choose(&shard, &Value::Null, &Rows::new(), &partials, "A"),
                Some(&replacement)
            );
            partials.get_mut("A").unwrap()["bytes"] = json!(0);
            assert!(choose(&shard, &replacement, &confirmed, &partials, "A").is_none());
            assert!(choose(&shard, &row, &confirmed, &partials, "absent").is_none());
        }
    }
}
