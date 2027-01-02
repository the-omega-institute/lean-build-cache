//! Module keys for compiler and report publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(full => ensures
    full == (custom || unknown_family)
))]
fn requires_complete(custom: bool, unknown_family: bool) -> bool {
    custom || unknown_family
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    previous == 0 ==> next.is_none(),
    previous > 0 ==> next.is_some() && next.unwrap() + 1 == previous
))]
fn satisfy(previous: usize) -> Option<usize> {
    if previous == 0 {
        None
    } else {
        Some(previous - 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    done == (expected == derived)
))]
fn closed(expected: usize, derived: usize) -> bool {
    expected == derived
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (catalog || registration || inherited)
))]
fn may_register(catalog: bool, registration: bool, inherited: bool) -> bool {
    catalog || registration || inherited
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (registers && !already_bound)
))]
fn needs_registry(registers: bool, already_bound: bool) -> bool {
    registers && !already_bound
}

#[cfg_attr(verus_keep_ghost, verus_spec(explicit => ensures
    explicit == (requested && chars > 0 && chars < 64000)
))]
fn explicit_subset(requested: bool, chars: usize) -> bool {
    requested && chars > 0 && chars < 64000
}

#[cfg_attr(verus_keep_ghost, verus_spec(fail => ensures
    fail == (!restore && (reader_failed || missing_claim))
))]
fn report_failure(restore: bool, reader_failed: bool, missing_claim: bool) -> bool {
    !restore && (reader_failed || missing_claim)
}

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (checkout && selected > 0)
))]
fn needs_workspace(checkout: bool, selected: usize) -> bool {
    checkout && selected > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (wanted || supporting)
))]
fn restore_target(wanted: bool, supporting: bool) -> bool {
    wanted || supporting
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn location<'a>(single:bool,package:&str,interface:Option<&'a str>)->Result<&'a str,&'static str>{
    if single { Ok::<&str,&str>(".") }
    else if package@ == "reg"@ { Ok("Reg") }
    else if package@ == "leanInspectorInterface"@ {
        match interface { Some(p) => Ok(p), None => Err("invalid interface directory") }
    } else if package@ == "leanInspector"@ { Ok("tools/lean-inspector") }
    else if package@ == "regInspector"@ { Ok("tools/lean-inspector-reg") }
    else { Ok(".") }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(dir=>ensures
    dir==location(single,package,interface),
    single ==> dir==Ok::<&str,&str>("."),
))]
fn package_directory<'a>(
    single: bool,
    package: &str,
    interface: Option<&'a str>,
) -> Result<&'a str, &'static str> {
    if single {
        Ok(".")
    } else if package == "reg" {
        Ok("Reg")
    } else if package == "leanInspectorInterface" {
        match interface {
            Some(p) => Ok(p),
            None => Err("invalid interface directory"),
        }
    } else if package == "leanInspector" {
        Ok("tools/lean-inspector")
    } else if package == "regInspector" {
        Ok("tools/lean-inspector-reg")
    } else {
        Ok(".")
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!root || (name is Some && name->Some_0@ == package@)),
))]
fn known_package(root: bool, name: Option<&str>, package: &str) -> bool {
    !root
        || match name {
            Some(n) => n == package,
            None => false,
        }
}

pub mod runtime {
    use crate::compiler_schedule::runtime::GraphDiagnostic;
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use crate::module_settings::{project_compiler, rows};
    #[cfg(not(verus_keep_ghost))]
    use crate::staged_compiler::runtime::fingerprint;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(not(verus_keep_ghost))]
    use std::{env, error::Error, ffi::OsString, fs, path::Path, process::ExitCode};
    #[cfg(verus_keep_ghost)]
    use vstd::string::StringSliceAdditionalSpecFns;
    #[cfg(not(verus_keep_ghost))]
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    struct Package<V> {
        config: V,
        plain: String,
        mathlib: String,
        complete: String,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum PackageRead<V:KeyData>{
        File(Name,Name,bool),
        Json(Name,Name,KeyResult<V,V>),
        Lean(Name,Name,KeyResult<V,V>),
        Toml(Name,Name,KeyResult<V,V>),
    }
    type Journal<V>=Seq<PackageRead<V>>;
    trait PackageFiles<V:KeyData>{
        spec fn root_path(dir:Name)->bool;
        fn root(dir:&str)->(r:bool) ensures r==Self::root_path(dir@);
        fn lean(&mut self,dir:&str,path:&str)->(r:KeyResult<V,V>)
            ensures final(self).journal()==old(self).journal().push(PackageRead::Lean(dir@,path@,r));
        fn toml(&mut self,dir:&str,path:&str)->(r:KeyResult<V,V>)
            ensures final(self).journal()==old(self).journal().push(PackageRead::Toml(dir@,path@,r));
        spec fn journal(&self)->Journal<V>;
        fn file(&mut self,dir:&str,path:&str)->(r:bool)
            ensures final(self).journal()==old(self).journal().push(PackageRead::File(dir@,path@,r));
        fn json(&mut self,dir:&str,path:&str)->(r:KeyResult<V,V>)
            ensures final(self).journal()==old(self).journal().push(PackageRead::Json(dir@,path@,r));
    }
    spec fn accepted_url(url:Name)->bool{
        url=="https://github.com/the-omega-institute/omegamath"@ ||
        url=="https://github.com/the-omega-institute/omegamath.git"@
    }
    spec fn is_text<V:KeyData>(v:&V,text:Name)->bool{v.as_name() matches Some(s) && s@==text}
    spec fn omega_row<V:KeyData>(v:&V)->bool{is_text(v.at("name"@),"omegamath"@)}
    spec fn lock_ok<V:KeyData>(v:&V)->bool{
        &&& is_text(v.at("type"@),"git"@)
        &&& v.at("url"@).as_name() matches Some(s) && accepted_url(s@)
        &&& v.at("subDir"@).json_null() || is_text(v.at("subDir"@),""@)
        &&& v.at("rev"@).as_name() matches Some(rev) && rev@.len()>0
    }
    spec fn allowed_field(k:Name)->bool{k=="name"@ || k=="git"@ || k=="rev"@ || k=="scope"@}
    // Only inspect fields up to the first unrecognized one, as in Iterator::all.
    struct Fields<'a>{keys:Ghost<Seq<&'a str>>}
    spec fn all_allowed(ks:Seq<Name>)->bool
        decreases ks.len()
    {
        ks.len()==0 || (allowed_field(ks[0]) && all_allowed(ks.drop_first()))
    }
    spec fn requirement_ok<V:KeyData>(v:&V)->bool{
        !omega_row(v) || (
            (v.object_keys() matches Some(ks) && all_allowed(ks))
            && match v.member("git"@){None=>true,Some(g)=>g.as_name() matches Some(s) && accepted_url(s@)}
        )
    }
    spec fn first_omega<V:KeyData>(pkgs:Seq<V>,p:&V)->bool{
        exists|i:int| 0<=i<pkgs.len() && #[trigger] pkgs[i]==*p && omega_row(p)
            && forall|j:int| 0<=j<i ==> !omega_row(#[trigger] &pkgs[j])
    }
    spec fn receipt_ok<V:KeyData>(p:&V,rs:Seq<V>,receipt:&V)->bool{
        &&& is_text(receipt.at("repository"@),"the-omega-institute/omegamath"@)
        &&& p.at("rev"@).as_name() matches Some(rev) && is_text(receipt.at("source"@),rev@)
        &&& forall|i:int| 0<=i<rs.len() ==> requirement_ok(#[trigger] &rs[i])
    }
    spec fn certified_read<V:KeyData>(p:&V,rs:Seq<V>,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,bool>)->bool{
        let file="Meta/omegamath-release.json"@;
        let marker="src/D5Checks/host_lake.py"@;
        let checked=prior.push(PackageRead::File(""@,file,true));
        let both=checked.push(PackageRead::File(""@,marker,true));
        if !lock_ok(p){end==prior && out==Ok(false)}
        else{
            (out==Ok(false) && (end==prior.push(PackageRead::File(""@,file,false)) ||
                end==checked.push(PackageRead::File(""@,marker,false)))) ||
            (out matches Err(e) && end==both.push(PackageRead::Json(""@,file,Err(e)))) ||
            (exists|receipt:V| end==#[trigger] both.push(PackageRead::Json(""@,file,Ok(receipt))) &&
                out==Ok(receipt_ok(p,rs,&receipt)))
        }
    }
    spec fn certification<V:KeyData>(ps:Seq<V>,rs:Seq<V>,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,bool>)->bool{
        ((forall|i:int| 0<=i<ps.len() ==> !omega_row(#[trigger] &ps[i])) && out==Ok(false) && prior==end)
        || exists|p:V| #[trigger] first_omega(ps,&p) && certified_read(&p,rs,prior,end,out)
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait PackageFiles<V: KeyData> {
        fn root(dir: &str) -> bool;
        fn lean(&mut self, dir: &str, path: &str) -> KeyResult<V, V>;
        fn toml(&mut self, dir: &str, path: &str) -> KeyResult<V, V>;
        fn file(&mut self, dir: &str, path: &str) -> bool;
        fn json(&mut self, dir: &str, path: &str) -> KeyResult<V, V>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl PackageFiles<Value> for Native {
        // verus-boundary 956bda43dbf05ac1deb28b3fd6892ab2f04f34524089c86b087a52b5f21dafd4 Observe native Path component equality with the checkout root, including a trailing separator.
        fn root(dir: &str) -> bool {
            Path::new(dir) == Path::new(".")
        }
        // verus-boundary 4b0ac1f10d271a5dffd977453fbb6e19d6ea0856ba5a1a9a1e90773c3a5c9769 Pass the Lake DSL file to file_sha and serialize the original single-field JSON object.
        fn lean(&mut self, dir: &str, path: &str) -> Result<Value> {
            Ok(json!({"lakefile.lean":file_sha(&Path::new(dir).join(path))?}))
        }
        // verus-boundary f6ef2b38bbe96559be6bc4df80c48f6eeb248e0a3f2685c7650ed670105d37dd Read the selected UTF-8 file, decode TOML and convert to JSON with the native codecs.
        fn toml(&mut self, dir: &str, path: &str) -> Result<Value> {
            let input: toml::Value =
                toml::from_str(&fs::read_to_string(Path::new(dir).join(path))?)?;
            Ok(serde_json::to_value(input)?)
        }
        // verus-boundary cb2a128286cb2240a51a77c3105a3d8c2e08a6c4e0fb8e57b2e0baae852bb5aa Observe Path::is_file on the supplied directory and child path without following other inputs.
        fn file(&mut self, dir: &str, path: &str) -> bool {
            Path::new(dir).join(path).is_file()
        }
        // verus-boundary 92f89d8fdc3ac5c9da30f30d154b326229aedebda134628d6fbf274603f3598a Read the requested file and decode the original serde_json value, returning the native error.
        fn json(&mut self, dir: &str, path: &str) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(
                Path::new(dir).join(path),
            )?)?)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==accepted_url(url@)))]
    fn upstream(url: &str) -> bool {
        url == "https://github.com/the-omega-institute/omegamath"
            || url == "https://github.com/the-omega-institute/omegamath.git"
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==is_text(v,s@)))]
    fn text_is<V: KeyData>(v: &V, s: &str) -> bool {
        match v.label() {
            Some(t) => t == s,
            None => false,
        }
    }

    #[cfg(not(verus_keep_ghost))]
    type Fields<'a> = serde_json::map::Keys<'a>;

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==all_allowed(V::remaining(&keys))))]
    fn valid_fields<V: KeyData>(keys: Fields<'_>) -> bool {
        let mut iter = keys;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant all_allowed(V::remaining(&keys))==all_allowed(V::remaining(&iter)),
            decreases V::remaining(&iter).len(),
        ))]
        loop {
            let Some(k) = V::next_field(&mut iter) else {
                return true;
            };
            if k != "name" && k != "git" && k != "rev" && k != "scope" {
                return false;
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(ok=>ensures ok==requirement_ok(v)))]
    fn valid_requirement<V: KeyData>(v: &V) -> bool {
        if !text_is(v.field("name"), "omegamath") {
            return true;
        }
        let Some(keys) = v.fields() else {
            return false;
        };
        if !valid_fields::<V>(keys) {
            return false;
        }
        match v.entry("git") {
            None => true,
            Some(g) => match g.label() {
                Some(url) => upstream(url),
                None => false,
            },
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        certified_read(omega,requirements@,old(io).journal(),final(io).journal(),out),
    ))]
    fn certify_lock<V: KeyData, S: PackageFiles<V>>(
        omega: &V,
        requirements: &[V],
        io: &mut S,
    ) -> KeyResult<V, bool> {
        if !text_is(omega.field("type"), "git") {
            return Ok(false);
        }
        let Some(url) = omega.field("url").label() else {
            return Ok(false);
        };
        if !upstream(url) {
            return Ok(false);
        }
        let sub = omega.field("subDir");
        if !sub.null() && !text_is(sub, "") {
            return Ok(false);
        }
        let Some(rev) = omega.field("rev").label() else {
            return Ok(false);
        };
        let file = "Meta/omegamath-release.json";
        if rev.is_empty() || !io.file("", file) || !io.file("", "src/D5Checks/host_lake.py") {
            return Ok(false);
        }
        let receipt = io.json("", file)?;
        if !text_is(receipt.field("repository"), "the-omega-institute/omegamath")
            || !text_is(receipt.field("source"), rev)
        {
            return Ok(false);
        }
        Ok(valid_requirements(requirements))
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
        ok==(forall|i:int| 0<=i<requirements.len() ==> requirement_ok(#[trigger] &requirements@[i])),
    ))]
    fn valid_requirements<V: KeyData>(requirements: &[V]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=requirements.len(), forall|j:int| 0<=j<i ==> requirement_ok(#[trigger] &requirements@[j]),
            decreases requirements.len()-i,
        ))]
        while i < requirements.len() {
            if !valid_requirement(&requirements[i]) {
                return false;
            }
            i += 1;
        }
        true
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        certification(packages@,requirements@,old(io).journal(),final(io).journal(),out),
    ))]
    fn certified<V: KeyData, S: PackageFiles<V>>(
        packages: &[V],
        requirements: &[V],
        io: &mut S,
    ) -> KeyResult<V, bool> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=packages.len(), io.journal()==old(io).journal(), forall|j:int| 0<=j<i ==> !omega_row(#[trigger] &packages@[j]),
            decreases packages.len()-i,
        ))]
        while i < packages.len() {
            let p = &packages[i];
            if text_is(p.field("name"), "omegamath") {
                #[cfg(verus_keep_ghost)]
                proof! {assert(first_omega(packages@,p));}
                let out = certify_lock(p, requirements, io);
                #[cfg(verus_keep_ghost)]
                proof! { assert(certified_read(p,requirements@,old(io).journal(),io.journal(),out)); }
                return out;
            }
            i += 1;
        }
        Ok(false)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 5dbed3766a6a087f49bfa5189de2be0af9b2144476c3577fd18bd92d439cc995 Read the supplied file bytes and format the sha2 SHA-256 digest in lowercase hexadecimal.
    pub(crate) fn file_sha(path: &Path) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(fs::read(path)?)))
    }

    #[cfg(test)]
    enum LakeRead {
        Lean(&'static str, Result<Value>),
        Toml(&'static str, Result<Value>),
        File(&'static str, &'static str, bool),
        Json(&'static str, &'static str, Result<Value>),
    }
    #[cfg(test)]
    struct Lake(std::vec::IntoIter<LakeRead>);
    #[cfg(test)]
    impl PackageFiles<Value> for Lake {
        fn root(dir: &str) -> bool {
            Path::new(dir) == Path::new(".")
        }
        fn lean(&mut self, dir: &str, path: &str) -> Result<Value> {
            let Some(LakeRead::Lean(d, v)) = self.0.next() else {
                panic!("unexpected lean {dir}/{path}")
            };
            assert_eq!((dir, path), (d, "lakefile.lean"));
            v
        }
        fn toml(&mut self, dir: &str, path: &str) -> Result<Value> {
            let Some(LakeRead::Toml(d, v)) = self.0.next() else {
                panic!("unexpected toml {dir}/{path}")
            };
            assert_eq!((dir, path), (d, "lakefile.toml"));
            v
        }
        fn file(&mut self, dir: &str, path: &str) -> bool {
            let Some(LakeRead::File(d, p, ok)) = self.0.next() else {
                panic!("unexpected is_file {dir}/{path}")
            };
            assert_eq!((dir, path), (d, p));
            ok
        }
        fn json(&mut self, dir: &str, path: &str) -> Result<Value> {
            let Some(LakeRead::Json(d, p, v)) = self.0.next() else {
                panic!("unexpected json {dir}/{path}")
            };
            assert_eq!((dir, path), (d, p));
            v
        }
    }
    #[cfg(test)]
    fn certify_fixture(ps: &[Value], rs: &[Value], steps: Vec<LakeRead>) -> Result<bool> {
        let mut io = Lake(steps.into_iter());
        let out = certified(ps, rs, &mut io);
        assert_eq!(io.0.len(), 0);
        out
    }
    #[cfg(test)]
    fn upstream_lock() -> Value {
        json!({"name":"omegamath","type":"git","url":"https://github.com/the-omega-institute/omegamath.git","rev":"locked"})
    }
    #[cfg(test)]
    fn certificate(receipt: Result<Value>) -> Vec<LakeRead> {
        vec![
            LakeRead::File("", "Meta/omegamath-release.json", true),
            LakeRead::File("", "src/D5Checks/host_lake.py", true),
            LakeRead::Json("", "Meta/omegamath-release.json", receipt),
        ]
    }
    #[cfg(test)]
    fn release_receipt() -> Value {
        json!({"repository":"the-omega-institute/omegamath","source":"locked"})
    }
    #[cfg(test)]
    #[test]
    fn certified_checks_first_lock_before_receipt_and_marker() {
        let good = upstream_lock();
        assert!(!certify_fixture(&[json!({"name":"other"})], &[], vec![]).unwrap());
        for (k, bad) in [
            ("type", json!("path")),
            ("url", Value::Null),
            (
                "url",
                json!("https://github.com/the-omega-institute/omegamath.git.git"),
            ),
            (
                "url",
                json!("https://github.com/the-omega-institute/omegamath/"),
            ),
            ("subDir", json!("other")),
            ("subDir", json!(false)),
            ("rev", json!("")),
            ("rev", json!(42)),
        ] {
            let mut p = good.clone();
            p[k] = bad;
            assert!(!certify_fixture(&[p, good.clone()], &[], vec![]).unwrap());
        }
        let ps = [good];
        let file = "Meta/omegamath-release.json";
        assert!(!certify_fixture(&ps, &[], vec![LakeRead::File("", file, false)]).unwrap());
        assert!(
            !certify_fixture(
                &ps,
                &[],
                vec![
                    LakeRead::File("", file, true),
                    LakeRead::File("", "src/D5Checks/host_lake.py", false)
                ]
            )
            .unwrap()
        );
        assert_eq!(
            certify_fixture(
                &ps,
                &[json!({"name":"omegamath","path":"bad"})],
                certificate(Err("receipt read".into()))
            )
            .unwrap_err()
            .to_string(),
            "receipt read"
        );
        for field in ["repository", "source"] {
            let mut r = release_receipt();
            r[field] = json!("other");
            assert!(!certify_fixture(&ps, &[], certificate(Ok(r))).unwrap());
        }
    }
    #[cfg(test)]
    #[test]
    fn certified_validates_every_matching_requirement_and_optional_git() {
        let mut p = upstream_lock();
        p["url"] = json!("https://github.com/the-omega-institute/omegamath");
        p["subDir"] = json!("");
        let ps = [json!({"name":"other"}), p];
        let mut rs = vec![
            json!({"name":"other","path":"local"}),
            json!({"name":"omegamath","scope":"s","rev":"label"}),
            json!({"name":"omegamath","git":ps[1]["url"]}),
        ];
        assert!(certify_fixture(&ps, &rs, certificate(Ok(release_receipt()))).unwrap());
        for r in [
            json!({"name":"omegamath","git":null}),
            json!({"name":"omegamath","git":"other"}),
            json!({"name":"omegamath","path":"local"}),
        ] {
            rs.push(r);
            assert!(!certify_fixture(&ps, &rs, certificate(Ok(release_receipt()))).unwrap());
            rs.pop();
        }
    }

    #[cfg(test)]
    fn lake_fixture(
        package: &str,
        interface: Option<&str>,
        steps: Vec<LakeRead>,
    ) -> Result<Package<Value>> {
        let mut io = Lake(steps.into_iter());
        let out = load_package(false, package, interface, None, &mut io);
        assert_eq!(io.0.len(), 0);
        out
    }
    #[cfg(test)]
    fn from_manifest(
        config: Value,
        manifest: Value,
        steps: Vec<LakeRead>,
    ) -> Result<Package<Value>> {
        let mut reads = vec![
            LakeRead::File(".", "lakefile.lean", false),
            LakeRead::Toml(".", Ok(config)),
            LakeRead::File(".", "lake-manifest.json", true),
            LakeRead::Json(".", "lake-manifest.json", Ok(manifest)),
        ];
        reads.extend(steps);
        lake_fixture("sample", None, reads)
    }
    #[cfg(test)]
    #[test]
    fn package_load_preserves_directory_dsl_priority_and_first_io_error() {
        use LakeRead::*;
        let error = |res: Result<Package<Value>>| res.err().unwrap().to_string();
        let replay = || Some((json!({"name":"reg","version":"1"}), json!({"packages":[]})));
        let mut no_reads = Lake(Vec::new().into_iter());
        let old = load_package(true, "reg", None, replay(), &mut no_reads).unwrap();
        assert_eq!(old.config["version"], "1");
        // A root replay never supplies a real nested package, or a root whose
        // declaration does not match the saved one.
        for (single, package, dir) in [(false, "reg", "Reg"), (true, "other", ".")] {
            let steps = vec![
                File(dir, "lakefile.lean", false),
                Toml(dir, Err("checkout config".into())),
            ];
            let mut io = Lake(steps.into_iter());
            assert_eq!(
                error(load_package(single, package, None, replay(), &mut io)),
                "checkout config"
            );
            assert_eq!(io.0.len(), 0);
        }
        assert_eq!(
            error(lake_fixture("leanInspectorInterface", None, vec![])),
            "invalid interface directory"
        );
        assert_eq!(
            error(lake_fixture(
                "leanInspectorInterface",
                Some("./"),
                vec![
                    File("./", "lakefile.lean", true),
                    Lean("./", Ok(json!({"lakefile.lean":"digest"})))
                ]
            )),
            "unknown compiler package: leanInspectorInterface"
        );
        assert_eq!(
            error(lake_fixture(
                "sample",
                None,
                vec![
                    File(".", "lakefile.lean", false),
                    Toml(".", Ok(json!({"name":"other"})))
                ]
            )),
            "unknown compiler package: sample"
        );
        assert_eq!(
            error(lake_fixture(
                "reg",
                None,
                vec![
                    File("Reg", "lakefile.lean", true),
                    Lean("Reg", Err("dsl".into()))
                ]
            )),
            "dsl"
        );
        assert_eq!(
            error(lake_fixture(
                "leanInspector",
                None,
                vec![
                    File("tools/lean-inspector", "lakefile.lean", false),
                    Toml("tools/lean-inspector", Err("toml".into()))
                ]
            )),
            "toml"
        );
        assert_eq!(
            error(lake_fixture(
                "sample",
                None,
                vec![
                    File(".", "lakefile.lean", false),
                    Toml(".", Ok(json!({"name":"sample","require":false}))),
                    File(".", "lake-manifest.json", true),
                    Json(".", "lake-manifest.json", Err("manifest".into()))
                ]
            )),
            "manifest"
        );
        let pkg = lake_fixture(
            "leanInspectorInterface",
            Some("iface"),
            vec![
                File("iface", "lakefile.lean", true),
                Lean("iface", Ok(json!({"lakefile.lean":"digest"}))),
                File("iface", "lake-manifest.json", false),
            ],
        )
        .unwrap();
        assert_eq!(pkg.config, json!({"lakefile.lean":"digest"}));
        assert_eq!(pkg.complete, format!("{:x}", Sha256::digest(b"[{},[],[]]")));
        assert_eq!(pkg.plain, pkg.complete);
        assert_eq!(pkg.mathlib, pkg.complete);
    }
    #[cfg(test)]
    #[test]
    fn package_load_rejects_bad_arrays_missing_names_then_sorted_duplicates() {
        let fail = |rs: Value, lock: Value| {
            from_manifest(json!({"name":"sample","require":rs}), lock, vec![])
                .err()
                .unwrap()
                .to_string()
        };
        let array = "expected Lake configuration array";
        assert_eq!(fail(json!(false), Value::Null), "invalid manifest");
        assert_eq!(fail(json!([]), json!({"packages":null})), array);
        assert_eq!(fail(json!({}), json!({"packages":[{}]})), array);
        assert_eq!(
            fail(json!([]), json!({"packages":[{"name":0}]})),
            "missing package name"
        );
        let duplicate = json!({"packages":[{"name":"z"},{"name":"a"},{"name":"z","type":"path"}]});
        assert_eq!(
            fail(json!([{"name":null}]), duplicate.clone()),
            "missing package name"
        );
        assert_eq!(fail(json!([]), duplicate), "duplicate package in manifest");
    }
    #[cfg(test)]
    #[test]
    fn package_load_hashes_original_lock_subsets_and_preserves_requirement_order() {
        let lock = json!({"version":2,"packages":[{"name":"z","type":"path"},upstream_lock(),{"name":"a","type":"git"}]});
        let config = json!({"name":"sample","require":[{"name":"z","path":"Z"},{"name":"a","path":""},{"name":"omegamath"},{"name":"z","path":"B"}]});
        let pkg = from_manifest(
            config.clone(),
            lock.clone(),
            certificate(Ok(release_receipt())),
        )
        .unwrap();
        assert_eq!(pkg.config, config);
        let digest = |s: &str| format!("{:x}", Sha256::digest(s.as_bytes()));
        assert_eq!(
            pkg.plain,
            digest(
                r#"[{"version":2},[{"name":"z","type":"path"}],[{"name":"z","path":"Z"},{"name":"z","path":"B"}]]"#
            )
        );
        assert_eq!(
            pkg.complete,
            digest(
                r#"[{"version":2},[{"name":"a","type":"git"},{"name":"omegamath","rev":"locked","type":"git","url":"https://github.com/the-omega-institute/omegamath.git"},{"name":"z","type":"path"}],[{"name":"z","path":"Z"},{"name":"a","path":""},{"name":"omegamath"},{"name":"z","path":"B"}]]"#
            )
        );
        assert_eq!(
            pkg.mathlib,
            digest(
                r#"[{"version":2},[{"name":"a","type":"git"},{"name":"z","type":"path"}],[{"name":"z","path":"Z"},{"name":"a","path":""},{"name":"z","path":"B"}]]"#
            )
        );
        let missing = from_manifest(
            config.clone(),
            lock.clone(),
            vec![LakeRead::File("", "Meta/omegamath-release.json", false)],
        )
        .unwrap();
        assert_eq!(missing.mathlib, pkg.complete);
        assert_eq!(missing.plain, pkg.plain);
        assert_eq!(
            from_manifest(config, lock, certificate(Err("receipt".into())))
                .err()
                .unwrap()
                .to_string(),
            "receipt"
        );
    }

    #[cfg(test)]
    #[test]
    fn root_package_requires_the_declared_lake_name() {
        for name in ["reg", "leanInspectorInterface", "leanInspector", "regInspector"] {
            assert_eq!(package_directory(true, name, None), Ok("."));
            assert_eq!(package_directory(true, name, Some("bound")), Ok("."));
        }
        assert_eq!(package_directory(false, "sample", None), Ok("."));
        assert!(known_package(true, Some("sample"), "sample"));
        assert!(!known_package(true, None, "sample"));
        assert!(!known_package(true, Some("other"), "sample"));
        assert_eq!(package_directory(false, "reg", None), Ok("Reg"));
        assert_eq!(
            package_directory(false, "regInspector", None),
            Ok("tools/lean-inspector-reg")
        );
        assert_eq!(
            package_directory(false, "leanInspector", None),
            Ok("tools/lean-inspector")
        );
        assert_eq!(
            package_directory(false, "leanInspectorInterface", Some("bound")),
            Ok("bound")
        );
        assert_eq!(
            package_directory(false, "leanInspectorInterface", None),
            Err("invalid interface directory")
        );
        assert!(known_package(false, None, "leanInspectorInterface"));
    }

    #[cfg(test)]
    #[test]
    fn import_closure_keeps_only_reachable_known_roots_and_handles_cycles() {
        let graph: BTreeMap<String, Vec<String>> = BTreeMap::from([
            ("a".into(), vec!["b".into(), "c".into()]),
            ("b".into(), vec!["leaf".into(), "leaf".into()]),
            ("c".into(), vec!["leaf".into()]),
            ("leaf".into(), vec![]),
            ("side".into(), vec![]),
            ("cycle".into(), vec!["back".into()]),
            ("back".into(), vec!["cycle".into()]),
        ]);
        let names = |xs: &[&str]| xs.iter().map(|s| s.to_string()).collect::<BTreeSet<_>>();
        assert_eq!(import_closure(&graph, &names(&["absent"])), names(&[]));
        assert_eq!(
            import_closure(&graph, &names(&["a", "absent", "b"])),
            names(&["a", "b", "c", "leaf"])
        );
        assert_eq!(
            import_closure(&graph, &names(&["c", "cycle"])),
            names(&["c", "leaf", "back", "cycle"])
        );
    }

    #[cfg(test)]
    #[test]
    fn dependency_order_pops_smallest_ready_node_and_counts_repeated_edges() {
        let graph: BTreeMap<String, Vec<String>> = BTreeMap::from([
            ("z".into(), vec![]),
            ("a".into(), vec!["b".into(), "b".into()]),
            ("b".into(), vec![]),
            ("join".into(), vec!["z".into(), "b".into(), "a".into()]),
        ]);
        assert_eq!(
            dependency_order(&graph).unwrap(),
            vec!["b", "a", "z", "join"]
        );
        let graph: BTreeMap<String, Vec<String>> = BTreeMap::new();
        assert!(dependency_order(&graph).unwrap().is_empty());
    }
    #[cfg(test)]
    #[test]
    fn dependency_order_checks_all_missing_edges_before_cycles() {
        let mut graph: BTreeMap<String, Vec<String>> = BTreeMap::from([
            ("loop".into(), vec!["loop".into()]),
            ("b".into(), vec!["absent".into()]),
            ("a".into(), vec!["loop".into(), "z".into(), "c".into()]),
        ]);
        assert_eq!(
            dependency_order(&graph).unwrap_err().to_string(),
            "missing dependency: z"
        );
        graph.remove("a");
        assert_eq!(
            dependency_order(&graph).unwrap_err().to_string(),
            "missing dependency: absent"
        );
        graph.remove("b");
        assert_eq!(
            dependency_order(&graph).unwrap_err().to_string(),
            "cycle in compiler dependencies"
        );
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Manifest:KeyData{
        fn by_name(xs:&mut Vec<Self>)->(r:()) requires named(old(xs)@), ensures xs_ordered(old(xs)@,final(xs)@) && final(xs)@==Self::ordered(old(xs)@);
    }
    spec fn named<V:KeyData>(xs:Seq<V>)->bool{
        forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).at("name"@).as_name().is_some()
    }
    spec fn name_at<V:KeyData>(xs:Seq<V>,i:int)->Name{xs[i].at("name"@).as_name().unwrap()@}
    spec fn xs_ordered<V:KeyData>(xs:Seq<V>,ys:Seq<V>)->bool{
        &&& named(ys)
        &&& xs.to_multiset()==ys.to_multiset()
        &&& forall|i:int,j:int| 0<=i<j<ys.len() ==> before(#[trigger] name_at(ys,i),#[trigger] name_at(ys,j))
    }
    spec fn repeated<V:KeyData>(xs:Seq<V>,i:int)->bool{name_at(xs,i-1)==name_at(xs,i)}
    spec fn unique_names<V:KeyData>(xs:Seq<V>)->bool{
        forall|i:int| 0<i<xs.len() ==> !#[trigger] repeated(xs,i)
    }
    spec fn check_names<V:KeyData>(ps:Seq<V>,rs:Seq<V>)->KeyResult<V,Seq<V>>{
        if !named(ps) || !named(rs){Err(V::Graph::message("missing package name"@))}
        else if !unique_names(V::ordered(ps)){Err(V::Graph::message("duplicate package in manifest"@))}
        else{Ok(V::ordered(ps))}
    }
    spec fn values<V>(rows:Seq<&V>)->Seq<V>{rows.map_values(|x:&V|*x)}
    spec fn keep_row<V:KeyData>(v:&V,mathlib:bool,requirement:bool)->bool{
        if mathlib{!omega_row(v)}
        else if requirement{v.at("path"@).as_name() matches Some(s) && s@.len()>0}
        else{is_text(v.at("type"@),"path"@)}
    }
    spec fn selected<V:KeyData>(xs:Seq<V>,m:bool,r:bool)->Seq<V>
        decreases xs.len()
    {
        if xs.len()==0{Seq::empty()}else{
            let prev=selected(xs.drop_last(),m,r);
            if keep_row(&xs.last(),m,r){prev.push(xs.last())}else{prev}
        }
    }
    spec fn subset_hash<V:KeyData>(lock:&V,ps:Seq<V>,rs:Seq<V>,mathlib:bool)->KeyResult<V,String>{
        lock.lock_input(selected(ps,mathlib,false),selected(rs,mathlib,true)).digest()
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Manifest: KeyData {
        fn by_name(xs: &mut Vec<Self>) -> ();
    }
    #[cfg(not(verus_keep_ghost))]
    impl Manifest for Value {
        // verus-boundary 2cd8dfdd341e3eda8042a22048b557e86088da8e5f63f4c2ab3aa1ca699f3141 Apply stable slice sort_by to the original name field, using Rust string order and preserving multiplicity.
        fn by_name(xs: &mut Vec<Self>) -> () {
            xs.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==named(xs@)))]
    fn named_rows<V: KeyData>(xs: &[V]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),forall|j:int| 0<=j<i ==> (#[trigger] xs@[j]).at("name"@).as_name().is_some(),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            if xs[i].field("name").label().is_none() {
                return false;
            }
            i += 1;
        }
        true
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires named(xs@), ensures ok==unique_names(xs@)))]
    fn distinct_packages<V: KeyData>(xs: &[V]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant named(xs@),i<=xs.len(),forall|j:int| 0<j<i ==> !#[trigger] repeated(xs@,j),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            if i > 0
                && text_is(
                    xs[i].field("name"),
                    xs[i - 1].field("name").label().unwrap(),
                )
            {
                #[cfg(verus_keep_ghost)]
                proof! {assert(repeated(xs@,i as int));}
                return false;
            }
            i += 1;
        }
        true
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        match out{
            Err(e)=>check_names(old(ps)@,rs@)==Err(e),
            Ok(())=>check_names(old(ps)@,rs@)==Ok(final(ps)@) && xs_ordered(old(ps)@,final(ps)@) && unique_names(final(ps)@),
        },
    ))]
    fn order_packages<V: Manifest>(ps: &mut Vec<V>, rs: &[V]) -> KeyResult<V, ()> {
        if !named_rows(ps.as_slice()) || !named_rows(rs) {
            return Err(V::Graph::error("missing package name"));
        }
        V::by_name(ps);
        if !distinct_packages(ps.as_slice()) {
            return Err(V::Graph::error("duplicate package in manifest"));
        }
        Ok(())
    }

    // The alias comparison may ignore lock row order, never require order.
    // Use the key encoder's name check and sort on the two private copies.
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
        ok == (check_names(old(ps)@, Seq::empty()) matches Ok(rows)
            && rows.len() > 0 && !is_text(rows[0].at("name"@), ""@)),
        ok ==> check_names(old(ps)@, Seq::empty()) == Ok(final(ps)@)
            && xs_ordered(old(ps)@, final(ps)@) && unique_names(final(ps)@),
    ))]
    fn order_alias_rows<V: Manifest>(ps: &mut Vec<V>) -> bool {
        if order_packages(ps, &[]).is_err() {
            return false;
        }
        // The empty name sorts first.
        !ps.is_empty() && !text_is(ps[0].field("name"), "")
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 73671453ee8537a8cc32a436b9ce06bd187fee2c14fce9cdc6e14d7d56cc4c01 Borrow only the decoded manifest packages array for the checked ordering used by the alias reader.
    pub(crate) fn order_alias_lock(lock: &mut Value) -> Option<()> {
        order_alias_rows(lock.get_mut("packages")?.as_array_mut()?).then_some(())
    }

    // A compiler root with no Mathlib owner can use its existing complete
    // package pin. Compare sorted copies, but hash require in declaration order.
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn git_reference<V:KeyData>(p:&V,r:&V,rev:&str)->bool {
        let input=p.at("inputRev"@);
        match r.member("rev"@) {
            None=>input.json_null(),
            Some(v)=>v.as_name() matches Some(s) && s@.len()>0 &&
                (is_text(input,s@) || (input.json_null() && s@==rev@)) &&
                (!crate::module_page::revision(s.spec_bytes()) || rev@==s@),
        }
    }
    spec fn git_pair<V:KeyData>(p:&V,r:&V)->bool {
        &&& is_text(p.at("type"@),"git"@)
        &&& p.at("name"@).as_name() matches Some(n) && n@.len()>0 && is_text(r.at("name"@),n@)
        &&& p.at("url"@).as_name() matches Some(u) && u@.len()>0 && is_text(r.at("git"@),u@)
        &&& p.at("subDir"@).json_null() || is_text(p.at("subDir"@),""@)
        &&& p.member("inherited"@).is_none() || p.at("inherited"@).json_false()
        &&& r.object_keys() matches Some(ks) && all_allowed(ks)
        &&& match r.member("scope"@) {
            Some(v)=>v.as_name() matches Some(s) && is_text(p.at("scope"@),s@),
            None=>p.at("scope"@).json_null() || is_text(p.at("scope"@),""@),
        }
        &&& p.at("rev"@).as_name() matches Some(rev) &&
            crate::module_page::revision(rev.spec_bytes()) && git_reference(p,r,rev)
    }
    spec fn direct_git<V:KeyData>(ps:Seq<V>,rs:Seq<V>)->bool {
        ps.len()==rs.len() && (forall|i:int| 0<=i<ps.len() ==> git_pair(#[trigger] &ps[i],&rs[i]))
    }
    spec fn git_root<V:KeyData>(compiler:bool,ps:Seq<V>)->bool {
        compiler && ps.len()>0 && forall|i:int| 0<=i<ps.len() ==>
            !is_text((#[trigger] ps[i]).at("name"@),"mathlib"@)
    }
    spec fn git_digest<V:KeyData>(manifest:V,ps:Seq<V>,dsl:bool,config:V)->KeyResult<V,Option<String>>{
        let invalid=Err(V::Graph::message("inconsistent Git dependencies"@));
        if dsl {invalid} else {match config.lake_entries("require"@) {
            Err(e)=>Err(e),
            Ok(rs)=>match check_names(ps,rs) {
                Err(e)=>Err(e),
                Ok(sorted)=>if !direct_git(sorted,V::ordered(rs)){invalid}
                else {match manifest.without_packages() {
                    None=>Err(V::Graph::message("invalid manifest"@)),
                    Some(lock)=>match lock.lock_input(sorted,rs).digest(){
                        Err(e)=>Err(e),Ok(d)=>Ok(Some(d)),
                    },
                }},
            },
        }}
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==git_reference(p,r,rev)))]
    fn git_ref_matches<V: KeyData>(p: &V, r: &V, rev: &str) -> bool {
        let input = p.field("inputRev");
        let Some(request) = r.entry("rev") else {
            return input.null();
        };
        let Some(s) = request.label() else {
            return false;
        };
        !s.is_empty()
            && (text_is(input, s) || (input.null() && s == rev))
            && (!crate::publication_policy::commit_id(s.as_bytes()) || rev == s)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==git_pair(p,r)))]
    fn git_matches<V: KeyData>(p: &V, r: &V) -> bool {
        let Some(name) = p.field("name").label() else {
            return false;
        };
        let Some(url) = p.field("url").label() else {
            return false;
        };
        let Some(rev) = p.field("rev").label() else {
            return false;
        };
        let Some(keys) = r.fields() else { return false };
        let sub = p.field("subDir");
        let scope = p.field("scope");
        if let Some(request) = r.entry("scope") {
            let Some(s) = request.label() else {
                return false;
            };
            if !text_is(scope, s) {
                return false;
            }
        } else if !scope.null() && !text_is(scope, "") {
            return false;
        }
        text_is(p.field("type"), "git")
            && !name.is_empty()
            && text_is(r.field("name"), name)
            && !url.is_empty()
            && text_is(r.field("git"), url)
            && (sub.null() || text_is(sub, ""))
            && (p.entry("inherited").is_none() || p.field("inherited").is_false())
            && valid_fields::<V>(keys)
            && crate::publication_policy::commit_id(rev.as_bytes())
            && git_ref_matches(p, r, rev)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==direct_git(ps@,rs@)))]
    fn direct_git_rows<V: KeyData>(ps: &[V], rs: &[V]) -> bool {
        if ps.len() != rs.len() {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=ps.len(), ps.len()==rs.len(),
                forall|j:int| 0<=j<i ==> git_pair(#[trigger] &ps@[j],&rs@[j]),
            decreases ps.len()-i,
        ))]
        while i < ps.len() {
            if !git_matches(&ps[i], &rs[i]) {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==git_root(compiler,ps@)))]
    fn needs_git_lock<V: KeyData>(compiler: bool, ps: &[V]) -> bool {
        if !compiler || ps.is_empty() {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=ps.len(), forall|j:int| 0<=j<i ==>
                !is_text((#[trigger] ps@[j]).at("name"@),"mathlib"@),
            decreases ps.len()-i,
        ))]
        while i < ps.len() {
            if text_is(ps[i].field("name"), "mathlib") {
                return false;
            }
            i += 1;
        }
        true
    }

    // Every exact hit needs visible root inputs. Only the standalone Git
    // partition additionally requires one checkout per locked dependency.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires observe.requires(()),
        ensures
            if root_visible!=Some(true) { out==Err::<(),&str>("incomplete Git package checkout") }
            else if !git_root(true,ps@) { out==Ok::<(),&str>(()) }
            else { (out==Ok::<(),&str>(()) && observe.ensures((),true)) ||
                (out==Err::<(),&str>("incomplete Git package checkout") && observe.ensures((),false)) },
    ))]
    fn require_git_checkout<V: KeyData, F: FnOnce() -> bool>(
        ps: &[V], root_visible: Option<bool>, observe: F,
    ) -> std::result::Result<(), &'static str> {
        if !matches!(root_visible, Some(true)) || (needs_git_lock(true, ps) && !observe()) {
            return Err("incomplete Git package checkout");
        }
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn exact_checkout_needs_visible_root_for_every_lock() {
        let err = Err("incomplete Git package checkout");
        let direct = [json!({"name":"dep","type":"git"})];
        let mathlib = [json!({"name":"mathlib"})];
        let unexpected = || panic!("unexpected dependency checkout");
        for rows in [&[][..], &mathlib[..], &direct[..]] {
            for hidden in [None, Some(false)] {
                assert_eq!(require_git_checkout(rows, hidden, unexpected), err);
            }
        }
        for rows in [&[][..], &mathlib[..]] {
            assert_eq!(require_git_checkout(rows, Some(true), unexpected), Ok(()));
        }
        assert_eq!(require_git_checkout(&direct, Some(true), || false), err);
        assert_eq!(require_git_checkout(&direct, Some(true), || true), Ok(()));
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary b2e70012fec3e61990fcc1c4a51ddd041030beceaf60e504eafa8ddc71fd7848 Pass the live lock and root index observation to the exact checkout decision and its package observer.
    pub(crate) fn verify_git_checkout() -> Result<()> {
        use crate::compiler_alias::runtime::{ready, root_visible};
        let lock: Value = serde_json::from_slice(&fs::read("lake-manifest.json")?)?;
        let rows = lock.lake_rows("packages")?;
        let visible = root_visible();
        require_git_checkout(rows, visible, || ready(&lock, rows, visible))?;
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==git_digest(manifest,ps@,executable,config),
    ))]
    fn complete_partition<V: Manifest>(
        manifest: V,
        ps: &[V],
        executable: bool,
        config: V,
    ) -> KeyResult<V, Option<String>> {
        if executable {
            return Err(V::Graph::error("inconsistent Git dependencies"));
        }
        let rs = config.lake_rows("require")?;
        let mut packages = V::copy_rows(ps);
        order_packages(&mut packages, rs)?;
        let mut requests = V::copy_rows(rs);
        V::by_name(&mut requests);
        if !direct_git_rows(packages.as_slice(), requests.as_slice()) {
            return Err(V::Graph::error("inconsistent Git dependencies"));
        }
        let Some(lock) = manifest.clear_packages() else {
            return Err(V::Graph::error("invalid manifest"));
        };
        Ok(Some(lock.full_wire(packages.as_slice(), rs).hash()?))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires observe.requires(()),
        ensures if !git_root(compiler,ps@) {out==Ok(None)} else {
            (out matches Err(e) && observe.ensures((),Err(e))) ||
                exists|facts:(bool,V)| #[trigger] observe.ensures((),Ok(facts))
                    && out==git_digest(*manifest,ps@,facts.0,facts.1)
        },
    ))]
    fn git_partition<V: Manifest + ScopeData, F: FnOnce() -> KeyResult<V, (bool, V)>>(
        compiler: bool,
        manifest: &V,
        ps: &[V],
        observe: F,
    ) -> KeyResult<V, Option<String>> {
        if !needs_git_lock(compiler, ps) {
            return Ok(None);
        }
        let (executable, config) = observe()?;
        complete_partition(manifest.duplicate_json(), ps, executable, config)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 5dd8ce22120afcd211424708a5e043d6697441bf1964decc20cad87b3f1f5b2a Borrow package rows from the same JSON observation and supply only filesystem and TOML observations to git_partition.
    pub(crate) fn git_root_partition(
        root: &Path,
        compiler: bool,
        manifest: &Value,
    ) -> Result<Option<String>> {
        let rows = manifest["packages"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        git_partition(compiler, manifest, rows, || {
            let config: toml::Value =
                toml::from_str(&fs::read_to_string(root.join("lakefile.toml"))?)?;
            Ok((
                root.join("lakefile.lean").try_exists()?,
                serde_json::to_value(config)?,
            ))
        })
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(rows=>ensures values(rows@)==selected(xs@,mathlib,requirement)))]
    fn filtered_rows<V: KeyData>(xs: &[V], mathlib: bool, requirement: bool) -> Vec<&V> {
        let mut rows = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),values(rows@)==selected(xs@.take(i as int),mathlib,requirement),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            let row = &xs[i];
            let keep = if mathlib {
                !text_is(row.field("name"), "omegamath")
            } else if requirement {
                match row.field("path").label() {
                    Some(s) => !s.is_empty(),
                    None => false,
                }
            } else {
                text_is(row.field("type"), "path")
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.take(i+1).drop_last()==xs@.take(i as int));
                assert(xs@.take(i+1).last()==*row);
                assert(values(rows@.push(row))==values(rows@).push(*row));
            }
            if keep {
                rows.push(row);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.take(i as int)==xs@);}
        rows
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==subset_hash(lock,ps@,rs@,mathlib)))]
    fn subset_digest<V: KeyData>(
        lock: &V,
        ps: &[V],
        rs: &[V],
        mathlib: bool,
    ) -> KeyResult<V, String> {
        lock.subset_wire(
            &filtered_rows(ps, mathlib, false),
            &filtered_rows(rs, mathlib, true),
        )
        .hash()
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn pins<V:KeyData>(lock:V,ps:Seq<V>,rs:Seq<V>,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,(String,String,String)>)->bool{
        match subset_hash(&lock,ps,rs,false){
            Err(e)=>end==prior && out==Err(e),
            Ok(plain)=>match lock.lock_input(ps,rs).digest(){
                Err(e)=>end==prior && out==Err(e),
                Ok(complete)=>
                    (out matches Err(e) && certification(ps,rs,prior,end,Err(e))) ||
                    (certification(ps,rs,prior,end,Ok(false)) &&
                        out==Ok((plain,complete,complete))) ||
                    (certification(ps,rs,prior,end,Ok(true)) && out==match subset_hash(&lock,ps,rs,true){
                        Err(e)=>Err(e),Ok(mathlib)=>Ok((plain,complete,mathlib)),
                    }),
            }
        }
    }
    spec fn package_pins<V:KeyData>(config:V,manifest:V,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,Package<V>>)->bool{
        match manifest.lake_entries("packages"@){
            Err(e)=>end==prior && out==Err(e),
            Ok(ps)=>match manifest.without_packages(){
                None=>end==prior && out==Err(V::Graph::message("invalid manifest"@)),
                Some(lock)=>match config.lake_entries("require"@){
                    Err(e)=>end==prior && out==Err(e),
                    Ok(rs)=>match check_names(ps,rs){
                        Err(e)=>end==prior && out==Err(e),
                        Ok(sorted)=>xs_ordered(ps,sorted) && unique_names(sorted) && pins(lock,sorted,rs,prior,end,match out{Err(e)=>Err(e), Ok(p)=>Ok((p.plain,p.complete,p.mathlib))}) && (out matches Ok(p) ==> p.config==config),
                    },
                },
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        pins(*lock,packages@,requirements@,old(io).journal(),final(io).journal(),out),
    ))]
    fn make_pins<V: KeyData, S: PackageFiles<V>>(
        lock: &V,
        packages: &[V],
        requirements: &[V],
        io: &mut S,
    ) -> KeyResult<V, (String, String, String)> {
        let plain = subset_digest(lock, packages, requirements, false)?;
        let complete = lock.full_wire(packages, requirements).hash()?;
        let mathlib = if certified(packages, requirements, io)? {
            subset_digest(lock, packages, requirements, true)?
        } else {
            complete.clone()
        };
        Ok((plain, complete, mathlib))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        package_pins(config,manifest,old(io).journal(),final(io).journal(),out),
    ))]
    fn package_from_lock<V: Manifest, S: PackageFiles<V>>(
        config: V,
        manifest: V,
        io: &mut S,
    ) -> KeyResult<V, Package<V>> {
        let mut packages = V::copy_rows(manifest.lake_rows("packages")?);
        let Some(lock) = manifest.clear_packages() else {
            return Err(V::Graph::error("invalid manifest"));
        };
        let requirements = config.lake_rows("require")?;
        order_packages(&mut packages, requirements)?;
        let (plain, complete, mathlib) = make_pins(&lock, packages.as_slice(), requirements, io)?;
        Ok(Package {
            config,
            plain,
            complete,
            mathlib,
        })
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn configuration<V:KeyData>(dir:Name,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,V>)->bool{
        let dsl="lakefile.lean"@;
        end==prior.push(PackageRead::File(dir,dsl,true)).push(PackageRead::Lean(dir,dsl,out))
        || end==prior.push(PackageRead::File(dir,dsl,false)).push(PackageRead::Toml(dir,"lakefile.toml"@,out))
    }
    spec fn manifest_loaded<V:KeyData>(dir:Name,config:V,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,Package<V>>)->bool{
        let file="lake-manifest.json"@;
        let present=prior.push(PackageRead::File(dir,file,true));
        (out matches Err(e) && end==present.push(PackageRead::Json(dir,file,Err(e))))
        || (exists|lock:V| #[trigger] package_pins(config,lock,present.push(PackageRead::Json(dir,file,Ok(lock))),end,out))
        || package_pins(config,V::empty_lock(),prior.push(PackageRead::File(dir,file,false)),end,out)
    }
    spec fn configured<V:KeyData,S:PackageFiles<V>>(package:Name,dir:Name,config:V,prior:Journal<V>,end:Journal<V>,out:KeyResult<V,Package<V>>)->bool{
        if S::root_path(dir) && !is_text(config.at("name"@),package){prior==end && out==Err(V::unknown(package))}
        else{manifest_loaded(dir,config,prior,end,out)}
    }
    spec fn loaded<V:KeyData,S:PackageFiles<V>>(single:bool,package:&str,interface:Option<&str>,replay:Option<(V,V)>,
        prior:Journal<V>,end:Journal<V>,out:KeyResult<V,Package<V>>)->bool{
        match location(single,package,interface){
            Err(e)=>prior==end && out==Err(V::Graph::message(e@)),
            Ok(dir)=>match replay {
                Some((cfg,lock)) if dir@=="."@ && is_text(cfg.at("name"@),package@) =>
                    package_pins(cfg,lock,prior,end,out),
                _ => (out matches Err(e) && configuration(dir@,prior,end,Err(e))) ||
                    (exists|conf:V,after:Journal<V>| #[trigger] configuration(dir@,prior,after,Ok(conf))
                        && configured::<V,S>(package@,dir@,conf,after,end,out)),
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        configuration(dir@,old(io).journal(),final(io).journal(),out),
    ))]
    fn read_config<V: KeyData, S: PackageFiles<V>>(dir: &str, io: &mut S) -> KeyResult<V, V> {
        if io.file(dir, "lakefile.lean") {
            io.lean(dir, "lakefile.lean")
        } else {
            io.toml(dir, "lakefile.toml")
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        configured::<V,S>(package@,dir@,config,old(io).journal(),final(io).journal(),out),
    ))]
    fn with_config<V: Manifest, S: PackageFiles<V>>(
        package: &str,
        dir: &str,
        config: V,
        io: &mut S,
    ) -> KeyResult<V, Package<V>> {
        if !known_package(S::root(dir), config.field("name").label(), package) {
            return Err(V::unknown_package(package));
        }
        let file = "lake-manifest.json";
        if io.file(dir, file) {
            let lock = io.json(dir, file)?;
            package_from_lock(config, lock, io)
        } else {
            package_from_lock(config, V::empty_object(), io)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        loaded::<V,S>(single,package,interface,replay,old(io).journal(),final(io).journal(),out),
    ))]
    fn load_package<V: Manifest, S: PackageFiles<V>>(
        single: bool,
        package: &str,
        interface: Option<&str>,
        replay: Option<(V, V)>,
        io: &mut S,
    ) -> KeyResult<V, Package<V>> {
        let dir = match package_directory(single, package, interface) {
            Ok(dir) => dir,
            Err(e) => return Err(V::Graph::error(e)),
        };
        if let Some((config, manifest)) = replay {
            if dir == "." && known_package(true, config.field("name").label(), package) {
                return package_from_lock(config, manifest, io);
            }
        }
        let config = read_config(dir, io)?;
        with_config(package, dir, config, io)
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn family(s:Name)->Name
        decreases s.len()
    {
        if s.len()==0 || s[0]=='.' {Seq::empty()} else {seq![s[0]]+family(s.drop_first())}
    }
    trait Family:Sized{
        fn head(name:&str)->(r:&str) ensures r@==family(name@);
    }
    spec fn library(n:Name)->bool{
        n=="Mathlib"@ || n=="Archive"@ || n=="Counterexamples"@ || n=="Batteries"@ || n=="Qq"@ || n=="Aesop"@
            || n=="ProofWidgets"@ || n=="ImportGraph"@ || n=="LeanSearchClient"@ || n=="Plausible"@ || n=="Cli"@
    }
    spec fn toolchain(n:Name)->bool{
        n=="Init"@ || n=="Lean"@ || n=="Std"@ || n=="Lake"@
    }
    spec fn families(xs:Seq<Name>,mathlib:bool,unknown:bool)->(bool,bool)
        decreases xs.len()
    {
        if xs.len()==0 {(mathlib,unknown)}
        else{
            let n=family(xs[0]);
            families(xs.drop_first(),mathlib || library(n),unknown || (!toolchain(n) && !library(n)))
        }
    }
    spec fn pin_from_names<V>(pkg:&Package<V>,custom:bool,xs:Seq<Name>)->Name{
        let f=families(xs,false,false);
        if custom || f.1 {pkg.complete@} else if f.0{pkg.mathlib@} else {pkg.plain@}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Family: Sized {
        fn head(name: &str) -> &str;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Family for Value {
        // verus-boundary bc3b931259d990d30723938e2b29baefd0c9afbc7427eb451787d2821f91b597 Borrow the first component from str::split on a period, retaining empty components.
        fn head(name: &str) -> &str {
            name.split('.').next().unwrap_or_default()
        }
    }

    impl<V: Family> Package<V> {
        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            out@ == pin_from_names(self,custom,imports.deep_view()),
            custom ==> out@ == self.complete@,
            out@ == self.complete@ || out@ == self.mathlib@ || out@ == self.plain@,
        ))]
        fn pin(&self, custom: bool, imports: &[String]) -> &str {
            let mut mathlib = false;
            let mut unknown = false;
            let mut i = 0;
            #[cfg(verus_keep_ghost)]
            proof! {assert(imports.deep_view().skip(0)==imports.deep_view());}
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=imports.len(),families(imports.deep_view().skip(i as int),mathlib,unknown)==families(imports.deep_view(),false,false),
                decreases imports.len()-i,
            ))]
            while i < imports.len() {
                let n = V::head(imports[i].as_str());
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(imports.deep_view().skip(i as int)[0]==imports.deep_view()[i as int]);
                    assert(imports.deep_view()[i as int]==imports@[i as int]@);
                    assert(imports.deep_view().skip(i as int).drop_first()==imports.deep_view().skip(i+1));
                }
                if n == "Init" || n == "Lean" || n == "Std" || n == "Lake" {
                } else if n == "Mathlib"
                    || n == "Archive"
                    || n == "Counterexamples"
                    || n == "Batteries"
                    || n == "Qq"
                    || n == "Aesop"
                    || n == "ProofWidgets"
                    || n == "ImportGraph"
                    || n == "LeanSearchClient"
                    || n == "Plausible"
                    || n == "Cli"
                {
                    mathlib = true;
                } else {
                    unknown = true;
                }
                i += 1;
            }
            if requires_complete(custom, unknown) {
                self.complete.as_str()
            } else if mathlib {
                self.mathlib.as_str()
            } else {
                self.plain.as_str()
            }
        }
    }

    #[cfg(test)]
    #[test]
    fn package_pin_uses_full_lock_for_custom_or_any_unknown_import() {
        let pkg = Package {
            config: json!({}),
            plain: "plain".into(),
            mathlib: "math".into(),
            complete: "all".into(),
        };
        let pin = |custom: bool, names: &[&str]| {
            pkg.pin(
                custom,
                &names.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
            )
        };
        assert_eq!(pin(false, &[]), "plain");
        assert_eq!(pin(true, &[]), "all");
        assert_eq!(
            pin(false, &["Init", "Lean.A", "Std", "Lake.Tools"]),
            "plain"
        );
        for family in [
            "Mathlib",
            "Archive",
            "Counterexamples",
            "Batteries",
            "Qq",
            "Aesop",
            "ProofWidgets",
            "ImportGraph",
            "LeanSearchClient",
            "Plausible",
            "Cli",
        ] {
            let qualified = format!("{family}.Data");
            assert_eq!(pin(false, &["Lean", &qualified]), "math");
            assert_eq!(pin(true, &[family]), "all");
        }
        for unknown in ["", "MathlibX", ".Lean", "Custom", "测试.A"] {
            assert_eq!(pin(false, &[unknown, "Mathlib"]), "all");
            assert_eq!(pin(false, &["Mathlib", unknown, "Std"]), "all");
        }
    }

    type Counts<'a> = BTreeMap<&'a str, usize>;
    type Reverse<'a> = BTreeMap<&'a str, Vec<&'a str>>;
    type Ready<'a> = BTreeSet<&'a str>;
    type Indexed<'a> = (Counts<'a>, Reverse<'a>, Ready<'a>);
    type GraphIter<'a> = std::collections::btree_map::Iter<'a, String, Vec<String>>;
    type Derived<G, T> = std::result::Result<T, <G as OrderGraph>::Fault>;

    #[cfg(verus_keep_ghost)]
    verus! {
    type GraphRows<'a>=Seq<(&'a String,&'a Vec<String>)>;
    type Degrees=Map<Name,usize>;
    type Index=(Degrees,Imports,Set<Name>);
    pub(crate) open spec fn children(links:Imports,key:Name)->Seq<Name>{
        if links.contains_key(key) {links[key]} else {Seq::empty()}
    }
    pub(crate) open spec fn row_names(xs:GraphRows)->Seq<Name>{xs.map_values(|p:(&String,&Vec<String>)|p.0@)}
    pub(crate) trait OrderGraph:KeyGraph {
        type Fault;
        spec fn missing_error(key:Name)->Self::Fault;
        spec fn sorted(&self)->GraphRows;
        spec fn rest<'a>(it:&GraphIter<'a>)->GraphRows<'a>;
        fn missing(key:&String)->(e:Self::Fault) ensures e==Self::missing_error(key@);
        fn rows(&self)->(it:GraphIter<'_>) ensures Self::rest(&it)==self.sorted(),
            row_names(self.sorted()).to_set()==self.imports().dom(),row_names(self.sorted()).no_duplicates(),
            forall|i:int| 0<=i<self.sorted().len() ==> self.imports()[(#[trigger] self.sorted()[i]).0@]==self.sorted()[i].1.deep_view();
        fn next<'a>(it:&mut GraphIter<'a>)->(r:Option<(&'a String,&'a Vec<String>)>)
            ensures match r {
                None=>Self::rest(old(it)).len()==0,
                Some(row)=>Self::rest(old(it)).len()>0 && row==Self::rest(old(it))[0] && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
            };
        fn count<'a>(counts:&mut Counts<'a>,key:&'a str,value:usize)
            ensures final(counts).deep_view()==old(counts).deep_view().insert(key@,value);
        fn enqueue<'a>(ready:&mut Ready<'a>,key:&'a str)
            ensures final(ready).deep_view()==old(ready).deep_view().insert(key@);
        fn link<'a>(links:&mut Reverse<'a>,key:&'a str,child:&'a str)
            ensures final(links).deep_view()==old(links).deep_view().insert(key@,children(old(links).deep_view(),key@).push(child@));
        fn own_name(name:&str)->(r:String) ensures r@==name@;
    }

    // A dependency can appear more than once in the same header. Match
    // multiplicities, not just set membership, in the reverse index.
    spec fn times(xs:Seq<Name>,x:Name)->nat
        decreases xs.len()
    {
        if xs.len()==0 {0} else {times(xs.drop_first(),x)+if xs[0]==x {1nat}else{0nat}}
    }
    proof fn appended(xs:Seq<Name>,x:Name,n:Name)
        ensures times(xs.push(x),n)==times(xs,n)+if x==n {1nat}else{0nat},
        decreases xs.len()
    {
        if xs.len()>0{
            appended(xs.drop_first(),x,n);
            assert(xs.push(x).drop_first()==xs.drop_first().push(x));
        }else{assert(xs.push(x)[0]==x);assert(times(xs.push(x).drop_first(),n)==0);}
    }

    spec fn waiting(xs:Seq<Name>,done:Set<Name>)->nat
        decreases xs.len()
    {
        if xs.len()==0 {0} else {waiting(xs.drop_first(),done)+if done.contains(xs[0]){0nat}else{1nat}}
    }
    proof fn waits(xs:Seq<Name>,done:Set<Name>,x:Name)
        ensures !done.contains(x) ==> waiting(xs,done.insert(x))+times(xs,x)==waiting(xs,done),
            done.len()==0 ==> waiting(xs,done)==xs.len(),
            waiting(xs,done)==0 ==> xs.to_set().subset_of(done),
        decreases xs.len()
    {
        if xs.len()>0{
            waits(xs.drop_first(),done,x);
            if waiting(xs,done)==0 {
                assert forall|n:Name| #[trigger] xs.to_set().contains(n) implies done.contains(n) by {
                    let i=choose|i:int| 0<=i<xs.len() && xs[i]==n;
                    if i>0{assert(xs.drop_first()[i-1]==n);assert(xs.drop_first().to_set().contains(n));}
                }
            }
        }
    }
    proof fn linked_times<G:OrderGraph>(g:Imports,child:Name,deps:Seq<Name>,r:Imports,end:Imports,n:Name,c:Name)
        requires incoming::<G>(g,child,deps,r)==Ok(end),
        ensures times(children(end,n),c)==times(children(r,n),c)+if c==child {times(deps,n)}else{0nat},
        decreases deps.len()
    {
        if deps.len()>0{
            let h=deps[0];
            let next=r.insert(h,children(r,h).push(child));
            linked_times::<G>(g,child,deps.drop_first(),next,end,n,c);
            if n==h {appended(children(r,h),child,c);}
        }
    }

    spec fn reverse_counts(g:Imports,done:Set<Name>,r:Imports)->bool{
        forall|n:Name,c:Name| #[trigger] times(children(r,n),c)==if done.contains(c){times(g[c],n)}else{0nat}
    }
    spec fn indexing(g:Imports,rows:GraphRows,state:Index)->bool{
        let rest=row_names(rows);
        let seen=state.0.dom();
        &&& rest.no_duplicates()
        &&& seen.disjoint(rest.to_set())
        &&& seen.union(rest.to_set())==g.dom()
        &&& forall|i:int| 0<=i<rows.len() ==> g[(#[trigger] rows[i]).0@]==rows[i].1.deep_view()
        &&& forall|c:Name| #[trigger] seen.contains(c) ==> state.0[c]==g[c].len()
        &&& state.2==seen.filter(|c:Name| state.0[c]==0)
        &&& reverse_counts(g,seen,state.1)
    }
    proof fn prepared_index<G:OrderGraph>(g:Imports,xs:GraphRows,state:Index,end:Index)
        requires indexing(g,xs,state),prepare::<G>(g,xs,state)==Ok(end),
        ensures indexing(g,Seq::empty(),end),
        decreases xs.len()
    {
        if xs.len()>0{
            let key=xs[0].0@;
            let deps=xs[0].1.deep_view();
            let links=incoming::<G>(g,key,deps,state.1)->Ok_0;
            let pending=state.0.insert(key,deps.len() as usize);
            let ready=if deps.len()==0 {state.2.insert(key)} else {state.2};
            let next=(pending,links,ready);
            let tail=xs.drop_first();
            let names=row_names(xs);
            let rest=row_names(tail);
            assert(names[0]==key);
            assert(names.to_set().contains(key));
            assert(!state.0.dom().contains(key));
            assert(g[key]==deps);
            assert(deps.len()==xs[0].1.len());
            assert(rest==names.drop_first());
            assert(!rest.contains(key)) by {
                if rest.contains(key){
                    let i=choose|i:int| 0<=i<rest.len() && rest[i]==key;
                    assert(names[i+1]==key);
                }
            }
            vstd::assert_sets_equal!(names.to_set(),rest.to_set().insert(key),n=>{
                if names.contains(n){
                    let i=choose|i:int| 0<=i<names.len() && names[i]==n;
                    if i>0 {assert(rest[i-1]==n);}
                }else if rest.contains(n){
                    let i=choose|i:int| 0<=i<rest.len() && rest[i]==n;
                    assert(names[i+1]==n);
                }
            });
            assert(rest.no_duplicates());
            vstd::assert_sets_equal!(pending.dom().union(rest.to_set()),g.dom());
            vstd::assert_sets_equal!(ready,pending.dom().filter(|c:Name|pending[c]==0));
            assert forall|i:int| 0<=i<tail.len() implies g[(#[trigger] tail[i]).0@]==tail[i].1.deep_view() by {
                assert(tail[i]==xs[i+1]);
            }
            assert forall|n:Name,c:Name| #[trigger] times(children(links,n),c)==
                (if pending.dom().contains(c){times(g[c],n)}else{0nat}) by {
                linked_times::<G>(g,key,deps,state.1,links,n,c);
            }
            assert(indexing(g,tail,next));
            prepared_index::<G>(g,tail,next,end);
        } else {assert(xs==Seq::<(&String,&Vec<String>)>::empty());assert(end==state);}
    }

    spec fn incoming<G:OrderGraph>(g:Imports,child:Name,deps:Seq<Name>,links:Imports)->Derived<G,Imports>
        decreases deps.len()
    {
        if deps.len()==0 {Ok(links)}
        else if !g.contains_key(deps[0]){Err(G::missing_error(deps[0]))}
        else {incoming::<G>(g,child,deps.drop_first(),links.insert(deps[0],children(links,deps[0]).push(child)))}
    }

    spec fn prepare<G:OrderGraph>(g:Imports,xs:GraphRows,state:Index)->Derived<G,Index>
        decreases xs.len()
    {
        if xs.len()==0 {Ok(state)}
        else {
            let k=xs[0].0@;
            let deps=xs[0].1.deep_view();
            match incoming::<G>(g,k,deps,state.1){
                Err(e)=>Err(e),
                Ok(next)=>prepare::<G>(g,xs.drop_first(),(state.0.insert(k,deps.len() as usize),next,
                    if deps.len()==0{state.2.insert(k)}else{state.2})),
            }
        }
    }

    spec fn initialized<G:OrderGraph>(graph:&G)->Derived<G,Index>{
        prepare::<G>(graph.imports(),graph.sorted(),(Map::empty(),Map::empty(),Set::empty()))
    }

    spec fn first_absent(g:Imports,deps:Seq<Name>)->Option<Name>
        decreases deps.len()
    {
        if deps.len()==0 {None}
        else if !g.contains_key(deps[0]) {Some(deps[0])}
        else {first_absent(g,deps.drop_first())}
    }

    spec fn first_missing(g:Imports,rows:GraphRows)->Option<(Name,Name)>
        decreases rows.len()
    {
        if rows.len()==0 {None}
        else {
            match first_absent(g,rows[0].1.deep_view()) {
                Some(dep)=>Some((rows[0].0@,dep)),
                None=>first_missing(g,rows.drop_first()),
            }
        }
    }

    spec fn matches_missing(issue:&Option<GraphDiagnostic>,edge:Option<(Name,Name)>)->bool {
        match (issue,edge) {
            (Some(GraphDiagnostic::MissingEdge { importer,dependency }),Some((i,d)))=>
                importer@==i && dependency@==d,
            (None,None)=>true,
            _=>false,
        }
    }

    proof fn checked_deps<G:OrderGraph>(g:Imports,k:Name,deps:Seq<Name>,links:Imports)
        requires incoming::<G>(g,k,deps,links).is_ok(),
        ensures deps.to_set().subset_of(g.dom()),
        decreases deps.len()
    {
        if deps.len()>0 {
            checked_deps::<G>(g,k,deps.drop_first(),links.insert(deps[0],children(links,deps[0]).push(k)));
            assert forall|x:Name| #[trigger] deps.to_set().contains(x) implies g.contains_key(x) by {
                let i=choose|i:int| 0<=i<deps.len() && deps[i]==x;
                if i>0 {assert(deps.drop_first()[i-1]==x);assert(deps.drop_first().to_set().contains(x));}
            }
        }
    }
    proof fn checked_rows<G:OrderGraph>(g:Imports,xs:GraphRows,state:Index)
        requires prepare::<G>(g,xs,state).is_ok(),
        ensures forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).1.deep_view().to_set().subset_of(g.dom()),
        decreases xs.len()
    {
        if xs.len()>0 {
            let k=xs[0].0@;
            let deps=xs[0].1.deep_view();
            let next=incoming::<G>(g,k,deps,state.1);
            checked_deps::<G>(g,k,deps,state.1);
            checked_rows::<G>(g,xs.drop_first(),(state.0.insert(k,deps.len() as usize),next->Ok_0,
                if deps.len()==0{state.2.insert(k)}else{state.2}));
            assert forall|i:int| 0<=i<xs.len() implies (#[trigger] xs[i]).1.deep_view().to_set().subset_of(g.dom()) by {
                if i>0{assert(xs.drop_first()[i-1]==xs[i]);}
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait OrderGraph: KeyGraph {
        type Fault;
        fn missing(key: &String) -> Self::Fault;
        fn rows(&self) -> GraphIter<'_>;
        fn next<'a>(it: &mut GraphIter<'a>) -> Option<(&'a String, &'a Vec<String>)>;
        fn count<'a>(counts: &mut Counts<'a>, key: &'a str, value: usize);
        fn enqueue<'a>(ready: &mut Ready<'a>, key: &'a str);
        fn link<'a>(links: &mut Reverse<'a>, key: &'a str, child: &'a str);
        fn own_name(name: &str) -> String;
    }
    #[cfg(not(verus_keep_ghost))]
    impl OrderGraph for BTreeMap<String, Vec<String>> {
        type Fault = Box<dyn Error>;
        // verus-boundary 525530103d5c6ca4f943f2ed557c8bcc545a30a69fa4474cbb2669ecc7c17ce3 Format the original missing-dependency diagnostic with the offending name and box the error.
        fn missing(key: &String) -> Self::Fault {
            format!("missing dependency: {key}").into()
        }
        // verus-boundary 03096b18d60e16c4f01e24761901ec77fa79441326dbfc7f2f27ab845199d48c Observe the native BTreeMap key-ordered iterator and its correspondence to each borrowed dependency vector.
        fn rows(&self) -> GraphIter<'_> {
            self.iter()
        }
        // verus-boundary bfa3fbc3d386adfd13e14cdc6693e54058186cab1eef390ce1f89e170d01d55e Advance the original BTreeMap iterator by one row.
        fn next<'a>(it: &mut GraphIter<'a>) -> Option<(&'a String, &'a Vec<String>)> {
            it.next()
        }
        // verus-boundary ad18f9a873518fb38e337ed05c27c63838c2186510338a73f4248e758200de85 Insert the supplied dependency count into the borrowed-key std BTreeMap.
        fn count<'a>(counts: &mut Counts<'a>, key: &'a str, value: usize) {
            counts.insert(key, value);
        }
        // verus-boundary 25b55df27fc9af80ebfa2aa2ad0ff617a0c248a125e9767d77c056b439cde4ae Insert the supplied name into the std BTreeSet by string content.
        fn enqueue<'a>(ready: &mut Ready<'a>, key: &'a str) {
            ready.insert(key);
        }
        // verus-boundary 9a5006ee3f02a6ed61cd7482790c0abc04094d64f4a2263cc46ad75ae15a67a8 Append one dependent to the native reverse-map vector without reordering or deduplicating.
        fn link<'a>(links: &mut Reverse<'a>, key: &'a str, child: &'a str) {
            links.entry(key).or_default().push(child);
        }
        // verus-boundary b77e2073825cac33695adaa8828b99e847959ee2c849a17b0f695ecc5b96d48e Own the supplied diagnostic name with the same UTF-8 bytes.
        fn own_name(name: &str) -> String {
            name.to_owned()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(diagnostic).is_none(),
        ensures incoming::<G>(g.imports(),child@,deps.deep_view(),old(links).deep_view())==
            match out{Ok(())=>Ok(final(links).deep_view()),Err(e)=>Err(e)},
        out.is_ok()==first_absent(g.imports(),deps.deep_view()).is_none(),
        matches_missing(final(diagnostic),match first_absent(g.imports(),deps.deep_view()) {
            Some(d)=>Some((child@,d)),None=>None,
        }),
    ))]
    fn link_imports<'a, G: OrderGraph>(
        g: &G,
        child: &'a str,
        deps: &'a Vec<String>,
        links: &mut Reverse<'a>,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> Derived<G, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(deps.deep_view().skip(0)==deps.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=deps.len(),incoming::<G>(g.imports(),child@,deps.deep_view().skip(i as int),links.deep_view())
                ==incoming::<G>(g.imports(),child@,deps.deep_view(),old(links).deep_view()),
                first_absent(g.imports(),deps.deep_view().skip(i as int))==first_absent(g.imports(),deps.deep_view()),
                diagnostic.is_none(),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            let dep = &deps[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(deps.deep_view().skip(i as int)[0]==dep@);
                assert(deps.deep_view().skip(i as int).drop_first()==deps.deep_view().skip(i+1));
            }
            if !g.contains(dep) {
                let error = G::missing(dep);
                *diagnostic = Some(GraphDiagnostic::MissingEdge {
                    importer: G::own_name(child),
                    dependency: G::own_name(dep.as_str()),
                });
                return Err(error);
            }
            G::link(links, dep.as_str(), child);
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(diagnostic).is_none(),
        ensures initialized(graph)==match out{Err(e)=>Err(e),Ok((p,r,q))=>Ok((p.deep_view(),r.deep_view(),q.deep_view()))},
        out.is_ok()==>all_known(graph.imports()),
        out matches Ok((p,r,q)) ==> indexing(graph.imports(),Seq::empty(),(p.deep_view(),r.deep_view(),q.deep_view())),
        out.is_ok()==first_missing(graph.imports(),graph.sorted()).is_none(),
        matches_missing(final(diagnostic),first_missing(graph.imports(),graph.sorted())),
    ))]
    fn index_imports<'a, G: OrderGraph>(
        graph: &'a G,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> Derived<G, Indexed<'a>> {
        let mut pending = Counts::new();
        let mut reverse = Reverse::new();
        let mut ready = Ready::new();
        let mut it = graph.rows();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(pending);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(reverse);
            vstd::assert_maps_equal!(pending.deep_view(),Degrees::empty());
            vstd::assert_maps_equal!(reverse.deep_view(),Imports::empty());
            vstd::assert_sets_equal!(ready.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant prepare::<G>(graph.imports(),G::rest(&it),(pending.deep_view(),reverse.deep_view(),ready.deep_view()))==initialized(graph),
                row_names(graph.sorted()).to_set()==graph.imports().dom(),row_names(graph.sorted()).no_duplicates(),
                forall|i:int| 0<=i<graph.sorted().len() ==> graph.imports()[(#[trigger] graph.sorted()[i]).0@]==graph.sorted()[i].1.deep_view(),
                first_missing(graph.imports(),G::rest(&it))==first_missing(graph.imports(),graph.sorted()),
                diagnostic.is_none(),
            decreases G::rest(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let rows: Ghost<GraphRows<'a>> = verus_exec_expr!(Ghost(G::rest(&it)));
            let Some((name, deps)) = G::next(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    checked_rows::<G>(graph.imports(),graph.sorted(),(Map::empty(),Map::empty(),Set::empty()));
                    let empty=(Degrees::empty(),Imports::empty(),Set::<Name>::empty());
                    assert forall|n:Name,c:Name| #[trigger] times(children(empty.1,n),c)==0 by {
                        assert(children(empty.1,n).len()==0);
                    }
                    vstd::assert_sets_equal!(empty.0.dom().union(row_names(graph.sorted()).to_set()),graph.imports().dom());
                    vstd::assert_sets_equal!(empty.2,empty.0.dom().filter(|c:Name|empty.0[c]==0));
                    assert(indexing(graph.imports(),graph.sorted(),empty));
                    prepared_index::<G>(graph.imports(),graph.sorted(),empty,(pending.deep_view(),reverse.deep_view(),ready.deep_view()));
                    assert forall|x:Name| #[trigger] graph.imports().contains_key(x) implies graph.imports()[x].to_set().subset_of(graph.imports().dom()) by {
                        let xs=graph.sorted();
                        assert(row_names(xs).to_set().contains(x));
                        let j=choose|j:int| 0<=j<xs.len() && row_names(xs)[j]==x;
                        assert(xs[j].0@==x);
                    }
                }
                return Ok((pending, reverse, ready));
            };
            G::count(&mut pending, name.as_str(), deps.len());
            if deps.is_empty() {
                G::enqueue(&mut ready, name.as_str());
            }
            let linked = link_imports(graph, name.as_str(), deps, &mut reverse, diagnostic);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(first_missing(graph.imports(),rows@)==
                    match first_absent(graph.imports(),deps.deep_view()) {
                        Some(d)=>Some((name@,d)),
                        None=>first_missing(graph.imports(),G::rest(&it)),
                    });
            }
            linked?;
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    // Rust str order is lexicographic over its UTF-8 bytes.
    pub(crate) open spec fn before(left:Name,right:Name)->bool{
        let a=vstd::utf8::encode_utf8(left);
        let b=vstd::utf8::encode_utf8(right);
        a.is_prefix_of(b) || exists|i:int| 0<=i<a.len() && i<b.len() && (#[trigger] a.take(i))==b.take(i) && a[i]<b[i]
    }
    pub(crate) trait ReadyGraph:OrderGraph{
        spec fn message(s:Name)->Self::Fault;
        spec fn first(ready:Set<Name>)->Name;
        fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::message(msg@);
        fn size(&self)->(n:usize) ensures n==self.imports().dom().len();
        fn pop<'a>(q:&mut Ready<'a>)->(r:Option<&'a str>)
            ensures match r{
                None=>old(q).deep_view().len()==0 && *final(q)==*old(q),
                Some(k)=>k@==Self::first(old(q).deep_view()) && old(q).deep_view().contains(k@) &&
                    (forall|n:Name| #[trigger] old(q).deep_view().contains(n) ==> before(k@,n)) &&
                    final(q).deep_view()==old(q).deep_view().remove(k@),
            };
        fn successors<'a,'b>(rev:&'b Reverse<'a>,name:&str)->(xs:&'b [&'a str])
            ensures xs.deep_view()==children(rev.deep_view(),name@);
        fn counter<'a,'b>(d:&'b mut Counts<'a>,name:&str)->(r:Option<&'b mut usize>)
            ensures match r{
                None=>!old(d).deep_view().contains_key(name@),
                Some(n)=>old(d).deep_view().contains_key(name@) && *n==old(d).deep_view()[name@] &&
                    final(d).deep_view()==old(d).deep_view().insert(name@,*final(n)),
            };
        fn lookup_count(d:&Counts<'_>,name:&str)->(r:Option<usize>)
            ensures r.is_some()==d.deep_view().contains_key(name@),
                r.is_some() ==> r.unwrap()==d.deep_view()[name@];
        fn import_row<'a>(&'a self,name:&str)->(r:&'a Vec<String>)
            requires self.imports().contains_key(name@),
            ensures r.deep_view()==self.imports()[name@];
    }

    type Queue=(Degrees,Set<Name>);
    spec fn blocked(d:Degrees)->Set<Name>{
        d.dom().filter(|x:Name|d[x]>0)
    }
    spec fn work(d:Degrees,q:Set<Name>)->nat{blocked(d).len()+q.len()}
    spec fn forwarded<G:ReadyGraph>(d:Degrees,q:Set<Name>,xs:Seq<Name>)->Derived<G,Queue>
        decreases xs.len()
    {
        if xs.len()==0{Ok((d,q))}
        else {
            let x=xs[0];
            if !d.contains_key(x){Err(G::message("missing node"@))}
            else if d[x]==0 {Err(G::message("duplicate dependency"@))}
            else {forwarded::<G>(d.insert(x,(d[x]-1) as usize),if d[x]==1 {q.insert(x)}else{q},xs.drop_first())}
        }
    }

    // Repeated imports remain repeated reverse edges. A child can move
    // from a positive count to the ready set only on its last decrement.
    proof fn forward_bound<G:ReadyGraph>(d:Degrees,q:Set<Name>,xs:Seq<Name>)
        ensures match forwarded::<G>(d,q,xs){
            Err(_)=>true,
            Ok((after,ready))=>work(after,ready)<=work(d,q),
        }
        decreases xs.len()
    {
        if xs.len()>0 && d.contains_key(xs[0]) && d[xs[0]]>0 {
            let x=xs[0];
            let d2=d.insert(x,(d[x]-1) as usize);
            let q2=if d[x]==1 {q.insert(x)}else{q};
            forward_bound::<G>(d2,q2,xs.drop_first());
            if d[x]==1 {
                vstd::assert_sets_equal!(blocked(d2),blocked(d).remove(x));
                assert(blocked(d).contains(x));
            } else {
                vstd::assert_sets_equal!(blocked(d2),blocked(d));
            }
        }
    }

    proof fn counts_after<G:ReadyGraph>(d:Degrees,q:Set<Name>,xs:Seq<Name>,end:Queue,c:Name)
        requires forwarded::<G>(d,q,xs)==Ok(end),
        ensures end.0.dom()==d.dom(),
            d.contains_key(c) ==> end.0[c]+times(xs,c)==d[c],
            end.1.contains(c)==(q.contains(c) || (d.contains_key(c) && d[c]>0 && end.0[c]==0)),
        decreases xs.len()
    {
        if xs.len()>0{
            let x=xs[0];
            let d2=d.insert(x,(d[x]-1) as usize);
            let q2=if d[x]==1 {q.insert(x)}else{q};
            counts_after::<G>(d2,q2,xs.drop_first(),end,c);
            vstd::assert_sets_equal!(d2.dom(),d.dom());
        }
    }
    // This condition justifies each targets[dependency] in keyed_targets.
    pub(crate) open spec fn precedence(g:Imports,names:Seq<Name>)->bool {
        &&& names.no_duplicates()
        &&& forall|i:int| 0<=i<names.len() ==> {
            let n=#[trigger] names[i];
            g.contains_key(n) && g[n].to_set().subset_of(names.take(i).to_set())
        }
    }
    spec fn progress(g:Imports,d:Degrees,q:Set<Name>,order:Seq<Name>)->bool{
        let done=order.to_set();
        &&& d.dom()==g.dom()
        &&& done.subset_of(d.dom())
        &&& precedence(g,order)
        &&& q==d.dom().filter(|n:Name| d[n]==0 && !done.contains(n))
        &&& forall|n:Name| #[trigger] d.contains_key(n) ==> d[n]==waiting(g[n],done) && (done.contains(n) ==> d[n]==0)
    }

    proof fn order_start(g:Imports,d:Degrees,r:Imports,q:Set<Name>)
        requires indexing(g,Seq::empty(),(d,r,q)),
        ensures progress(g,d,q,Seq::empty()),reverse_counts(g,g.dom(),r),
    {
        vstd::assert_sets_equal!(d.dom(),g.dom());
        let empty=Seq::<Name>::empty();
        empty.unique_seq_to_set();
        vstd::assert_sets_equal!(q,d.dom().filter(|n:Name| d[n]==0 && !empty.to_set().contains(n)));
        assert forall|n:Name| #[trigger] d.contains_key(n) implies d[n]==waiting(g[n],empty.to_set()) by {
            assert(empty.to_set().len()==0);
            waits(g[n],empty.to_set(),n);
        }
    }
    proof fn order_step<G:ReadyGraph>(g:Imports,d:Degrees,links:Imports,q:Set<Name>,order:Seq<Name>,x:Name,end:Queue)
        requires progress(g,d,q,order),reverse_counts(g,g.dom(),links),q.contains(x),
            forwarded::<G>(d,q.remove(x),children(links,x))==Ok(end),
        ensures progress(g,end.0,end.1,order.push(x)),
    {
        let done=order.to_set();
        assert(d.contains_key(x) && d[x]==0 && !done.contains(x));
        waits(g[x],done,x);
        order.lemma_push_to_set_commute(x);
        let next=order.push(x);
        assert(next.no_duplicates());
        assert forall|i:int| 0<=i<next.len() implies {
            let n=#[trigger] next[i];
            g.contains_key(n) && g[n].to_set().subset_of(next.take(i).to_set())
        } by {
            if i<order.len(){assert(next.take(i)==order.take(i));assert(next[i]==order[i]);}
            else{assert(next[i]==x);assert(next.take(i)==order);}
        }
        let row=children(links,x);
        counts_after::<G>(d,q.remove(x),row,end,x);
        assert forall|n:Name| #[trigger] end.0.contains_key(n) implies end.0[n]==waiting(g[n],next.to_set()) &&
            (next.to_set().contains(n) ==> end.0[n]==0) by {
            counts_after::<G>(d,q.remove(x),row,end,n);
            assert(d.contains_key(n));
            assert(times(row,n)==times(g[n],x));
            waits(g[n],done,x);
        }
        vstd::assert_sets_equal!(end.1,end.0.dom().filter(|n:Name|end.0[n]==0 && !next.to_set().contains(n)),n=>{
            counts_after::<G>(d,q.remove(x),row,end,n);
            if done.contains(n){assert(d.contains_key(n) && d[n]==0);}
        });
    }

    // The second component identifies the original exhausted-queue cycle branch.
    spec fn drained<G:ReadyGraph>(links:Imports,expected:nat,d:Degrees,q:Set<Name>,order:Seq<Name>)->(Derived<G,Seq<Name>>,bool)
        decreases work(d,q)
        via drain_terminates::<G>
    {
        if q.len()==0 {
            if order.len()==expected {(Ok(order),false)} else {(Err(G::message("cycle in compiler dependencies"@)),true)}
        } else {
            let n=G::first(q);
            if !q.contains(n){(Err(G::message("missing node"@)),false)}
            else {match forwarded::<G>(d,q.remove(n),children(links,n)){
                Err(e)=>(Err(e),false),
                Ok((counts,ready))=>drained::<G>(links,expected,counts,ready,order.push(n)),
            }}
        }
    }
    #[via_fn]
    proof fn drain_terminates<G:ReadyGraph>(links:Imports,expected:nat,d:Degrees,q:Set<Name>,order:Seq<Name>){
        let n=G::first(q);
        if q.contains(n){forward_bound::<G>(d,q.remove(n),children(links,n));}
    }
    pub(crate) closed spec fn derived<G:ReadyGraph>(graph:&G)->Derived<G,Seq<Name>>{
        match initialized(graph){
            Err(e)=>Err(e),
            Ok((d,links,q))=>drained::<G>(links,graph.imports().dom().len(),d,q,Seq::empty()).0,
        }
    }
    spec fn order_cycles<G:ReadyGraph>(graph:&G)->bool {
        match initialized(graph) {
            Err(_)=>false,
            Ok((d,links,q))=>drained::<G>(links,graph.imports().dom().len(),d,q,Seq::empty()).1,
        }
    }
    spec fn order_issue<G:ReadyGraph>(graph:&G,issue:&Option<GraphDiagnostic>)->bool {
        match initialized(graph) {
            Err(_)=>matches_missing(issue,first_missing(graph.imports(),graph.sorted())),
            Ok(_)=>{
                if order_cycles(graph) {
                    match issue {
                        Some(GraphDiagnostic::Cycle { path })=>closed_path(graph.imports(),path.deep_view()),
                        _=>false,
                    }
                } else {issue.is_none()}
            },
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait ReadyGraph: OrderGraph {
        fn error(msg: &'static str) -> Self::Fault;
        fn size(&self) -> usize;
        fn pop<'a>(q: &mut Ready<'a>) -> Option<&'a str>;
        fn successors<'a, 'b>(rev: &'b Reverse<'a>, name: &str) -> &'b [&'a str];
        fn counter<'a, 'b>(d: &'b mut Counts<'a>, name: &str) -> Option<&'b mut usize>;
        fn lookup_count(d: &Counts<'_>, name: &str) -> Option<usize>;
        fn import_row<'a>(&'a self, name: &str) -> &'a Vec<String>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl ReadyGraph for BTreeMap<String, Vec<String>> {
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Convert the supplied static failure text into the original boxed Rust error.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary c6c327bcde750731057b1d3e75fe2624926ba88d04ee95beab6a12481020b407 Read the number of rows in the native BTreeMap.
        fn size(&self) -> usize {
            self.len()
        }
        // verus-boundary f019aca61cde74e8831f4a719a323b34f489b107eb708d432e460324fa8ec5ba Observe BTreeSet::pop_first on borrowed strings, returning and removing the smallest name in Rust string order.
        fn pop<'a>(q: &mut Ready<'a>) -> Option<&'a str> {
            q.pop_first()
        }
        // verus-boundary d321a850771da0872bc750d98ffb712702934bb44a582514d69c2ebdc3266301 Borrow the existing reverse-map vector as a slice, or the empty slice on a missing entry.
        fn successors<'a, 'b>(rev: &'b Reverse<'a>, name: &str) -> &'b [&'a str] {
            rev.get(name).map(Vec::as_slice).unwrap_or_default()
        }
        // verus-boundary ab93725c59cb222aa979336f52725b5d3b142f3c2c08c90ae0601fc6a7fd6294 Borrow the mutable usize stored for this name using the standard BTreeMap string lookup.
        fn counter<'a, 'b>(d: &'b mut Counts<'a>, name: &str) -> Option<&'b mut usize> {
            d.get_mut(name)
        }
        // verus-boundary 62934e851ebefc44af1d661390c6b98433f89c693f236d8ad15394e5bacfada5 Read a borrowed-name entry of the native BTreeMap without modifying it.
        fn lookup_count(d: &Counts<'_>, name: &str) -> Option<usize> {
            d.get(name).copied()
        }
        // verus-boundary a0decbc95948a425504ce05c503f28e99e464737e01c1afae162a907cfdf5a4c Borrow the native row for a name already proved to exist.
        fn import_row<'a>(&'a self, name: &str) -> &'a Vec<String> {
            &self[name]
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn walk_edges(g:Imports,xs:Seq<Name>)->bool {
        forall|i:int| 0<=i && i+1<xs.len() ==>
            g.contains_key(#[trigger] xs[i]) && g[xs[i]].to_set().contains(xs[i+1])
    }

    spec fn closed_path(g:Imports,xs:Seq<Name>)->bool {
        &&& xs.len()>=2
        &&& xs[0]==xs.last()
        &&& xs.drop_last().no_duplicates()
        &&& walk_edges(g,xs)
    }

    spec fn has_blocked_dep(d:Degrees,xs:Seq<Name>)->bool {
        exists|i:int| 0<=i<xs.len() && blocked(d).contains(#[trigger] xs[i])
    }

    spec fn residual(g:Imports,d:Degrees)->bool {
        &&& d.dom()==g.dom()
        &&& forall|n:Name| #[trigger] blocked(d).contains(n) ==> has_blocked_dep(d,g[n])
    }

    proof fn still_waiting(xs:Seq<Name>,done:Set<Name>)
        ensures waiting(xs,done)>0 ==> exists|i:int| 0<=i<xs.len() && !done.contains(#[trigger] xs[i]),
        decreases xs.len(),
    {
        if waiting(xs,done)>0 {
            assert(xs.len()>0);
            if done.contains(xs[0]) {
                let rest=xs.drop_first();
                still_waiting(rest,done);
                let i=choose|i:int| 0<=i<rest.len() && !done.contains(#[trigger] rest[i]);
                assert(xs[i+1]==rest[i]);
                assert(0<=i+1<xs.len() && !done.contains(xs[i+1]));
            } else {
                assert(!done.contains(xs[0]));
            }
        }
    }

    proof fn residual_after_drain(g:Imports,d:Degrees,q:Set<Name>,order:Seq<Name>)
        requires all_known(g),progress(g,d,q,order),q.len()==0,
            order.len()!=g.dom().len(),
        ensures residual(g,d),!blocked(d).is_empty(),
    {
        let done=order.to_set();
        assert(q.is_empty());
        assert forall|n:Name| #[trigger] d.contains_key(n) implies
            blocked(d).contains(n)==!done.contains(n) by {
            if d[n]==0 && !done.contains(n) { assert(q.contains(n)); }
        }
        order.unique_seq_to_set();
        if blocked(d).is_empty() {
            vstd::assert_sets_equal!(done,g.dom());
        }
        assert forall|n:Name| #[trigger] blocked(d).contains(n) implies has_blocked_dep(d,g[n]) by {
            let xs=g[n];
            assert(waiting(xs,done)>0);
            still_waiting(xs,done);
            let i=choose|i:int| 0<=i<xs.len() && !done.contains(#[trigger] xs[i]);
            assert(xs.to_set().contains(xs[i]));
            assert(g.contains_key(xs[i]));
            assert(blocked(d).contains(xs[i]));
        }
    }

    proof fn close_walk(g:Imports,xs:Seq<Name>,last:Name,start:int,owned:Seq<Name>)
        requires
            0<=start<xs.len(),xs[start]==last,xs.no_duplicates(),
            walk_edges(g,xs.push(last)),owned==xs.skip(start).push(last),
        ensures closed_path(g,owned),
    {
        let full=xs.push(last);
        vstd::assert_seqs_equal!(owned,full.skip(start));
        assert(owned.len()>=2);
        assert(owned[0]==xs[start]);
        assert(owned.last()==last);
        vstd::assert_seqs_equal!(owned.drop_last(),xs.skip(start));
        assert(owned.drop_last().no_duplicates()) by {
            let body=owned.drop_last();
            assert forall|i:int,j:int| 0<=i<body.len() && 0<=j<body.len() && i!=j implies body[i]!=body[j] by {
                assert(body[i]==owned[i] && body[j]==owned[j]);
                assert(owned[i]==xs[start+i]);
                assert(owned[j]==xs[start+j]);
            }
        }
        assert(walk_edges(g,owned)) by {
            assert forall|i:int| 0<=i && i+1<owned.len() implies
                g.contains_key(#[trigger] owned[i]) && g[owned[i]].to_set().contains(owned[i+1]) by {
                assert(full[start+i]==owned[i]);
                assert(full[start+i+1]==owned[i+1]);
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==blocked(d.deep_view()).contains(name@)))]
    fn is_blocked<G: ReadyGraph>(d: &Counts<'_>, name: &str) -> bool {
        match G::lookup_count(d, name) {
            Some(count) => count > 0,
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires d.deep_view().dom()==graph.imports().dom(),!blocked(d.deep_view()).is_empty(),
        ensures out.is_some(),blocked(d.deep_view()).contains(out.unwrap()@),
    ))]
    fn first_blocked<'a, G: ReadyGraph>(graph: &'a G, d: &Counts<'_>) -> Option<&'a str> {
        let mut it = graph.rows();
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant !row_names(G::rest(&it)).to_set().intersect(blocked(d.deep_view())).is_empty(),
            decreases G::rest(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let rows: Ghost<GraphRows<'a>> = verus_exec_expr!(Ghost(G::rest(&it)));
            let Some((key, _)) = G::next(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {assert(row_names(rows@).len()==0);}
                return None;
            };
            let name = key.as_str();
            if is_blocked::<G>(d, name) {
                return Some(name);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let before=row_names(rows@);
                let after=row_names(G::rest(&it));
                assert(before[0]==name@);
                assert(after==before.drop_first());
                let node=before.to_set().intersect(blocked(d.deep_view())).choose();
                let i=choose|i:int| 0<=i<before.len() && before[i]==node;
                assert(i>0);
                assert(after[i-1]==node);
                assert(after.to_set().intersect(blocked(d.deep_view())).contains(node));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires has_blocked_dep(d.deep_view(),deps.deep_view()),
        ensures out.is_some(),blocked(d.deep_view()).contains(out.unwrap()@),
            deps.deep_view().to_set().contains(out.unwrap()@),
    ))]
    fn first_blocked_dep<'a, G: ReadyGraph>(deps: &'a Vec<String>, d: &Counts<'_>) -> Option<&'a str> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=deps.len(),forall|j:int| 0<=j<i ==> !blocked(d.deep_view()).contains(#[trigger] deps.deep_view()[j]),
                has_blocked_dep(d.deep_view(),deps.deep_view()),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            let name = deps[i].as_str();
            if is_blocked::<G>(d, name) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let xs=deps.deep_view();
                    assert(xs[i as int]==name@);
                    assert(xs.contains(name@));
                    assert(xs.to_set().contains(name@));
                }
                return Some(name);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let xs=deps.deep_view();
            let j=choose|j:int| 0<=j<xs.len() && blocked(d.deep_view()).contains(#[trigger] xs[j]);
            assert(j<i);
        }
        None
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires start<walk.len(),
        ensures out.deep_view()==walk.deep_view().skip(start as int).push(last@),
    ))]
    fn own_cycle_suffix<G: ReadyGraph>(walk: &Vec<&str>, start: usize, last: &str) -> Vec<String> {
        let mut path = Vec::new();
        let mut i = start;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant start<=i<=walk.len(),path.deep_view()==walk.deep_view().subrange(start as int,i as int),
            decreases walk.len()-i,
        ))]
        while i < walk.len() {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(path.deep_view()));
            path.push(G::own_name(walk[i]));
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(path.deep_view(),before@.push(walk.deep_view()[i as int]));
                vstd::assert_seqs_equal!(path.deep_view(),walk.deep_view().subrange(start as int,i+1));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        let suffix: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(path.deep_view()));
        path.push(G::own_name(last));
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(path.deep_view(),suffix@.push(last@));}
        path
    }

    // An exhausted Kahn queue leaves each blocked vertex with a blocked import.
    // A repeated name identifies the cycle suffix, even if the walk began off it.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires residual(graph.imports(),d.deep_view()),!blocked(d.deep_view()).is_empty(),
        ensures closed_path(graph.imports(),out.deep_view()),
    ))]
    fn cycle_path<G: ReadyGraph>(graph: &G, d: &Counts<'_>) -> Vec<String> {
        let mut name = first_blocked(graph, d).unwrap();
        let mut positions = Counts::new();
        let mut walk = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(positions);
            vstd::assert_maps_equal!(positions.deep_view(),Degrees::empty());
            assert(walk.deep_view()==Seq::<Name>::empty());
            vstd::assert_sets_equal!(walk.deep_view().to_set(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant residual(graph.imports(),d.deep_view()),
                blocked(d.deep_view()).contains(name@),
                positions.deep_view().dom()==walk.deep_view().to_set(),
                positions.deep_view().dom().subset_of(blocked(d.deep_view())),
                walk.deep_view().no_duplicates(),walk_edges(graph.imports(),walk.deep_view().push(name@)),
                forall|i:int| 0<=i<walk.len() ==> positions.deep_view()[#[trigger] walk.deep_view()[i]]==i,
            decreases blocked(d.deep_view()).difference(positions.deep_view().dom()).len(),
        ))]
        loop {
            if let Some(start) = G::lookup_count(&positions, name) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let xs=walk.deep_view();
                    assert(xs.to_set().contains(name@));
                    let i=choose|i:int| 0<=i<xs.len() && xs[i]==name@;
                    assert(i==start);
                }
                let path = own_cycle_suffix::<G>(&walk, start, name);
                #[cfg(verus_keep_ghost)]
                proof! {close_walk(graph.imports(),walk.deep_view(),name@,start as int,path.deep_view());}
                return path;
            }
            let i = walk.len();
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<Name>,Degrees)> = verus_exec_expr!(Ghost((walk.deep_view(),positions.deep_view())));
            G::count(&mut positions, name, i);
            walk.push(name);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(graph.imports().contains_key(name@));
                assert(has_blocked_dep(d.deep_view(),graph.imports()[name@]));
            }
            let dep = first_blocked_dep::<G>(graph.import_row(name), d).unwrap();
            #[cfg(verus_keep_ghost)]
            proof! {
                let xs=walk.deep_view();
                let left=blocked(d.deep_view()).difference(before@.1.dom());
                assert(!before@.0.to_set().contains(name@));
                vstd::assert_seqs_equal!(xs,before@.0.push(name@));
                before@.0.lemma_push_to_set_commute(name@);
                assert(xs.no_duplicates());
                assert forall|j:int| 0<=j<xs.len() implies positions.deep_view()[#[trigger] xs[j]]==j by {
                    if j<i {assert(xs[j]==before@.0[j] && xs[j]!=name@);}
                    else {assert(xs[j]==name@);}
                }
                vstd::assert_sets_equal!(blocked(d.deep_view()).difference(positions.deep_view().dom()),left.remove(name@));
                assert(left.contains(name@));
                let extended=xs.push(dep@);
                assert(walk_edges(graph.imports(),extended)) by {
                    assert forall|j:int| 0<=j && j+1<extended.len() implies
                        graph.imports().contains_key(#[trigger] extended[j])
                            && graph.imports()[extended[j]].to_set().contains(extended[j+1]) by {
                        if j+1<xs.len() {
                            assert(extended[j]==xs[j] && extended[j+1]==xs[j+1]);
                        } else {
                            assert(extended[j]==name@ && extended[j+1]==dep@);
                        }
                    }
                }
            }
            name = dep;
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        forwarded::<G>(old(pending).deep_view(),old(ready).deep_view(),xs.deep_view())==
            match out{Err(e)=>Err(e),Ok(())=>Ok((final(pending).deep_view(),final(ready).deep_view()))},
        out.is_ok()==>work(final(pending).deep_view(),final(ready).deep_view())<=work(old(pending).deep_view(),old(ready).deep_view()),
    ))]
    fn forward_imports<'a, G: ReadyGraph>(
        pending: &mut Counts<'a>,
        ready: &mut Ready<'a>,
        xs: &[&'a str],
    ) -> Derived<G, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs.deep_view().skip(0)==xs.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),forwarded::<G>(pending.deep_view(),ready.deep_view(),xs.deep_view().skip(i as int))==
                forwarded::<G>(old(pending).deep_view(),old(ready).deep_view(),xs.deep_view()),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            let dependent = xs[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs.deep_view().skip(i as int)[0]==dependent@);
                assert(xs.deep_view().skip(i as int).drop_first()==xs.deep_view().skip(i+1));
            }
            let Some(count) = G::counter(pending, dependent) else {
                return Err(G::error("missing node"));
            };
            let Some(next) = satisfy(*count) else {
                return Err(G::error("duplicate dependency"));
            };
            *count = next;
            if *count == 0 {
                G::enqueue(ready, dependent);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {forward_bound::<G>(old(pending).deep_view(),old(ready).deep_view(),xs.deep_view());}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        derived(graph)==match out{Err(e)=>Err(e),Ok(xs)=>Ok(xs.deep_view())},
        out matches Ok(xs) ==> all_known(graph.imports()) && xs@.len()==graph.imports().dom().len()
            && precedence(graph.imports(),xs.deep_view()) && xs.deep_view().to_set()==graph.imports().dom(),
    ))]
    pub(crate) fn dependency_order<G: ReadyGraph>(graph: &G) -> Derived<G, Vec<&str>> {
        dependency_order_with_diagnostic(graph, &mut None)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(diagnostic).is_none(),
        ensures derived(graph)==match out{Err(e)=>Err(e),Ok(xs)=>Ok(xs.deep_view())},
        out matches Ok(xs) ==> all_known(graph.imports()) && xs@.len()==graph.imports().dom().len()
            && precedence(graph.imports(),xs.deep_view()) && xs.deep_view().to_set()==graph.imports().dom(),
        order_issue(graph,final(diagnostic)),out.is_ok() ==> final(diagnostic).is_none(),
    ))]
    fn dependency_order_with_diagnostic<'a, G: ReadyGraph>(
        graph: &'a G,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> Derived<G, Vec<&'a str>> {
        let (mut pending, reverse, mut ready) = index_imports(graph, diagnostic)?;
        let mut order = Vec::with_capacity(graph.size());
        #[cfg(verus_keep_ghost)]
        proof! {assert(order.deep_view()==Seq::<Name>::empty());
        order_start(graph.imports(),pending.deep_view(),reverse.deep_view(),ready.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant all_known(graph.imports()),progress(graph.imports(),pending.deep_view(),ready.deep_view(),order.deep_view()),
                reverse_counts(graph.imports(),graph.imports().dom(),reverse.deep_view()),
                initialized(graph).is_ok(),diagnostic.is_none(),
                drained::<G>(reverse.deep_view(),graph.imports().dom().len(),pending.deep_view(),ready.deep_view(),order.deep_view())
                    ==(derived(graph),order_cycles(graph)),
            decreases work(pending.deep_view(),ready.deep_view()),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let state: Ghost<Queue> =
                verus_exec_expr!(Ghost((pending.deep_view(), ready.deep_view())));
            let Some(name) = G::pop(&mut ready) else {
                if !closed(graph.size(), order.len()) {
                    let error = G::error("cycle in compiler dependencies");
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        residual_after_drain(graph.imports(),pending.deep_view(),ready.deep_view(),order.deep_view());
                    }
                    *diagnostic = Some(GraphDiagnostic::Cycle {
                        path: cycle_path(graph, &pending),
                    });
                    return Err(error);
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    order.deep_view().unique_seq_to_set();
                    vstd::set_lib::lemma_subset_equality(order.deep_view().to_set(),graph.imports().dom());
                }
                return Ok(order);
            };
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(order.deep_view()));
            order.push(name);
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(order.deep_view(),prior@.push(name@));}
            forward_imports::<G>(&mut pending, &mut ready, G::successors(&reverse, name))?;
            #[cfg(verus_keep_ghost)]
            proof! {order_step::<G>(graph.imports(),state@.0,reverse.deep_view(),state@.1,prior@,name@,(pending.deep_view(),ready.deep_view()));}
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn inherits(deps:Seq<Name>,seen:Set<Name>)->bool
        decreases deps.len()
    {
        deps.len()>0 && (seen.contains(deps[0]) || inherits(deps.drop_first(),seen))
    }
    spec fn registrations(g:Imports,order:Seq<Name>,seen:Set<Name>)->Set<Name>
        decreases order.len()
    {
        if order.len()==0{seen}
        else{
            let n=order[0];
            let mark=n=="LeanInformationAuditInterface.Contract.Catalog"@ ||
                n=="LeanInformationAuditInterface.Contract.Registration"@ || inherits(g[n],seen);
            registrations(g,order.drop_first(),if mark{seen.insert(n)}else{seen})
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==inherits(deps.deep_view(),seen.deep_view())))]
    fn inherited_report<V: ScopeData>(deps: &Vec<String>, seen: &Ready<'_>) -> bool {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(deps.deep_view().skip(0)==deps.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=deps.len(),inherits(deps.deep_view().skip(i as int),seen.deep_view())==inherits(deps.deep_view(),seen.deep_view()),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(deps.deep_view().skip(i as int)[0]==deps@[i as int]@);
                assert(deps.deep_view().skip(i as int).drop_first()==deps.deep_view().skip(i+1));
            }
            if V::is_registered(seen, deps[i].as_str()) {
                return true;
            }
            i += 1;
        }
        false
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        match derived(graph){
            Err(e)=>out==Err(e),
            Ok(order)=>out matches Ok(seen) && seen.deep_view()==registrations(graph.imports(),order,Set::empty()),
        },
    ))]
    fn report_registrations<V: ScopeData>(graph: &V::Graph) -> KeyResult<V, Ready<'_>> {
        let mut seen = Ready::new();
        let order = dependency_order(graph)?;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(seen.deep_view(),Set::<Name>::empty());
            assert(order.deep_view().skip(0)==order.deep_view());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=order.len(),derived(graph)==Ok(order.deep_view()),order.deep_view().to_set()==graph.imports().dom(),
                registrations(graph.imports(),order.deep_view().skip(i as int),seen.deep_view())==
                    registrations(graph.imports(),order.deep_view(),Set::empty()),
            decreases order.len()-i,
        ))]
        while i < order.len() {
            let name = order[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(order.deep_view()[i as int]==name@);
                assert(order.deep_view().to_set().contains(name@));
                assert(order.deep_view().skip(i as int)[0]==name@);
                assert(order.deep_view().skip(i as int).drop_first()==order.deep_view().skip(i+1));
            }
            if may_register(
                name == "LeanInformationAuditInterface.Contract.Catalog",
                name == "LeanInformationAuditInterface.Contract.Registration",
                inherited_report::<V>(V::dependencies(graph, name), &seen),
            ) {
                V::Graph::enqueue(&mut seen, name);
            }
            i += 1;
        }
        Ok(seen)
    }
    type DependencyIter<'a, 'b> = std::collections::btree_set::Iter<'a, &'b str>;
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn in_name_order(xs:Seq<Name>,names:Set<Name>)->bool{
        &&& xs.to_set()==names
        &&& xs.no_duplicates()
        &&& forall|i:int,j:int| 0<=i<j<xs.len() ==> before(#[trigger] xs[i],#[trigger] xs[j])
    }
    spec fn wire_keys(keys:Seq<(&str,&str)>)->Seq<(Name,Name)>{
        keys.map_values(|p:(&str,&str)|(p.0@,p.1@))
    }
    spec fn key_pairs<V:ScopeData>(targets:&V,names:Seq<Name>,pairs:Seq<(Name,Name)>)->KeyResult<V,Seq<(Name,Name)>>
        decreases names.len()
    {
        if names.len()==0{Ok(pairs)}
        else{match targets.member(names[0]){
            None=>Err(V::unknown_dependency(names[0])),
            Some(row)=>match row.at("key"@).as_name(){
                None=>Err(V::Graph::message("missing compiler key"@)),
                Some(key)=>key_pairs(targets,names.drop_first(),pairs.push((names[0],key@))),
            },
        }}
    }
    spec fn projected_key<V:ScopeData>(targets:&V,name:Name,utility:&V,names:Set<Name>)->KeyResult<V,String>{
        match key_pairs(targets,V::ordered_names(names),Seq::empty()){
            Err(e)=>Err(e),
            Ok(keys)=>V::report_input_json("report-v1"@,name,"stratalint-raw-lean-report-v4"@,*utility,keys).digest(),
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        in_name_order(V::ordered_names(deps.deep_view()),deps.deep_view()),
        out==projected_key(targets,name@,utility,deps.deep_view()),
    ))]
    fn report_key<V: ScopeData>(
        targets: &V,
        name: &str,
        utility: &V,
        deps: &Ready<'_>,
    ) -> KeyResult<V, String> {
        let mut keys: Vec<(&str, &str)> = Vec::new();
        let mut it = V::dependency_iter(deps);
        #[cfg(verus_keep_ghost)]
        proof! {assert(wire_keys(keys@)==Seq::<(Name,Name)>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant in_name_order(V::ordered_names(deps.deep_view()),deps.deep_view()),
                key_pairs(targets,V::unread_deps(&it),wire_keys(keys@))==key_pairs(targets,V::ordered_names(deps.deep_view()),Seq::empty()),
            decreases V::unread_deps(&it).len(),
        ))]
        loop {
            let Some(n) = V::next_dependency(&mut it) else {
                return V::report_wire(
                    "report-v1",
                    name,
                    "stratalint-raw-lean-report-v4",
                    utility,
                    &keys,
                )
                .hash();
            };
            let Some(compiler) = targets.entry(n) else {
                return Err(V::unknown_report_input(n));
            };
            let Some(k) = compiler.field("key").label() else {
                return Err(V::Graph::error("missing compiler key"));
            };
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<(Name, Name)>> = verus_exec_expr!(Ghost(wire_keys(keys@)));
            keys.push((n, k));
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(wire_keys(keys@),prev@.push((n@,k@)));}
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    type ProjectedRow<V>=(KeyResult<V,V>,TargetMap<V>);
    spec fn bound_report<V:ScopeData>(targets:&V,name:Name,row:V,utility:&V,deps:Set<Name>,empty:TargetMap<V>)->ProjectedRow<V>{
        match projected_key(targets,name,utility,deps){
            Err(e)=>(Err(e),empty),
            Ok(key)=>{
                let report=row.put("key"@,V::null_value()).put("compiler_input"@,*row.at("key"@))
                    .put("key"@,V::key_string(key@)).put("report_inputs"@,V::names_array(V::ordered_names(deps)));
                (Ok(report),empty)
            }
        }
    }
    spec fn bind_registry<V:ScopeData>(targets:&V,name:Name,row:V,utility:&V,deps:Set<Name>,registered:Set<Name>,empty:TargetMap<V>)->ProjectedRow<V>{
        let registry="LeanInformationAudit.TemplateEnrollment"@;
        if registered.contains(name) && !deps.contains(registry){
            match projected_key(targets,name,utility,deps){
                Err(e)=>(Err(e),empty),
                Ok(key)=>bound_report(targets,name,row,utility,deps.insert(registry),
                    empty.insert(name,V::empty_projection(key@,V::ordered_names(deps)))),
            }
        }else{bound_report(targets,name,row,utility,deps,empty)}
    }
    spec fn report_at<V:ScopeData>(targets:&V,utilities:&V,registered:Set<Name>,name:Name,path:&V,empty:TargetMap<V>)->ProjectedRow<V>{
        match targets.member(name){
            None=>(Err(V::Graph::message("unknown report target"@)),empty),
            Some(row)=>match path.as_name(){
                None=>(Err(V::Graph::message("invalid report path"@)),empty),
                Some(p)=>{
                    let utility=utilities.at(p@);
                    let deps=Set::empty().insert(name);
                    if utility.json_null(){bind_registry(targets,name,*row,utility,deps,registered,empty)}
                    else{match utility.at("claimModule"@).as_name(){
                        None=>(Err(V::Graph::message("missing claim module"@)),empty),
                        Some(c)=>bind_registry(targets,name,*row,utility,deps.insert(c@),registered,empty),
                    }}
                }
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        (out,V::target_map(final(empty)))==report_at(targets,utilities,registered.deep_view(),name@,path,V::target_map(old(empty))),
    ))]
    fn project_row<'a, V: ScopeData>(
        targets: &V,
        utilities: &V,
        registered: &Ready<'_>,
        name: &'a str,
        path: &V,
        empty: &mut Targets<'a, V>,
    ) -> KeyResult<V, V> {
        let registry = "LeanInformationAudit.TemplateEnrollment";
        let Some(target) = targets.entry(name) else {
            return Err(V::Graph::error("unknown report target"));
        };
        let mut row = target.duplicate_json();
        let Some(path) = path.label() else {
            return Err(V::Graph::error("invalid report path"));
        };
        let utility = utilities.field(path);
        let mut deps = Ready::new();
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(deps.deep_view(),Set::<Name>::empty());}
        V::Graph::enqueue(&mut deps, name);
        if !utility.null() {
            let Some(claim) = utility.field("claimModule").label() else {
                return Err(V::Graph::error("missing claim module"));
            };
            V::Graph::enqueue(&mut deps, claim);
        }
        if needs_registry(
            V::is_registered(registered, name),
            V::is_registered(&deps, registry),
        ) {
            // Only producer-checked empty input projections can use this alternative.
            let key = report_key(targets, name, utility, &deps)?;
            V::put_target(empty, name, V::empty_projection_json(&key, &deps));
            V::Graph::enqueue(&mut deps, registry);
        }
        let compiler_input = row.take_json("key");
        *row.edit_json("compiler_input") = compiler_input;
        let key = report_key(targets, name, utility, &deps)?;
        *row.edit_json("key") = V::key_json(&key);
        *row.edit_json("report_inputs") = V::dependency_json(&deps);
        Ok(row)
    }
    #[cfg(not(verus_keep_ghost))]
    type ObjectIter<'a> = serde_json::map::Iter<'a>;
    #[cfg(verus_keep_ghost)]
    verus! {struct ObjectIter<'a>{names:Ghost<Seq<&'a str>>}}
    enum SourceRows<'a, V> {
        Scope(RowIter<'a, V>),
        Projection(ObjectIter<'a>),
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn source_rows<'a,V:ScopeData>(items:&SourceRows<'a,V>)->InputPairs<'a,V>{
        match items{SourceRows::Scope(it)=>V::inputs_left(it),SourceRows::Projection(it)=>V::object_left(it)}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures match out{
        None=>source_rows(old(items)).len()==0,
        Some(p)=>source_rows(old(items)).len()>0 && p==source_rows(old(items))[0] &&
            source_rows(final(items))==source_rows(old(items)).drop_first(),
    }))]
    fn next_source<'a, V: ScopeData>(items: &mut SourceRows<'a, V>) -> Option<(&'a String, &'a V)> {
        match items {
            SourceRows::Scope(it) => V::next_row(it),
            SourceRows::Projection(it) => V::next_object(it),
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn projection_items<V:ScopeData>(targets:&V,utilities:&V,registered:Set<Name>,items:InputPairs<V>,
                reports:TargetMap<V>,empty:TargetMap<V>)->KeyResult<V,V>
        decreases items.len()
    {
        if items.len()==0{Ok(V::report_output(reports,empty))}else{
            let (name,path)=items[0];
            let (result,next)=report_at(targets,utilities,registered,name@,path,empty);
            match result{
                Err(e)=>Err(e),
                Ok(row)=>projection_items(targets,utilities,registered,items.drop_first(),reports.insert(name@,row),next),
            }
        }
    }
    spec fn projection_graph<V:ScopeData>(targets:&V,utilities:&V,items:InputPairs<V>,graph:V::Graph,out:KeyResult<V,V>)->bool{
        match derived(&graph){
            Err(e)=>out==Err(e),
            Ok(order)=>out==projection_items(targets,utilities,registrations(graph.imports(),order,Set::empty()),items,Map::empty(),Map::empty()),
        }
    }
    spec fn checked_projection<V:ScopeData>(targets:&V,utilities:&V,items:InputPairs<V>,g:Imports,out:KeyResult<V,V>)->bool{
        exists|graph:V::Graph| graph.imports()==g && #[trigger] projection_graph(targets,utilities,items,graph,out)
    }
    spec fn project_result<V:ScopeData>(input:&V,out:KeyResult<V,V>)->bool{
        let targets=input.at("targets"@);
        let utilities=input.at("utilities"@);
        match targets.object_entries(){
            None=>out==Err(V::Graph::message("missing compiler targets"@)),
            Some(rows)=>if utilities.object_keys().is_none(){out==Err(V::Graph::message("missing utilities"@))}
            else{match input.at("selected"@).object_entries(){
                None=>out==Err(V::Graph::message("missing selection"@)),
                Some(items)=>match report_graph_rows(rows,Map::empty()){
                    Err(e)=>out==Err(e),
                    Ok(g)=>checked_projection(targets,utilities,items,g,out),
                },
            }}
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==projection_items(targets,utilities,registered.deep_view(),V::object_left(&selected),Map::empty(),Map::empty()),
    ))]
    fn project_selected<V: ScopeData>(
        targets: &V,
        utilities: &V,
        registered: &Ready<'_>,
        selected: ObjectIter<'_>,
    ) -> KeyResult<V, V> {
        let mut reports = V::targets();
        let mut empty = V::targets();
        let mut it = selected;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant projection_items(targets,utilities,registered.deep_view(),V::object_left(&it),V::target_map(&reports),V::target_map(&empty))==
                        projection_items(targets,utilities,registered.deep_view(),V::object_left(&selected),Map::empty(),Map::empty()),
            decreases V::object_left(&it).len(),
        ))]
        loop {
            let Some((name, path)) = V::next_object(&mut it) else {
                return Ok(V::projection_output(&reports, &empty));
            };
            let row = project_row(
                targets,
                utilities,
                registered,
                name.as_str(),
                path,
                &mut empty,
            )?;
            V::put_target(&mut reports, name.as_str(), row);
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        projection_graph(targets,utilities,V::object_left(&selected),graph,out),
    ))]
    fn project_graph<V: ScopeData>(
        targets: &V,
        utilities: &V,
        selected: ObjectIter<'_>,
        graph: V::Graph,
    ) -> KeyResult<V, V> {
        let registered = report_registrations::<V>(&graph)?;
        project_selected(targets, utilities, &registered, selected)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures project_result(&input,out)))]
    fn project_reports<V: ScopeData>(input: V) -> KeyResult<V, V> {
        let targets = input.field("targets");
        let Some(rows) = targets.object_rows() else {
            return Err(V::Graph::error("missing compiler targets"));
        };
        let utilities = input.field("utilities");
        if utilities.fields().is_none() {
            return Err(V::Graph::error("missing utilities"));
        }
        let Some(selected) = input.field("selected").object_rows() else {
            return Err(V::Graph::error("missing selection"));
        };
        let graph = report_graph::<V>(SourceRows::Projection(rows))?;
        let result = project_graph(targets, utilities, selected, graph);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(utilities.object_keys().is_some());
            assert(targets==input.at("targets"@));
            assert(utilities==input.at("utilities"@));
            assert(targets.object_entries()==Some(V::object_left(&rows)));
            assert(input.at("selected"@).object_entries()==Some(V::object_left(&selected)));
            assert(report_graph_rows(V::object_left(&rows),Map::empty())==Ok(graph.imports()));
            assert(projection_graph(targets,utilities,V::object_left(&selected),graph,result));
            assert(checked_projection(targets,utilities,V::object_left(&selected),graph.imports(),result));
            assert(project_result(&input,result));
        }
        result
    }

    type Roots = BTreeSet<String>;
    type RootIter<'a> = std::collections::btree_set::Iter<'a, String>;
    #[cfg(verus_keep_ghost)]
    use vstd::{
        assert_seqs_equal_internal, assert_sets_equal_internal, map::assert_maps_equal_internal,
    };
    #[cfg(verus_keep_ghost)]
    verus! {
    type Name=Seq<char>;
    type Imports=Map<Name,Seq<Name>>;
    pub(crate) open spec fn refs(xs:Seq<&String>)->Seq<Name>{xs.map_values(|s:&String|s@)}
    pub(crate) trait KeyGraph:Sized{
        spec fn imports(&self)->Imports;
        spec fn remaining<'a>(it:&RootIter<'a>)->Seq<&'a String>;
        fn roots<'a>(names:&'a Roots)->(it:RootIter<'a>)
            ensures refs(Self::remaining(&it)).to_set()==names.deep_view();
        fn next_root<'a>(it:&mut RootIter<'a>)->(r:Option<&'a String>)
            ensures match r{
                None=>Self::remaining(old(it)).len()==0,
                Some(k)=>Self::remaining(old(it)).len()>0 && k==Self::remaining(old(it))[0]
                    && Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
            };
        fn contains(&self,key:&String)->(r:bool)
            ensures r==self.imports().contains_key(key@);
        fn insert(names:&mut Roots,key:&String)->(r:bool)
            ensures final(names).deep_view()==old(names).deep_view().insert(key@), r==!old(names).deep_view().contains(key@);
        fn push_deps<'a>(&'a self,stack:&mut Vec<&'a String>,key:&String)
            requires self.imports().contains_key(key@),
            ensures refs(final(stack)@)==refs(old(stack)@)+self.imports()[key@];
    }
    pub(crate) open spec fn all_known(g:Imports)->bool {
        forall|x:Name| #[trigger] g.contains_key(x) ==> g[x].to_set().subset_of(g.dom())
    }
    pub(crate) open spec fn follows(g:Imports,seen:Set<Name>,all:Set<Name>)->bool {
        forall|x:Name| #[trigger] seen.contains(x) ==> g.contains_key(x) && g[x].to_set().subset_of(all)
    }
    pub(crate) open spec fn covers(g:Imports,start:Set<Name>,names:Set<Name>)->bool {
        start.subset_of(names) && follows(g,names,names)
    }
    pub(crate) open spec fn minimal(g:Imports,start:Set<Name>,names:Set<Name>)->bool {
        forall|other:Set<Name>| #[trigger] covers(g,start,other) ==> names.subset_of(other)
    }
    spec fn frontier(g:Imports,start:Set<Name>,seen:Set<Name>,stack:Seq<Name>)->bool{
        let known=seen.union(stack.to_set());
        &&& start.subset_of(known)
        &&& known.subset_of(g.dom())
        &&& follows(g,seen,known)
        &&& minimal(g,start,known)
    }
    proof fn advance(g:Imports,start:Set<Name>,seen:Set<Name>,rest:Seq<Name>,x:Name)
        requires all_known(g),frontier(g,start,seen,rest.push(x)),
        ensures g.contains_key(x),
            seen.contains(x) ==> frontier(g,start,seen,rest),
            !seen.contains(x) ==> frontier(g,start,seen.insert(x),rest+g[x]),
            !seen.contains(x) ==> g.dom().difference(seen.insert(x)).len()<g.dom().difference(seen).len(),
    {
        let prev=seen.union(rest.push(x).to_set());
        rest.lemma_push_to_set_commute(x);
        assert(prev.contains(x));
        if seen.contains(x) {
            vstd::assert_sets_equal!(prev,seen.union(rest.to_set()));
        } else {
            let next=seen.insert(x).union((rest+g[x]).to_set());
            broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
            vstd::assert_sets_equal!((rest+g[x]).to_set(),rest.to_set().union(g[x].to_set()));
            vstd::assert_sets_equal!(next,prev.union(g[x].to_set()));
            assert(prev.subset_of(next));
            assert forall|n:Name| #[trigger] seen.insert(x).contains(n) implies
                g.contains_key(n) && g[n].to_set().subset_of(next) by {
                if n!=x {assert(seen.contains(n));assert(g[n].to_set().subset_of(prev));}
            }
            assert forall|other:Set<Name>| #[trigger] covers(g,start,other) implies next.subset_of(other) by {
                assert(prev.subset_of(other));
                assert(other.contains(x));
                assert(g[x].to_set().subset_of(other));
            }
            assert(g.dom().difference(seen).contains(x));
            vstd::assert_sets_equal!(g.dom().difference(seen.insert(x)),g.dom().difference(seen).remove(x));
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait KeyGraph: Sized {
        fn roots(names: &Roots) -> RootIter<'_>;
        fn next_root<'a>(it: &mut RootIter<'a>) -> Option<&'a String>;
        fn contains(&self, key: &String) -> bool;
        fn insert(names: &mut Roots, key: &String) -> bool;
        fn push_deps<'a>(&'a self, stack: &mut Vec<&'a String>, key: &String);
    }
    #[cfg(not(verus_keep_ghost))]
    impl KeyGraph for BTreeMap<String, Vec<String>> {
        // verus-boundary 01a2f9d6da13a7afec3e895aa768833c552d0f271e89ae6e188d29bb4abc9bbd Observe the std BTreeSet iterator for the requested root names.
        fn roots(names: &Roots) -> RootIter<'_> {
            names.iter()
        }
        // verus-boundary ea012da782dada871f235c6125c1f93a8a03f5c9b134a07d2d7a68a2beb48489 Advance the borrowed std BTreeSet iterator and expose its next element.
        fn next_root<'a>(it: &mut RootIter<'a>) -> Option<&'a String> {
            it.next()
        }
        // verus-boundary 9c960d4426cf73932d2a3e0c1a4c4e7ecdd474d9f5d6ec817e17cc4b6f9f0625 Use the native BTreeMap string lookup for graph membership.
        fn contains(&self, key: &String) -> bool {
            self.contains_key(key)
        }
        // verus-boundary faeb7823323368cf7b59e046704904e5e953fe990c986a55a5c1c4b26ba6989e Clone a name into the std BTreeSet and return its insertion result.
        fn insert(names: &mut Roots, key: &String) -> bool {
            names.insert(key.clone())
        }
        // verus-boundary 8f40f75773e5e494c7aa9edae491e41b02bac17e98739c9a05378a711270ac02 Extend the borrowed Vec with the existing dependency row in native Vec order, preserving repeats.
        fn push_deps<'a>(&'a self, stack: &mut Vec<&'a String>, key: &String) {
            stack.extend(self[key].iter())
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        refs(out@).to_set()==roots.deep_view().intersect(graph.imports().dom()),
    ))]
    fn known_roots<'a, G: KeyGraph>(graph: &G, roots: &'a Roots) -> Vec<&'a String> {
        let mut pending = Vec::new();
        let mut it = G::roots(roots);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant refs(pending@).to_set().union(refs(G::remaining(&it)).to_set().intersect(graph.imports().dom()))
                ==roots.deep_view().intersect(graph.imports().dom()),
            decreases G::remaining(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(G::remaining(&it)));
            let Some(name) = G::next_root(&mut it) else {
                return pending;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(refs(prev@).drop_first()==refs(G::remaining(&it)));
                assert(refs(prev@)[0]==name@);
                broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
                assert(refs(prev@)==seq![name@]+refs(G::remaining(&it)));
                vstd::assert_sets_equal!(refs(prev@).to_set(),refs(G::remaining(&it)).to_set().insert(name@));
            }
            if graph.contains(name) {
                #[cfg(verus_keep_ghost)]
                let prior: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(refs(pending@)));
                pending.push(name);
                #[cfg(verus_keep_ghost)]
                proof! {assert(refs(pending@)==prior@.push(name@));
                prior@.lemma_push_to_set_commute(name@);}
            }
        }
    }

    // Every current caller has already checked all dependency edges. Unknown
    // requested roots are ignored, but missing transitive imports are not.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires all_known(graph.imports()),
        ensures covers(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),out.deep_view()),
            minimal(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),out.deep_view()),
    ))]
    pub(crate) fn import_closure<G: KeyGraph>(graph: &G, roots: &Roots) -> Roots {
        let mut pending = known_roots(graph, roots);
        let mut result = Roots::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(result.deep_view(),Set::<Name>::empty());
            let start=roots.deep_view().intersect(graph.imports().dom());
            assert(minimal(graph.imports(),start,start));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant all_known(graph.imports()),
                frontier(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),result.deep_view(),refs(pending@)),
            decreases graph.imports().dom().difference(result.deep_view()).len(),pending.len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Set<Name>)> =
                verus_exec_expr!(Ghost((pending@,result.deep_view())));
            let Some(name) = pending.pop() else {
                return result;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(refs(prev@.0).last()==name@);vstd::assert_seqs_equal!(refs(prev@.0),refs(pending@).push(name@));
                advance(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),result.deep_view(),refs(pending@),name@);
            }
            if G::insert(&mut result, name) {
                graph.push_deps(&mut pending, name);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_sets_equal!(prev@.1,result.deep_view());}
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
    struct Scope<V> {
        targets: BTreeMap<String, V>,
        reported: Option<BTreeMap<String, String>>,
        requested: Option<BTreeSet<String>>,
        scope_roots: Option<BTreeSet<String>>,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        scope_inputs: BTreeMap<String, BTreeSet<String>>,
        utilities: Option<BTreeMap<String, V>>,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        utility_error: bool,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        restore_only: bool,
    }

    type RowMap<V> = BTreeMap<String, V>;
    type ReportIter<'a> = std::collections::btree_map::Iter<'a, String, String>;
    type RowIter<'a, V> = std::collections::btree_map::Iter<'a, String, V>;
    #[cfg(verus_keep_ghost)]
    verus! {
    type ReportPairs<'a>=Seq<(&'a String,&'a String)>;
    type InputPairs<'a,V>=Seq<(&'a String,&'a V)>;
    trait ScopeData:KeyData{
        spec fn object_entries(&self)->Option<InputPairs<Self>>;
        spec fn object_left<'a>(it:&ObjectIter<'a>)->InputPairs<'a,Self>;
        spec fn report_output(rows:TargetMap<Self>,empty:TargetMap<Self>)->Self;
        fn object_rows(&self)->(r:Option<ObjectIter<'_>>) ensures match r{None=>self.object_entries().is_none(),Some(it)=>self.object_entries()==Some(Self::object_left(&it))};
        fn next_object<'a>(it:&mut ObjectIter<'a>)->(r:Option<(&'a String,&'a Self)>) ensures match r{None=>Self::object_left(old(it)).len()==0,Some(p)=>Self::object_left(old(it)).len()>0 && p==Self::object_left(old(it))[0] &&
                  Self::object_left(final(it))==Self::object_left(old(it)).drop_first()};
        fn projection_output(reports:&Targets<'_,Self>,empty:&Targets<'_,Self>)->(r:Self) ensures r==Self::report_output(Self::target_map(reports),Self::target_map(empty));
        spec fn empty_projection(key:Name,names:Seq<Name>)->Self;
        spec fn names_array(names:Seq<Name>)->Self;
        spec fn key_string(key:Name)->Self;
        fn duplicate_json(&self)->(r:Self) ensures r==*self;
        fn empty_projection_json(key:&String,deps:&Ready<'_>)->(r:Self) ensures r==Self::empty_projection(key@,Self::ordered_names(deps.deep_view()));
        fn dependency_json(deps:&Ready<'_>)->(r:Self) ensures r==Self::names_array(Self::ordered_names(deps.deep_view()));
        fn key_json(key:&String)->(r:Self) ensures r==Self::key_string(key@);
        spec fn ordered_names(names:Set<Name>)->Seq<Name>;
        spec fn unread_deps<'a,'b>(it:&DependencyIter<'a,'b>)->Seq<Name>;
        spec fn unknown_dependency(name:Name)-><Self::Graph as OrderGraph>::Fault;
        spec fn report_input_json(version:Name,name:Name,format:Name,utility:Self,keys:Seq<(Name,Name)>)->Self;
        fn dependency_iter<'a,'b>(deps:&'a Ready<'b>)->(r:DependencyIter<'a,'b>) ensures Self::unread_deps(&r)==Self::ordered_names(deps.deep_view()) && in_name_order(Self::unread_deps(&r),deps.deep_view());
        fn next_dependency<'a,'b>(it:&mut DependencyIter<'a,'b>)->(r:Option<&'b str>) ensures match r{None=>Self::unread_deps(old(it)).len()==0,Some(s)=>Self::unread_deps(old(it)).len()>0 && s@==Self::unread_deps(old(it))[0] &&
              Self::unread_deps(final(it))==Self::unread_deps(old(it)).drop_first()};
        fn unknown_report_input(name:&str)->(r:<Self::Graph as OrderGraph>::Fault) ensures r==Self::unknown_dependency(name@);
        fn report_wire(version:&str,name:&str,format:&str,utility:&Self,keys:&Vec<(&str,&str)>)->(r:Self) ensures r==Self::report_input_json(version@,name@,format@,*utility,wire_keys(keys@));
        fn is_registered(entries:&Ready<'_>,name:&str)->(r:bool) ensures r==entries.deep_view().contains(name@);
        spec fn header(subset:Option<Vec<&String>>,roots:Set<Name>,wanted:Set<Name>,selected:Map<Name,Name>)->Self;
        spec fn reported_json(rows:Map<Name,Name>)->Self;
        spec fn encoded_rows(rows:Map<Name,Self>)->Self;
        spec fn projection(rows:Map<Name,Self>,selected:Map<Name,Name>,utilities:Map<Name,Self>)->Self;
        spec fn sorted_json(names:Set<Name>)->Self;
        spec fn scope_value(roots:Option<Roots>)->Self;
        fn header_json(subset:&Option<Vec<&String>>,roots:&Roots,wanted:&Roots,selected:&Reported)->(r:Self) ensures r==Self::header(*subset,roots.deep_view(),wanted.deep_view(),selected.deep_view());
        fn reports_json(reported:&Reported)->(r:Self) ensures r==Self::reported_json(reported.deep_view());
        fn rows_json(rows:&RowMap<Self>)->(r:Self) ensures r==Self::encoded_rows(Self::by_name(rows));
        fn projection_json(rows:&RowMap<Self>,selected:&Reported,utilities:&RowMap<Self>)->(r:Self) ensures r==Self::projection(Self::by_name(rows),selected.deep_view(),Self::by_name(utilities));
        fn support_json(supporting:&Roots,wanted:&Roots)->(r:Self) ensures r==Self::sorted_json(supporting.deep_view().difference(wanted.deep_view()));
        fn wanted_json(wanted:&Roots)->(r:Self) ensures r==Self::sorted_json(wanted.deep_view());
        fn scope_json(roots:&Option<Roots>)->(r:Self) ensures r==Self::scope_value(*roots);
        spec fn by_name(rows:&RowMap<Self>)->Map<Name,Self>;
        spec fn put(&self,key:Name,value:Self)->Self;
        spec fn null_value()->Self;
        spec fn array_value()->Self;
        fn edit_row<'a>(rows:&'a mut RowMap<Self>,name:&String)->(r:Option<&'a mut Self>) ensures match r{Some(row)=>Self::by_name(old(rows)).contains_key(name@) && *row==Self::by_name(old(rows))[name@] &&
                    Self::by_name(final(rows))==Self::by_name(old(rows)).insert(name@,*final(row)),None=>!Self::by_name(old(rows)).contains_key(name@) && *final(rows)==*old(rows)};
        fn place_row(rows:&mut RowMap<Self>,name:&String,row:Self)->(r:()) ensures Self::by_name(final(rows))==Self::by_name(old(rows)).insert(name@,row);
        fn extend_support(support:&mut Roots,names:Vec<String>)->(r:()) ensures final(support).deep_view()==old(support).deep_view().union(names.deep_view().to_set());
        fn edit_json<'a>(&'a mut self,key:&str)->(r:&'a mut Self) ensures *r==*old(self).at(key@) && *final(self)==old(self).put(key@,*final(r));
        fn take_json(&mut self,key:&str)->(r:Self) ensures r==*old(self).at(key@) && *final(self)==old(self).put(key@,Self::null_value());
        fn empty_array()->(r:Self) ensures r==Self::array_value();
        fn path_inputs<'a>(inputs:&'a ScopeInputs,reported:&Reported,name:&String)->(r:Option<&'a Roots>) requires reported.deep_view().contains_key(name@), ensures match r{None=>!inputs.deep_view().contains_key(reported.deep_view()[name@]),Some(xs)=>inputs.deep_view().contains_key(reported.deep_view()[name@]) && xs.deep_view()==inputs.deep_view()[reported.deep_view()[name@]]};
        fn extend_scope(scope:&mut Roots,extra:&Roots)->(r:()) ensures final(scope).deep_view()==old(scope).deep_view().union(extra.deep_view());
        fn extend_wanted(wanted:&mut Roots,extra:Roots)->(r:()) ensures final(wanted).deep_view()==old(wanted).deep_view().union(extra.deep_view());
        fn roots_empty(roots:&Roots)->(r:bool) ensures r==(roots.deep_view()==Set::<Name>::empty());
        fn clear_reports(rows:&mut Reported)->(r:()) ensures final(rows).deep_view()==Map::empty() && final(rows)@==Map::empty();
        fn claim_row<'a>(utilities:&'a RowMap<Self>,path:&String)->(r:Option<&'a Self>) ensures r==Self::row_at(utilities,path@);
        fn has_dependency(graph:&Self::Graph,claim:&str)->(r:bool) ensures r==graph.imports().contains_key(claim@);
        fn drop_name(rows:&mut Reported,key:&String)->(r:()) ensures final(rows).deep_view()==old(rows).deep_view().remove(key@);
        fn copy_name(key:&String)->(r:String) ensures r@==key@;
        fn scope_entries(&mut self)->(r:KeyResult<Self,ScopeInputs>) ensures r==old(self).inputs() && *final(self)==old(self).taken_inputs();
        fn utility_entries(&mut self)->(r:KeyResult<Self,RowMap<Self>>) ensures r==old(self).utility_values();
        fn subset_arg(names:Vec<&String>)->(r:String) ensures r@==joined_names(refs(names@));
        fn empty_reports()->(r:Reported) ensures r.deep_view()==Map::empty() && r@==Map::empty();
        fn has_report(map:&Reported,name:&String)->(r:bool) ensures r==map.deep_view().contains_key(name@);
        fn report_names(map:&Reported)->(r:Vec<&String>) ensures r@==Self::report_pairs(map).map_values(|p:(&String,&String)|p.0);
        fn char_count(name:&String)->(r:usize) ensures r==name@.len();
        spec fn row_at(map:&RowMap<Self>,path:Name)->Option<&Self>;
        spec fn inputs(&self)->KeyResult<Self,ScopeInputs>;
        spec fn taken_inputs(&self)->Self;
        spec fn utility_values(&self)->KeyResult<Self,RowMap<Self>>;
        spec fn report_pairs(map:&Reported)->ReportPairs;
        spec fn reports_left<'a>(it:&ReportIter<'a>)->ReportPairs<'a>;
        fn reports(map:&Reported)->(it:ReportIter<'_>) ensures Self::reports_left(&it)==Self::report_pairs(map),
            Self::report_pairs(map).len()==map@.len(),
            // The original usize sum requires the total scalar count including separators to fit.
            subset_chars(Self::report_pairs(map),0)<=usize::MAX,
            forall|i:int| 0<=i<Self::report_pairs(map).len() ==> ({
                let (n,p)=#[trigger] Self::report_pairs(map)[i];
                map.deep_view().contains_key(n@) && map.deep_view()[n@]==p@
            });
        fn next_report<'a>(it:&mut ReportIter<'a>)->(r:Option<(&'a String,&'a String)>)
            ensures match r{
                None=>Self::reports_left(old(it)).len()==0,
                Some(row)=>Self::reports_left(old(it)).len()>0 && row==Self::reports_left(old(it))[0] &&
                    Self::reports_left(final(it))==Self::reports_left(old(it)).drop_first(),
            };
        spec fn input_pairs(map:&RowMap<Self>)->InputPairs<Self>;
        spec fn inputs_left<'a>(it:&RowIter<'a,Self>)->InputPairs<'a,Self>;
        fn rows(map:&RowMap<Self>)->(it:RowIter<'_,Self>) ensures Self::inputs_left(&it)==Self::input_pairs(map);
        fn next_row<'a>(it:&mut RowIter<'a,Self>)->(r:Option<(&'a String,&'a Self)>)
            ensures match r{
                None=>Self::inputs_left(old(it)).len()==0,
                Some(row)=>Self::inputs_left(old(it)).len()>0 && row==Self::inputs_left(old(it))[0] &&
                    Self::inputs_left(final(it))==Self::inputs_left(old(it)).drop_first(),
            };
        fn empty_graph()->(g:Self::Graph) ensures g.imports()==Map::empty();
        fn add_edges(g:&mut Self::Graph,n:&String,deps:Vec<String>)
            ensures final(g).imports()==old(g).imports().insert(n@,deps.deep_view());
        fn names(&self)->(r:KeyResult<Self,Vec<String>>) ensures r==self.decoded_names();
        spec fn decoded_names(&self)->KeyResult<Self,Vec<String>>;
        fn graph_keys(g:&Self::Graph)->(ns:Roots) ensures ns.deep_view()==g.imports().dom();
        fn has_root(ns:&Roots,n:&String)->(r:bool) ensures r==ns.deep_view().contains(n@);
        fn add_report(rows:&mut Reported,n:&String,path:&String)
            ensures final(rows).deep_view()==old(rows).deep_view().insert(n@,path@);
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait ScopeData: KeyData {
        fn object_rows(&self) -> Option<ObjectIter<'_>>;
        fn next_object<'a>(it: &mut ObjectIter<'a>) -> Option<(&'a String, &'a Self)>;
        fn projection_output(reports: &Targets<'_, Self>, empty: &Targets<'_, Self>) -> Self;
        fn duplicate_json(&self) -> Self;
        fn empty_projection_json(key: &String, deps: &Ready<'_>) -> Self;
        fn dependency_json(deps: &Ready<'_>) -> Self;
        fn key_json(key: &String) -> Self;
        fn dependency_iter<'a, 'b>(deps: &'a Ready<'b>) -> DependencyIter<'a, 'b>;
        fn next_dependency<'a, 'b>(it: &mut DependencyIter<'a, 'b>) -> Option<&'b str>;
        fn unknown_report_input(name: &str) -> <Self::Graph as OrderGraph>::Fault;
        fn report_wire(
            version: &str,
            name: &str,
            format: &str,
            utility: &Self,
            keys: &Vec<(&str, &str)>,
        ) -> Self;
        fn is_registered(entries: &Ready<'_>, name: &str) -> bool;
        fn header_json(
            subset: &Option<Vec<&String>>,
            roots: &Roots,
            wanted: &Roots,
            selected: &Reported,
        ) -> Self;
        fn reports_json(reported: &Reported) -> Self;
        fn rows_json(rows: &RowMap<Self>) -> Self;
        fn projection_json(
            rows: &RowMap<Self>,
            selected: &Reported,
            utilities: &RowMap<Self>,
        ) -> Self;
        fn support_json(supporting: &Roots, wanted: &Roots) -> Self;
        fn wanted_json(wanted: &Roots) -> Self;
        fn scope_json(roots: &Option<Roots>) -> Self;
        fn edit_row<'a>(rows: &'a mut RowMap<Self>, name: &String) -> Option<&'a mut Self>;
        fn place_row(rows: &mut RowMap<Self>, name: &String, row: Self) -> ();
        fn extend_support(support: &mut Roots, names: Vec<String>) -> ();
        fn edit_json<'a>(&'a mut self, key: &str) -> &'a mut Self;
        fn take_json(&mut self, key: &str) -> Self;
        fn empty_array() -> Self;
        fn path_inputs<'a>(
            inputs: &'a ScopeInputs,
            reported: &Reported,
            name: &String,
        ) -> Option<&'a Roots>;
        fn extend_scope(scope: &mut Roots, extra: &Roots) -> ();
        fn extend_wanted(wanted: &mut Roots, extra: Roots) -> ();
        fn roots_empty(roots: &Roots) -> bool;
        fn clear_reports(rows: &mut Reported) -> ();
        fn claim_row<'a>(utilities: &'a RowMap<Self>, path: &String) -> Option<&'a Self>;
        fn has_dependency(graph: &Self::Graph, claim: &str) -> bool;
        fn drop_name(rows: &mut Reported, key: &String) -> ();
        fn copy_name(key: &String) -> String;
        fn scope_entries(&mut self) -> KeyResult<Self, ScopeInputs>;
        fn utility_entries(&mut self) -> KeyResult<Self, RowMap<Self>>;
        fn subset_arg(names: Vec<&String>) -> String;
        fn empty_reports() -> Reported;
        fn has_report(map: &Reported, name: &String) -> bool;
        fn report_names(map: &Reported) -> Vec<&String>;
        fn char_count(name: &String) -> usize;
        fn reports(map: &Reported) -> ReportIter<'_>;
        fn next_report<'a>(it: &mut ReportIter<'a>) -> Option<(&'a String, &'a String)>;
        fn rows(map: &RowMap<Self>) -> RowIter<'_, Self>;
        fn next_row<'a>(it: &mut RowIter<'a, Self>) -> Option<(&'a String, &'a Self)>;
        fn empty_graph() -> Self::Graph;
        fn add_edges(g: &mut Self::Graph, n: &String, deps: Vec<String>);
        fn names(&self) -> KeyResult<Self, Vec<String>>;
        fn graph_keys(g: &Self::Graph) -> Roots;
        fn has_root(ns: &Roots, n: &String) -> bool;
        fn add_report(rows: &mut Reported, n: &String, path: &String);
    }
    #[cfg(not(verus_keep_ghost))]
    impl ScopeData for Value {
        // verus-boundary 26bba79b9036e08a54e11c915d8a7eb95455f51b8ba327438feff8343ebbee37 Borrow the given serde_json object iterator with the original native key and value order.
        fn object_rows(&self) -> Option<ObjectIter<'_>> {
            self.as_object().map(|map| map.iter())
        }
        // verus-boundary 04c492bc6e47d76504270768695b9f7d178ce29d5d016615c25694f5047053ad Advance the native JSON iterator once and return the original borrowed name and row.
        fn next_object<'a>(it: &mut ObjectIter<'a>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        // verus-boundary 16428376fd421bf02df285fa5c672a97d86954ea4271856be73e6aed2bc41184 Serialize the two native maps under the original targets and empty_projections field names.
        fn projection_output(reports: &Targets<'_, Self>, empty: &Targets<'_, Self>) -> Self {
            json!({"targets":reports,"empty_projections":empty})
        }
        // verus-boundary ab69392507dccc427426393a091c0be7b4d4dff6a5ece4e68e2216b1fb2d5a12 Clone the selected native JSON row without modifying the compiler target.
        fn duplicate_json(&self) -> Self {
            self.clone()
        }
        // verus-boundary 9a201070c736fd23be56cee0f8da2a2454993f06c56ebd8be31c495d98d7844c Serialize the original alternate projection key and ordered dependency set.
        fn empty_projection_json(key: &String, deps: &Ready<'_>) -> Self {
            json!({"key":key,"deps":deps})
        }
        // verus-boundary c2c1f0640596a0b3e6505d2b593f81d1b42b70be644063130e7fe86f39a85deb Serialize a native sorted set of borrowed dependency names as a JSON array.
        fn dependency_json(deps: &Ready<'_>) -> Self {
            json!(deps)
        }
        // verus-boundary 8ad3888f5309b64ef2cbb386e3435f4f0e4c708e179422af586128059d3c9161 Encode the supplied report key as a JSON string.
        fn key_json(key: &String) -> Self {
            json!(key)
        }
        // verus-boundary fa0001465a147d8f1cc824e74e6edd58beaa868aaabed602f1b2d5e829f8da37 Iterate the original native BTreeSet of borrowed names in sorted order.
        fn dependency_iter<'a, 'b>(deps: &'a Ready<'b>) -> DependencyIter<'a, 'b> {
            deps.iter()
        }
        // verus-boundary 9d82426c8822ba6669de56a73f611f548b030277647df1bcaa07d6c160ea8913 Borrow the next native set entry and advance the iterator once.
        fn next_dependency<'a, 'b>(it: &mut DependencyIter<'a, 'b>) -> Option<&'b str> {
            it.next().copied()
        }
        // verus-boundary 1068dc8a898f63a20ccb6312ddf251e2441c5f1d647108481add94a1192f261c Format the original missing dependency error using the supplied name.
        fn unknown_report_input(name: &str) -> <Self::Graph as OrderGraph>::Fault {
            format!("unknown report dependency {name}").into()
        }
        // verus-boundary f04808436f17659bdab8efdfb5ae3f0a10fb2c893022c1d6edf9f4c8968c278a Encode the five supplied values in the original compact report JSON array.
        fn report_wire(
            version: &str,
            name: &str,
            format: &str,
            utility: &Self,
            keys: &Vec<(&str, &str)>,
        ) -> Self {
            json!([version, name, format, utility, keys])
        }
        // verus-boundary 9e96a340260eebd7ae285d224ad10ab6f2b1d9376b3744402ceea1fa306e4b8c Observe native borrowed string membership without changing the original sorted set.
        fn is_registered(entries: &Ready<'_>, name: &str) -> bool {
            entries.contains(name)
        }
        // verus-boundary 81f468d3500b9ffe4c3f5b221dddd78136a44b811ddeff74e652e65e847eaf67 Encode the original four initial scope fields before the workspace read.
        fn header_json(
            subset: &Option<Vec<&String>>,
            roots: &Roots,
            wanted: &Roots,
            selected: &Reported,
        ) -> Self {
            json!({"subset":subset,"roots":roots,"wanted":wanted,"selected":selected})
        }
        // verus-boundary 9fca194e6301980f957e836a7136ff2a5ab004fa24395282f9b8c152698a5768 Serialize the supplied native ordered report path map.
        fn reports_json(reported: &Reported) -> Self {
            json!(reported)
        }
        // verus-boundary 1be20456fb17bc28ef992b42616bde14f95fd8d348088aa9f5329fadb13029da Serialize the supplied native ordered JSON row map.
        fn rows_json(rows: &RowMap<Self>) -> Self {
            json!(rows)
        }
        // verus-boundary 8128e6149dfb8e7b386fbc8a330cd730f28a45af5e35ea74547c82a058e38a9c Encode the three original project_reports request fields.
        fn projection_json(
            rows: &RowMap<Self>,
            selected: &Reported,
            utilities: &RowMap<Self>,
        ) -> Self {
            json!({"targets":rows,"selected":selected,"utilities":utilities})
        }
        // verus-boundary 6dadc8aeaa542ac49cdbdd2dee1b8f1cc39ba30438279934633f45173b829578 Serialize native ordered set difference as the original sorted JSON array.
        fn support_json(supporting: &Roots, wanted: &Roots) -> Self {
            json!(supporting.difference(wanted).collect::<Vec<_>>())
        }
        // verus-boundary 2342574a2b71fe6ff23d758861a58105998d6bf23d4e31516066001c127e89ac Serialize the supplied native ordered set.
        fn wanted_json(wanted: &Roots) -> Self {
            json!(wanted)
        }
        // verus-boundary 927b3a5475cfc2ba1f08ae1289d8763ed1fde6a9d14654a9c17d44d782317603 Serialize the supplied optional ordered set without changing absence.
        fn scope_json(roots: &Option<Roots>) -> Self {
            json!(roots)
        }
        // verus-boundary db40067dc90d97e4348ebfa9bd7d9842d64c9fd3982fb7ed215c5c29f9a41855 Borrow the native compiler row for the given name with its in-place update.
        fn edit_row<'a>(rows: &'a mut RowMap<Self>, name: &String) -> Option<&'a mut Self> {
            rows.get_mut(name)
        }
        // verus-boundary 8ce87ebca2134289b15a0f89a3c2659d9b7a827355df5818b50fec57fbc6499d Insert the supplied report row in the native ordered map.
        fn place_row(rows: &mut RowMap<Self>, name: &String, row: Self) -> () {
            rows.insert(name.clone(), row);
        }
        // verus-boundary 41f070b226f9dc4685138f80d58343850f510142cff79ea69fc55fc8753ead18 Extend the native ordered set with the decoded vector of support names.
        fn extend_support(support: &mut Roots, names: Vec<String>) -> () {
            support.extend(names);
        }
        // verus-boundary 6f7af54bf0152036330027ea4beea8ff5cc5fb96faba74482a3ab11382ab8e3a Borrow the native serde_json index for mutation.
        fn edit_json<'a>(&'a mut self, key: &str) -> &'a mut Self {
            &mut self[key]
        }
        // verus-boundary e6bbbe9ee96428d40edf9e56e85c52263e8eeda04a60a6e75dbce1acdb238478 Move the supplied JSON field out and leave serde_json null.
        fn take_json(&mut self, key: &str) -> Self {
            self[key].take()
        }
        // verus-boundary 90b8ebba204d05e2a5f3888d9a326d456c8e68b6226f26661ab0ae0c7ddf9f9f Encode the empty array using the original JSON representation.
        fn empty_array() -> Self {
            json!([])
        }
        // verus-boundary 1f4db82d987eca7e8297e8703137450faea83e0bbedd7e53d559c5de3898063b Look up the input set for the registered report path in the two original native maps.
        fn path_inputs<'a>(
            inputs: &'a ScopeInputs,
            reported: &Reported,
            name: &String,
        ) -> Option<&'a Roots> {
            inputs.get(&reported[name])
        }
        // verus-boundary ed1941a407b1162e600c20e79f247e23c0ff8f0e7cb48b3f270050800db44d3f Extend an ordered set with cloned entries from the supplied native set.
        fn extend_scope(scope: &mut Roots, extra: &Roots) -> () {
            scope.extend(extra.iter().cloned());
        }
        // verus-boundary 9ca8d392e87fc4517ad8ed061a861304d85026dd041a6f1484842662c0402131 Move the members of a native set into the original ordered set.
        fn extend_wanted(wanted: &mut Roots, extra: Roots) -> () {
            wanted.extend(extra);
        }
        // verus-boundary cc1ad4fe2035a38b39c91c6ee6f411e02bc4d05dfa23407ac49d819219a4e057 Observe emptiness of the native ordered set.
        fn roots_empty(roots: &Roots) -> bool {
            roots.is_empty()
        }
        // verus-boundary 82824ccf5dd21a2318a2aae315576cc69192dd7004b750a18567c33c97d8ff48 Clear the supplied native map, preserving the original restore-only operation.
        fn clear_reports(rows: &mut Reported) -> () {
            rows.clear();
        }
        // verus-boundary 952f0a2508ca54d64a854d45c4e2167d34e2b42ddc21f8f4649f21f4bf9bd9d1 Observe a borrowed utility at the original selected report path, returning None for absence.
        fn claim_row<'a>(utilities: &'a RowMap<Self>, path: &String) -> Option<&'a Self> {
            utilities.get(path)
        }
        // verus-boundary 9f476cd335fd59cd17b78a9afe34bd91421bf3b2d60dcec33690675e4c729e70 Check native membership of a borrowed claim module in the compiler dependency map.
        fn has_dependency(graph: &Self::Graph, claim: &str) -> bool {
            graph.contains_key(claim)
        }
        // verus-boundary 5cfe7a13bff6e9b17bdde3e4e8068d09036758e46de396d8e4bedbc917e5920c Remove a supplied missing claim from the native report map.
        fn drop_name(rows: &mut Reported, key: &String) -> () {
            rows.remove(key);
        }
        // verus-boundary 3fdf8c2f593670cfd068f3aae42635ab2f84596870bdb75ce01342e0517093e9 Clone the missing module name for deferred removals.
        fn copy_name(key: &String) -> String {
            key.clone()
        }
        // verus-boundary ac2ba713217840933a8cebc3e03594a5781b9e14c192a12fe7008435e0f91cc1 Take and deserialize only the original scope_inputs field.
        fn scope_entries(&mut self) -> KeyResult<Self, ScopeInputs> {
            Ok(serde_json::from_value(self["scope_inputs"].take())?)
        }
        // verus-boundary b9968b124f3e30348ba7a4683634c2acfbfa91ff36fd40966787b62eee7d7f35 Take and deserialize the original utilities field after the scope input decoder.
        fn utility_entries(&mut self) -> KeyResult<Self, RowMap<Self>> {
            Ok(serde_json::from_value(self["utilities"].take())?)
        }
        // verus-boundary 4f33051fccdb30036ebdb0fde712a5a5a760898e5c0e63ecdbae14a87260081c Join the given ordered borrowed names using the original single ASCII space delimiter.
        fn subset_arg(names: Vec<&String>) -> String {
            names
                .into_iter()
                .map(String::as_str)
                .collect::<Vec<_>>()
                .join(" ")
        }
        // verus-boundary a367c136135fe84a03c5668a9c371e9bad00b8351b5d8d92dac7639a587ab1fb Construct an empty ordered map for the reported module names.
        fn empty_reports() -> Reported {
            Reported::new()
        }
        // verus-boundary 6d9a11a4de652d4cc01e276e519e0c3b40a222d4181dd883e1f13838cc6ced23 Observe native report membership by the supplied key.
        fn has_report(map: &Reported, name: &String) -> bool {
            map.contains_key(name)
        }
        // verus-boundary e4dd6150875795af2695f83f7360f201415f9b097399ab7835caa64a9317c6dc Collect borrowed selected names in native map order.
        fn report_names(map: &Reported) -> Vec<&String> {
            map.keys().collect()
        }
        // verus-boundary f0bf23665a6979e2ba3d398cdb0e316f04f31341ff897126de34d446e1453829 Count Unicode scalars in the native UTF-8 string.
        fn char_count(name: &String) -> usize {
            name.chars().count()
        }
        // verus-boundary 89a723b59d0e72f24d544413e4bb5ea3819356aab8eda012bf849e029ec8a3a7 Borrow the native ordered report map iterator. Assume the original sum of Unicode scalar counts and one separator per name fits usize.
        fn reports(map: &Reported) -> ReportIter<'_> {
            map.iter()
        }
        // verus-boundary bab81ff6bdc07d3195b4d2f4148c313e6013844a7f35c16fd6ec3eb348469b73 Advance the native report iterator by one borrowed name and path.
        fn next_report<'a>(it: &mut ReportIter<'a>) -> Option<(&'a String, &'a String)> {
            it.next()
        }
        // verus-boundary b373b8ad4b297b7f03e8cb146b961f31453d431af05f4571dd969f4fff11deb8 Borrow the native ordered input row map iterator.
        fn rows(map: &RowMap<Self>) -> RowIter<'_, Self> {
            map.iter()
        }
        // verus-boundary 8ba79cae3337e20723ad3f7d72e4995789dad61d88f042db46d0462112ee74a0 Observe the next borrowed input name and row, preserving map order.
        fn next_row<'a>(it: &mut RowIter<'a, Self>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        // verus-boundary 2638d307fc5e7036dec41fa99b4d6587378f148747a2d871aab05dedae85f5a7 Construct the empty BTreeMap used for the report dependency graph.
        fn empty_graph() -> Self::Graph {
            BTreeMap::new()
        }
        // verus-boundary aadcc4459625fff6a388a52fb47a74296da76857ce4b7e73f7c234245277444d Store the decoded dependency vector under its original name without reordering.
        fn add_edges(g: &mut Self::Graph, n: &String, deps: Vec<String>) {
            g.insert(n.clone(), deps);
        }
        // verus-boundary a331993e2f34b1e72e518d3bc062ff8110275a11d671b4a8f903fa9f1690c839 Deserialize the supplied dependency or report input list as the original vector of strings.
        fn names(&self) -> Result<Vec<String>> {
            Ok(serde_json::from_value(self.clone())?)
        }
        // verus-boundary 76039aa543914590f962f9b1c83dc7a8543419eeffc3e01e0dcc17b1028138c7 Clone the native dependency graph keys into the original ordered set.
        fn graph_keys(g: &Self::Graph) -> Roots {
            g.keys().cloned().collect()
        }
        // verus-boundary 13dce6901604eecd2359e5917b3c68b791a28c8f61fcec22fc08033205686bc7 Observe membership of the supplied name in the native ordered set.
        fn has_root(ns: &Roots, n: &String) -> bool {
            ns.contains(n)
        }
        // verus-boundary 614c575c8e2bb68164a1b8ca7c34c3d6120a0a844018515a43ac4326d040a9f1 Insert the given native module name and path into the selected report map.
        fn add_report(rows: &mut Reported, n: &String, path: &String) {
            rows.insert(n.clone(), path.clone());
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn report_graph_rows<V:ScopeData>(rows:InputPairs<V>,g:Imports)->KeyResult<V,Imports>
        decreases rows.len()
    {
        if rows.len()==0{Ok(g)}
        else{match rows[0].1.at("deps"@).decoded_names(){
            Err(e)=>Err(e),
            Ok(names)=>report_graph_rows(rows.drop_first(),g.insert(rows[0].0@,names.deep_view())),
        }}
    }
    proof fn chosen_keys(rows:ReportPairs,wanted:Set<Name>,selected:Map<Name,Name>,registered:Map<Name,Name>)
        requires selected.dom().subset_of(registered.dom()),
            forall|i:int| 0<=i<rows.len() ==> registered.contains_key((#[trigger] rows[i]).0@),
        ensures chosen_rows(rows,wanted,selected).dom().subset_of(registered.dom()),
        decreases rows.len()
    {
        if rows.len()>0{
            let (n,p)=rows[0];
            assert forall|i:int| 0<=i<rows.drop_first().len() implies registered.contains_key((#[trigger] rows.drop_first()[i]).0@)
                by {assert(rows.drop_first()[i]==rows[i+1]);}
            chosen_keys(rows.drop_first(),wanted,if wanted.contains(n@){selected.insert(n@,p@)}else{selected},registered);
        }
    }
    spec fn all_reported(rows:ReportPairs,g:Imports)->bool
        decreases rows.len()
    {
        rows.len()==0 || (g.contains_key(rows[0].0@) && all_reported(rows.drop_first(),g))
    }
    spec fn chosen_rows(rows:ReportPairs,wanted:Set<Name>,selected:Map<Name,Name>)->Map<Name,Name>
        decreases rows.len()
    {
        if rows.len()==0{selected}
        else{
            let (n,p)=rows[0];
            chosen_rows(rows.drop_first(),wanted,if wanted.contains(n@){selected.insert(n@,p@)}else{selected})
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        report_graph_rows(source_rows(&rows),Map::empty())==match out{Err(e)=>Err(e),Ok(g)=>Ok(g.imports())},
    ))]
    fn report_graph<V: ScopeData>(rows: SourceRows<'_, V>) -> KeyResult<V, V::Graph> {
        let mut graph = V::empty_graph();
        let mut it = rows;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant report_graph_rows(source_rows(&it),graph.imports())==report_graph_rows(source_rows(&rows),Map::empty()),
            decreases source_rows(&it).len(),
        ))]
        loop {
            let Some((name, row)) = next_source(&mut it) else {
                return Ok(graph);
            };
            let deps = row.field("deps").names()?;
            V::add_edges(&mut graph, name, deps);
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==all_reported(V::report_pairs(rows),graph.imports())))]
    fn reported_known<V: ScopeData>(rows: &Reported, graph: &V::Graph) -> bool {
        let mut it = V::reports(rows);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant all_reported(V::reports_left(&it),graph.imports())==all_reported(V::report_pairs(rows),graph.imports()),
            decreases V::reports_left(&it).len(),
        ))]
        loop {
            let Some((name, _)) = V::next_report(&mut it) else {
                return true;
            };
            if !graph.contains(name) {
                return false;
            }
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out.deep_view()==chosen_rows(V::report_pairs(rows),wanted.deep_view(),Map::empty()),
        out.deep_view().dom().subset_of(rows.deep_view().dom()),
    ))]
    fn select_reports<V: ScopeData>(rows: &Reported, wanted: &Roots) -> Reported {
        let mut selected = V::empty_reports();
        let mut it = V::reports(rows);
        #[cfg(verus_keep_ghost)]
        proof! {chosen_keys(V::report_pairs(rows),wanted.deep_view(),Map::empty(),rows.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant chosen_rows(V::report_pairs(rows),wanted.deep_view(),Map::empty()).dom().subset_of(rows.deep_view().dom()),
                chosen_rows(V::reports_left(&it),wanted.deep_view(),selected.deep_view())==chosen_rows(V::report_pairs(rows),wanted.deep_view(),Map::empty()),
            decreases V::reports_left(&it).len(),
        ))]
        loop {
            let Some((name, path)) = V::next_report(&mut it) else {
                return selected;
            };
            if V::has_root(wanted, name) {
                V::add_report(&mut selected, name, path);
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn root_choice<G:ReadyGraph>(graph:&G,requested:&Option<Roots>,wanted:Set<Name>)->bool{
        match *requested{
            None=>wanted==graph.imports().dom(),
            Some(names)=>{
                let start=names.deep_view().intersect(graph.imports().dom());
                covers(graph.imports(),start,wanted) && minimal(graph.imports(),start,wanted)
            }
        }
    }
    spec fn reached<V:ScopeData>(graph:&V::Graph,reported:&Reported,requested:&Option<Roots>,out:KeyResult<V,Roots>)->bool{
        match derived(graph){
            Err(e)=>out==Err(e),
            Ok(_)=>if !all_reported(V::report_pairs(reported),graph.imports()){
                out==Err(V::Graph::message("reported module is outside the compiler release"@))
            }else{
                all_known(graph.imports()) && (out matches Ok(roots) && root_choice(graph,requested,roots.deep_view()))
            }
        }
    }
    spec fn subset_chars(items:ReportPairs,total:nat)->nat
        decreases items.len()
    {
        if items.len()==0{total}
        else{subset_chars(items.drop_first(),total+items[0].0@.len()+1)}
    }
    proof fn count_bound(items:ReportPairs,k:nat)
        ensures subset_chars(items,k)>=k,
        decreases items.len()
    {if items.len()>0{count_bound(items.drop_first(),k+items[0].0@.len()+1);}}
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        reached::<V>(graph,reported,requested,out),
        out.is_ok() ==> all_known(graph.imports()),
    ))]
    fn wanted_reports<V: ScopeData>(
        graph: &V::Graph,
        reported: &Reported,
        requested: &Option<Roots>,
    ) -> KeyResult<V, Roots> {
        dependency_order(graph)?;
        if !reported_known::<V>(reported, graph) {
            return Err(V::Graph::error(
                "reported module is outside the compiler release",
            ));
        }
        match requested {
            Some(names) => Ok(import_closure(graph, names)),
            None => Ok(V::graph_keys(graph)),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out.deep_view()==names.deep_view().intersect(selected.deep_view().dom()),
    ))]
    fn selected_roots<V: ScopeData>(names: &Roots, selected: &Reported) -> Roots {
        let mut roots = Roots::new();
        let mut it = V::Graph::roots(names);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(roots.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant roots.deep_view().union(refs(V::Graph::remaining(&it)).to_set().intersect(selected.deep_view().dom()))==names.deep_view().intersect(selected.deep_view().dom()),
            decreases V::Graph::remaining(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Set<Name>)> =
                verus_exec_expr!(Ghost((V::Graph::remaining(&it), roots.deep_view())));
            let Some(name) = V::Graph::next_root(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    vstd::assert_sets_equal!(roots.deep_view(),names.deep_view().intersect(selected.deep_view().dom()));
                }
                return roots;
            };
            if V::has_report(selected, name) {
                V::Graph::insert(&mut roots, name);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest=refs(V::Graph::remaining(&it));
                broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
                assert(refs(prev@.0).drop_first()==rest);
                assert(refs(prev@.0)[0]==name@);
                assert(refs(prev@.0)==seq![name@]+rest);
                vstd::assert_sets_equal!(refs(prev@.0).to_set(),rest.to_set().insert(name@));
                let allowed=selected.deep_view().dom();
                vstd::assert_sets_equal!(roots.deep_view().union(rest.to_set().intersect(allowed)),
                    prev@.1.union(refs(prev@.0).to_set().intersect(allowed)));
            }
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        match out{
            Some(xs)=>requested && 0<subset_chars(V::report_pairs(selected),0)<64000 &&
                xs@==V::report_pairs(selected).map_values(|p:(&String,&String)|p.0),
            None=>!requested || subset_chars(V::report_pairs(selected),0)==0 || subset_chars(V::report_pairs(selected),0)>=64000,
        },
    ))]
    fn report_subset<V: ScopeData>(selected: &Reported, requested: bool) -> Option<Vec<&String>> {
        let mut it = V::reports(selected);
        let mut count = 0usize;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant subset_chars(V::report_pairs(selected),0)<=usize::MAX,subset_chars(V::reports_left(&it),count as nat)==subset_chars(V::report_pairs(selected),0),
            decreases V::reports_left(&it).len(),
        ))]
        loop {
            let Some((name, _)) = V::next_report(&mut it) else {
                return if explicit_subset(requested, count) {
                    Some(V::report_names(selected))
                } else {
                    None
                };
            };
            let chars = V::char_count(name);
            #[cfg(verus_keep_ghost)]
            proof! {count_bound(V::reports_left(&it),(count+chars+1) as nat);}
            count += chars + 1;
        }
    }
    type ScopeInputs = BTreeMap<String, Roots>;
    struct UtilityInputs<V> {
        scopes: ScopeInputs,
        utilities: Option<RowMap<V>>,
        failed: bool,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn joined_names(xs:Seq<Name>)->Name
        decreases xs.len()
    {
        if xs.len()==0{""@}else if xs.len()==1{xs[0]}else{xs[0]+" "@+joined_names(xs.drop_first())}
    }
    enum UtilityRead<V:KeyData>{
        Workspace(Seq<Name>,KeyResult<V,V>),
        Warning(Name,<V::Graph as OrderGraph>::Fault),
    }
    type UtilityLog<V>=Seq<UtilityRead<V>>;
    trait Workspace<V:ScopeData>{
        spec fn log(&self)->UtilityLog<V>;
        fn capture(&mut self,args:&[&str])->(result:KeyResult<V,V>)
            ensures final(self).log()==old(self).log().push(UtilityRead::Workspace(args.deep_view(),result));
        fn warn(&mut self,prefix:&str,e:<V::Graph as OrderGraph>::Fault)
            ensures final(self).log()==old(self).log().push(UtilityRead::Warning(prefix@,e));
    }
    spec fn workspace_args(xs:Option<Vec<&String>>)->Seq<Name>{
        match xs{None=>Seq::empty(),Some(names)=>seq!["--targets"@,joined_names(refs(names@))]}
    }
    spec fn observed_inputs<V:ScopeData>(value:V,failed:bool)->KeyResult<V,UtilityInputs<V>>{
        match value.inputs(){
            Err(e)=>Err(e),
            Ok(scopes)=>match value.taken_inputs().utility_values(){
                Err(e)=>Err(e),
                Ok(rows)=>Ok(UtilityInputs{scopes,utilities:Some(rows),failed}),
            }
        }
    }
    spec fn captured_inputs<V:ScopeData>(args:Seq<Name>,initial:UtilityInputs<V>,restore:bool,
                prior:UtilityLog<V>,end:UtilityLog<V>,out:KeyResult<V,UtilityInputs<V>>)->bool{
        (exists|v:V| end==#[trigger] prior.push(UtilityRead::Workspace(args,Ok(v))) && out==observed_inputs(v,initial.failed))
        || (exists|e:<V::Graph as OrderGraph>::Fault|{
            let err=#[trigger] prior.push(UtilityRead::Workspace(args,Err(e)));
            if restore{
                end==err.push(UtilityRead::Warning("Report inputs unavailable; restoring matching compiler artifacts: "@,e)) &&
                out==Ok(UtilityInputs{scopes:initial.scopes,utilities:initial.utilities,failed:true})
            }else{end==err && out==Err(e)}
        })
    }
    spec fn workspace_result<V:ScopeData>(checkout:bool,count:usize,xs:Option<Vec<&String>>,initial:UtilityInputs<V>,restore:bool,
                prior:UtilityLog<V>,end:UtilityLog<V>,out:KeyResult<V,UtilityInputs<V>>)->bool{
        if checkout && count>0{captured_inputs(workspace_args(xs),initial,restore,prior,end,out)}
        else{end==prior && out==Ok(initial)}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Workspace<V: ScopeData> {
        fn capture(&mut self, args: &[&str]) -> KeyResult<V, V>;
        fn warn(&mut self, prefix: &str, e: <V::Graph as OrderGraph>::Fault);
    }
    #[cfg(not(verus_keep_ghost))]
    impl Workspace<Value> for Native {
        // verus-boundary 9e3119a44e19230ea12041f71b4276a90d9f765bf26c0091662a8730d8ace670 Convert the supplied native argument strings and forward to the utility workspace reader.
        fn capture(&mut self, args: &[&str]) -> Result<Value> {
            let args = args.iter().copied().map(OsString::from).collect::<Vec<_>>();
            crate::utility_workspace::runtime::workspace(&args)
        }
        // verus-boundary 059c40adfca19d6cbb1b465f0859c7d683993827b1b5054e0ea4b87b967f2627 Print the original warning prefix and native error to stderr with one newline.
        fn warn(&mut self, prefix: &str, e: Box<dyn Error>) {
            eprintln!("{prefix}{e}");
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        workspace_result(checkout,count,subset,initial,restore,old(io).log(),final(io).log(),out),
    ))]
    fn workspace_inputs<V: ScopeData, S: Workspace<V>>(
        checkout: bool,
        count: usize,
        subset: Option<Vec<&String>>,
        initial: UtilityInputs<V>,
        restore: bool,
        io: &mut S,
    ) -> KeyResult<V, UtilityInputs<V>> {
        if !needs_workspace(checkout, count) {
            return Ok(initial);
        }
        let read = match subset {
            Some(names) => {
                let joined = V::subset_arg(names);
                let args = ["--targets", joined.as_str()];
                let args = args.as_slice();
                #[cfg(verus_keep_ghost)]
                proof! { vstd::assert_seqs_equal!(args.deep_view(),workspace_args(subset)); }
                io.capture(args)
            }
            None => {
                let args: &[&str] = &[];
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(args.deep_view(),workspace_args(subset));}
                io.capture(args)
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {assert(io.log()==old(io).log().push(UtilityRead::Workspace(workspace_args(subset),read)));}
        match read {
            Ok(mut inputs) => {
                let scopes = inputs.scope_entries()?;
                let utilities = inputs.utility_entries()?;
                Ok(UtilityInputs {
                    scopes,
                    utilities: Some(utilities),
                    failed: initial.failed,
                })
            }
            Err(e) => {
                if report_failure(restore, true, false) {
                    return Err(e);
                }
                io.warn(
                    "Report inputs unavailable; restoring matching compiler artifacts: ",
                    e,
                );
                Ok(UtilityInputs {
                    scopes: initial.scopes,
                    utilities: initial.utilities,
                    failed: true,
                })
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn missing_claims<V:ScopeData>(items:ReportPairs,utilities:&RowMap<V>,graph:Imports,missing:Seq<Name>)->KeyResult<V,Seq<Name>>
        decreases items.len()
    {
        if items.len()==0{Ok(missing)}else{
            let (name,path)=items[0];
            match V::row_at(utilities,path@){
                None=>missing_claims(items.drop_first(),utilities,graph,missing),
                Some(row)=>match row.at("claimModule"@).as_name(){
                    None=>Err(V::Graph::message("missing claim module"@)),
                    Some(claim)=>missing_claims(items.drop_first(),utilities,graph,
                        if graph.contains_key(claim@){missing}else{missing.push(name@)}),
                },
            }
        }
    }
    spec fn removed(names:Seq<Name>,m:Map<Name,Name>)->Map<Name,Name>
        decreases names.len()
    {
        if names.len()==0{m}else{removed(names.drop_first(),m.remove(names[0]))}
    }
    spec fn allowed_claims<V:ScopeData>(selected:&Reported,utilities:&RowMap<V>,graph:Imports,restore:bool)->KeyResult<V,Map<Name,Name>>{
        match missing_claims(V::report_pairs(selected),utilities,graph,Seq::empty()){
            Err(e)=>Err(e),
            Ok(names)=>if !restore && names.len()>0{
                Err(V::Graph::message("report dependency is outside the compiler publication"@))
            }else{Ok(removed(names,selected.deep_view()))},
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        missing_claims(V::report_pairs(selected),utilities,graph.imports(),Seq::empty())==
            match out{Err(e)=>Err(e),Ok(names)=>Ok(names.deep_view())},
    ))]
    fn find_missing<V: ScopeData>(
        selected: &Reported,
        utilities: &RowMap<V>,
        graph: &V::Graph,
    ) -> KeyResult<V, Vec<String>> {
        let mut missing: Vec<String> = Vec::new();
        #[cfg(verus_keep_ghost)]
        proof! {assert(missing.deep_view()==Seq::<Name>::empty());}
        let mut it = V::reports(selected);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant missing_claims(V::reports_left(&it),utilities,graph.imports(),missing.deep_view())==
                missing_claims(V::report_pairs(selected),utilities,graph.imports(),Seq::empty()),
            decreases V::reports_left(&it).len(),
        ))]
        loop {
            let Some((name, path)) = V::next_report(&mut it) else {
                return Ok(missing);
            };
            if let Some(row) = V::claim_row(utilities, path) {
                let Some(claim) = row.field("claimModule").label() else {
                    return Err(V::Graph::error("missing claim module"));
                };
                if !V::has_dependency(graph, claim) {
                    #[cfg(verus_keep_ghost)]
                    let old_names: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(missing.deep_view()));
                    missing.push(V::copy_name(name));
                    #[cfg(verus_keep_ghost)]
                    proof! {vstd::assert_seqs_equal!(missing.deep_view(),old_names@.push(name@));}
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        allowed_claims(old(selected),utilities,graph.imports(),restore)==match out{
            Err(e)=>Err(e),Ok(())=>Ok(final(selected).deep_view())},
        out.is_err() ==> *old(selected)==*final(selected),
    ))]
    fn check_claims<V: ScopeData>(
        selected: &mut Reported,
        utilities: &RowMap<V>,
        graph: &V::Graph,
        restore: bool,
    ) -> KeyResult<V, ()> {
        let missing = find_missing(selected, utilities, graph)?;
        if report_failure(restore, false, !missing.is_empty()) {
            return Err(V::Graph::error(
                "report dependency is outside the compiler publication",
            ));
        }
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(missing.deep_view().skip(0)==missing.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=missing.len(),removed(missing.deep_view().skip(i as int),selected.deep_view())==removed(missing.deep_view(),old(selected).deep_view()),
            decreases missing.len()-i,
        ))]
        while i < missing.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(missing.deep_view().skip(i as int)[0]==missing@[i as int]@);
                assert(missing.deep_view().skip(i as int).drop_first()==missing.deep_view().skip(i+1));
            }
            V::drop_name(selected, &missing[i]);
            i += 1;
        }
        Ok(())
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    type ExtraNames=Map<Name,Set<Name>>;
    spec fn path_set(name:Name,paths:Map<Name,Name>,inputs:ExtraNames)->Set<Name>{
        if inputs.contains_key(paths[name]){inputs[paths[name]]}else{Set::empty()}
    }
    spec fn adds(roots:Set<Name>,paths:Map<Name,Name>,inputs:ExtraNames,x:Name)->bool{
        exists|n:Name| roots.contains(n) && #[trigger] path_set(n,paths,inputs).contains(x)
    }
    spec fn extended(before:Set<Name>,after:Set<Name>,roots:Set<Name>,paths:Map<Name,Name>,inputs:ExtraNames)->bool{
        forall|x:Name| #[trigger] after.contains(x)==(before.contains(x)||adds(roots,paths,inputs,x))
    }
    proof fn add_path(rest:Set<Name>,name:Name,paths:Map<Name,Name>,inputs:ExtraNames)
        ensures forall|x:Name| #[trigger] adds(rest.insert(name),paths,inputs,x)==(adds(rest,paths,inputs,x)||path_set(name,paths,inputs).contains(x)),
    {assert(rest.insert(name).contains(name));}
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        requires roots.deep_view().subset_of(reported.deep_view().dom()),
        ensures extended(old(scope).deep_view(),final(scope).deep_view(),roots.deep_view(),reported.deep_view(),inputs.deep_view()),
    ))]
    fn extend_paths<V: ScopeData>(
        scope: &mut Roots,
        roots: &Roots,
        reported: &Reported,
        inputs: &ScopeInputs,
    ) {
        let mut it = V::Graph::roots(roots);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant refs(V::Graph::remaining(&it)).to_set().subset_of(reported.deep_view().dom()),
                forall|x:Name| (#[trigger] scope.deep_view().contains(x)||adds(refs(V::Graph::remaining(&it)).to_set(),reported.deep_view(),inputs.deep_view(),x))==
                    (old(scope).deep_view().contains(x)||adds(roots.deep_view(),reported.deep_view(),inputs.deep_view(),x)),
            decreases V::Graph::remaining(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<Name>, Set<Name>)> =
                verus_exec_expr!(Ghost((refs(V::Graph::remaining(&it)), scope.deep_view())));
            let Some(name) = V::Graph::next_root(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let rest=prev@.0.to_set();
                    vstd::assert_sets_equal!(rest,Set::<Name>::empty());
                    assert forall|x:Name| ! #[trigger] adds(rest,reported.deep_view(),inputs.deep_view(),x) by {}
                }
                return;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest=refs(V::Graph::remaining(&it));
                broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
                assert(prev@.0.drop_first()==rest);
                assert(prev@.0[0]==name@);
                assert(prev@.0==seq![name@]+rest);
                vstd::assert_sets_equal!(prev@.0.to_set(),rest.to_set().insert(name@));
                assert(reported.deep_view().contains_key(name@));
                add_path(rest.to_set(),name@,reported.deep_view(),inputs.deep_view());
            }
            if let Some(extra) = V::path_inputs(inputs, reported, name) {
                V::extend_scope(scope, extra);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest=refs(V::Graph::remaining(&it)).to_set();
                let paths=reported.deep_view();
                let extras=inputs.deep_view();
                vstd::assert_sets_equal!(scope.deep_view(),prev@.1.union(path_set(name@,paths,extras)));
                assert forall|x:Name| (#[trigger] scope.deep_view().contains(x)||adds(rest,paths,extras,x))==(prev@.1.contains(x)||adds(prev@.0.to_set(),paths,extras,x)) by {}
            }
        }
    }
    struct Selection {
        wanted: Roots,
        selected: Reported,
        scope_roots: Option<Roots>,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn expanded<V:ScopeData>(graph:&V::Graph,reported:&Reported,roots:&Roots,inputs:&ScopeInputs,
                               initial:Selection,out:Selection)->bool{
        if roots.deep_view()==Set::<Name>::empty() || initial.scope_roots.is_none(){out==initial}
        else{
            let updated=out.scope_roots.unwrap().deep_view();
            let start=updated.intersect(graph.imports().dom());
            &&& out.scope_roots.is_some() && extended(initial.scope_roots.unwrap().deep_view(),updated,roots.deep_view(),reported.deep_view(),inputs.deep_view())
            &&& exists|added:Set<Name>| #[trigger] covers(graph.imports(),start,added) &&
                    minimal(graph.imports(),start,added) && out.wanted.deep_view()==initial.wanted.deep_view().union(added)
            &&& out.selected.deep_view()==chosen_rows(V::report_pairs(reported),out.wanted.deep_view(),Map::empty())
        }
    }
    spec fn selection_result<V:ScopeData>(graph:&V::Graph,reported:&Reported,roots:&Roots,inputs:&ScopeInputs,
                               initial:Selection,utilities:&RowMap<V>,failed:bool,restore:bool,out:KeyResult<V,Selection>)->bool{
        if initial.selected@.len()==0{out==Ok(initial)}
        else if failed{
            if !restore{out==Err(V::Graph::message("report utility inputs unavailable"@))}
            else{out matches Ok(s) && s.wanted==initial.wanted && s.scope_roots==initial.scope_roots &&
                s.selected.deep_view()==Map::empty() && s.selected@==Map::empty()}
        }else{
            exists|mid:Selection| #[trigger] expanded::<V>(graph,reported,roots,inputs,initial,mid) &&
              match allowed_claims(&mid.selected,utilities,graph.imports(),restore){
                Err(e)=>out==Err(e),
                Ok(rows)=>out matches Ok(s) && s.wanted==mid.wanted && s.scope_roots==mid.scope_roots && s.selected.deep_view()==rows,
              }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires all_known(graph.imports()),roots.deep_view().subset_of(reported.deep_view().dom()),
        ensures expanded::<V>(graph,reported,roots,inputs,initial,out),
    ))]
    fn expand_reports<V: ScopeData>(
        graph: &V::Graph,
        reported: &Reported,
        roots: &Roots,
        inputs: &ScopeInputs,
        initial: Selection,
    ) -> Selection {
        if V::roots_empty(roots) {
            return initial;
        }
        let Some(mut scope) = initial.scope_roots else {
            return initial;
        };
        extend_paths::<V>(&mut scope, roots, reported, inputs);
        let mut wanted = initial.wanted;
        let extra = import_closure(graph, &scope);
        V::extend_wanted(&mut wanted, extra);
        let selected = select_reports::<V>(reported, &wanted);
        Selection {
            wanted,
            selected,
            scope_roots: Some(scope),
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires all_known(graph.imports()),roots.deep_view().subset_of(reported.deep_view().dom()),
        ensures selection_result::<V>(graph,reported,roots,inputs,initial,utilities,failed,restore,out),
    ))]
    fn check_selection<V: ScopeData>(
        graph: &V::Graph,
        reported: &Reported,
        roots: &Roots,
        inputs: &ScopeInputs,
        mut initial: Selection,
        utilities: &RowMap<V>,
        failed: bool,
        restore: bool,
    ) -> KeyResult<V, Selection> {
        if V::report_count(&initial.selected) == 0 {
            return Ok(initial);
        }
        if failed {
            if report_failure(restore, true, false) {
                return Err(V::Graph::error("report utility inputs unavailable"));
            }
            V::clear_reports(&mut initial.selected);
            return Ok(initial);
        }
        let mut mid = expand_reports::<V>(graph, reported, roots, inputs, initial);
        check_claims(&mut mid.selected, utilities, graph, restore)?;
        Ok(mid)
    }
    struct Merged<V> {
        rows: RowMap<V>,
        projected: V,
        support: Roots,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    type MergeState<V>=(Map<Name,V>,V,Set<Name>);
    spec fn merge_state<V:ScopeData>(r:Merged<V>)->MergeState<V>{
        (V::by_name(&r.rows),r.projected,r.support.deep_view())
    }
    spec fn without_report<V:ScopeData>(row:V)->V{
        row.put("key"@,V::null_value()).put("compiler_input"@,*row.at("key"@)).put("report_inputs"@,V::array_value())
    }
    spec fn merge_rows<V:ScopeData>(items:ReportPairs,selected:Map<Name,Name>,state:MergeState<V>)->KeyResult<V,MergeState<V>>
        decreases items.len()
    {
        let (rows,projected,support)=state;
        if items.len()==0{Ok(state)}else{
            let name=items[0].0@;
            if selected.contains_key(name){
                let targets=projected.at("targets"@);
                let report=*targets.at(name);
                match report.at("report_inputs"@).decoded_names(){
                    Err(e)=>Err(e),
                    Ok(ns)=>merge_rows(items.drop_first(),selected,(rows.insert(name,report),
                        projected.put("targets"@,targets.put(name,V::null_value())),support.union(ns.deep_view().to_set()))),
                }
            }else if !rows.contains_key(name){
                Err(V::Graph::message("missing report row"@))
            }else{
                merge_rows(items.drop_first(),selected,(rows.insert(name,without_report(rows[name])),projected,support))
            }
        }
    }
    spec fn merged<V:ScopeData>(rows:&RowMap<V>,projected:V,reported:&Reported,selected:&Reported,out:KeyResult<V,Merged<V>>)->bool{
        merge_rows(V::report_pairs(reported),selected.deep_view(),(V::by_name(rows),projected,Set::empty()))==
            match out{Err(e)=>Err(e),Ok(result)=>Ok(merge_state(result))}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures merged(&rows,projected,reported,selected,out)))]
    fn merge_reports<V: ScopeData>(
        rows: RowMap<V>,
        projected: V,
        reported: &Reported,
        selected: &Reported,
    ) -> KeyResult<V, Merged<V>> {
        let mut current = rows;
        let mut projection = projected;
        let mut support = Roots::new();
        let mut it = V::reports(reported);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(support.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant merge_rows(V::reports_left(&it),selected.deep_view(),(V::by_name(&current),projection,support.deep_view()))==
                merge_rows(V::report_pairs(reported),selected.deep_view(),(V::by_name(&rows),projected,Set::empty())),
            decreases V::reports_left(&it).len(),
        ))]
        loop {
            let Some((name, _)) = V::next_report(&mut it) else {
                return Ok(Merged {
                    rows: current,
                    projected: projection,
                    support,
                });
            };
            if V::has_report(selected, name) {
                let report = projection.edit_json("targets").take_json(name);
                let names = report.field("report_inputs").names()?;
                V::extend_support(&mut support, names);
                V::place_row(&mut current, name, report);
            } else {
                let Some(row) = V::edit_row(&mut current, name) else {
                    return Err(V::Graph::error("missing report row"));
                };
                let compiler_input = row.take_json("key");
                *row.edit_json("compiler_input") = compiler_input;
                *row.edit_json("report_inputs") = V::empty_array();
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn scope_fields<V:ScopeData>(base:V,selection:&Selection,rows:Map<Name,V>,projected:V,supporting:Set<Name>)->V{
        base.put("supporting"@,V::sorted_json(supporting.difference(selection.wanted.deep_view())))
            .put("targets"@,V::encoded_rows(rows))
            .put("scope_roots"@,V::scope_value(selection.scope_roots))
            .put("wanted"@,V::sorted_json(selection.wanted.deep_view()))
            .put("selected"@,V::reported_json(selection.selected.deep_view()))
            .put("empty_projections"@,*projected.at("empty_projections"@))
    }
    spec fn projection_result<V:ScopeData>(base:V,graph:&V::Graph,rows:&RowMap<V>,reported:&Reported,selection:&Selection,
                                utilities:&RowMap<V>,prior:ReportLog<V>,end:ReportLog<V>,out:KeyResult<V,V>)->bool{
        let req=V::projection(V::by_name(rows),selection.selected.deep_view(),V::by_name(utilities));
        (out.is_err() && end==prior.push(ReportStep::Project(req,out))) ||
        (exists|value:V| end==#[trigger] prior.push(ReportStep::Project(req,Ok(value))) &&
            projection_rows(base,graph.imports(),selection,
                merge_rows(V::report_pairs(reported),selection.selected.deep_view(),(V::by_name(rows),value,Set::empty())),out))
    }
    spec fn support_closure(g:Imports,start:Set<Name>)->Set<Name>{
        choose|xs:Set<Name>| #[trigger] covers(g,start,xs) && minimal(g,start,xs)
    }
    proof fn closed_projection<V:ScopeData>(base:V,g:Imports,s:&Selection,m:MergeState<V>,needed:Set<Name>)
        requires covers(g,m.2.intersect(g.dom()),needed),minimal(g,m.2.intersect(g.dom()),needed),
        ensures projection_rows(base,g,s,Ok(m),Ok(scope_fields(base,s,m.0,m.1,needed))),
    {
        let start=m.2.intersect(g.dom());
        assert(exists|xs:Set<Name>| #[trigger] covers(g,start,xs) && minimal(g,start,xs));
        let closure=support_closure(g,start);
        assert(covers(g,start,closure) && minimal(g,start,closure));
        vstd::assert_sets_equal!(closure,needed);
    }
    spec fn projection_rows<V:ScopeData>(base:V,g:Imports,selection:&Selection,rows:KeyResult<V,MergeState<V>>,out:KeyResult<V,V>)->bool{
        match rows{
            Err(e)=>out==Err(e),
            Ok(m)=>{
                let start=m.2.intersect(g.dom());
                let needed=support_closure(g,start);
                covers(g,start,needed) && minimal(g,start,needed) &&
                   out==Ok(scope_fields(base,selection,m.0,m.1,needed))
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires all_known(graph.imports()),
        ensures projection_result(output,graph,&rows,reported,selection,utilities,old(io).steps(),final(io).steps(),out),
    ))]
    fn project_scope<V: ScopeData, P: ReportReader<V>>(
        output: V,
        graph: &V::Graph,
        rows: RowMap<V>,
        reported: &Reported,
        selection: &Selection,
        utilities: &RowMap<V>,
        io: &mut P,
    ) -> KeyResult<V, V> {
        let projected = io.project(V::projection_json(&rows, &selection.selected, utilities))?;
        #[cfg(verus_keep_ghost)]
        let orig: Ghost<(V, RowMap<V>, V)> = verus_exec_expr!(Ghost((output, rows, projected)));
        let Merged {
            rows,
            mut projected,
            support,
        } = merge_reports(rows, projected, reported, &selection.selected)?;
        #[cfg(verus_keep_ghost)]
        let merged_view: Ghost<MergeState<V>> =
            verus_exec_expr!(Ghost((V::by_name(&rows), projected, support.deep_view())));
        #[cfg(verus_keep_ghost)]
        proof! {
          assert(merge_rows(V::report_pairs(reported),selection.selected.deep_view(),(V::by_name(&orig@.1),orig@.2,Set::empty()))==Ok(merged_view@));
          let req=V::projection(V::by_name(&orig@.1),selection.selected.deep_view(),V::by_name(utilities));
          assert(io.steps()==old(io).steps().push(ReportStep::Project(req,Ok(orig@.2))));
        }
        let supporting = import_closure(graph, &support);
        #[cfg(verus_keep_ghost)]
        let expected: Ghost<V> = verus_exec_expr!(Ghost(scope_fields(
            output,
            selection,
            V::by_name(&rows),
            projected,
            supporting.deep_view()
        )));
        let mut output = output;
        *output.edit_json("supporting") = V::support_json(&supporting, &selection.wanted);
        *output.edit_json("targets") = V::rows_json(&rows);
        *output.edit_json("scope_roots") = V::scope_json(&selection.scope_roots);
        *output.edit_json("wanted") = V::wanted_json(&selection.wanted);
        *output.edit_json("selected") = V::reports_json(&selection.selected);
        *output.edit_json("empty_projections") = projected.take_json("empty_projections");
        #[cfg(verus_keep_ghost)]
        proof! {assert(output==expected@);
            let start=merged_view@.2.intersect(graph.imports().dom());
            assert(covers(graph.imports(),start,supporting.deep_view()));
            assert(minimal(graph.imports(),start,supporting.deep_view()));
            assert(output==scope_fields(orig@.0,selection,merged_view@.0,merged_view@.1,supporting.deep_view()));
            closed_projection(orig@.0,graph.imports(),selection,merged_view@,supporting.deep_view());
            assert(projection_result(orig@.0,graph,&orig@.1,reported,selection,utilities,old(io).steps(),io.steps(),Ok(output)));
        }
        Ok(output)
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn after_inputs<V:ScopeData>(base:V,graph:&V::Graph,rows:&RowMap<V>,reported:&Reported,roots:&Roots,initial:Selection,
            inputs:UtilityInputs<V>,checkout:bool,restore:bool,prior:ReportLog<V>,end:ReportLog<V>,out:KeyResult<V,V>)->bool{
        if initial.selected@.len()!=0 && inputs.utilities.is_none() && !inputs.failed{
            end==prior && out==Ok(base)
        }else{
            exists|utilities:RowMap<V>,result:KeyResult<V,Selection>|
                #[trigger] selection_result::<V>(graph,reported,roots,&inputs.scopes,initial,&utilities,inputs.failed,restore,result)
                && (match inputs.utilities{Some(rows)=>utilities==rows,None=>utilities@==Map::empty()})
                && match result{
                    Err(e)=>end==prior && out==Err(e),
                    Ok(s)=>{
                        let header=if checkout{base.put("reported"@,V::reported_json(reported.deep_view())).put("utilities"@,V::encoded_rows(V::by_name(&utilities)))}else{base};
                        projection_result(header,graph,rows,reported,&s,&utilities,prior,end,out)
                    },
                }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires all_known(graph.imports()),roots.deep_view().subset_of(reported.deep_view().dom()),
        ensures after_inputs(base,graph,&rows,reported,roots,initial,inputs,checkout,restore,old(io).steps(),final(io).steps(),out),
    ))]
    fn finish_scope<V: ScopeData, P: ReportReader<V>>(
        base: V,
        graph: &V::Graph,
        rows: RowMap<V>,
        reported: &Reported,
        roots: &Roots,
        initial: Selection,
        inputs: UtilityInputs<V>,
        checkout: bool,
        restore: bool,
        io: &mut P,
    ) -> KeyResult<V, V> {
        // Resolve the parser scope before any claim or utility references expand it.
        if V::report_count(&initial.selected) != 0 && inputs.utilities.is_none() && !inputs.failed {
            return Ok(base);
        }
        let utilities = match inputs.utilities {
            Some(xs) => xs,
            None => RowMap::new(),
        };
        let mut output = base;
        if checkout {
            *output.edit_json("reported") = V::reports_json(reported);
            *output.edit_json("utilities") = V::rows_json(&utilities);
        }
        let selection = check_selection(
            graph,
            reported,
            roots,
            &inputs.scopes,
            initial,
            &utilities,
            inputs.failed,
            restore,
        )?;
        project_scope(output, graph, rows, reported, &selection, &utilities, io)
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn parser_subset<V:ScopeData>(selected:&Reported,requested:bool,subset:Option<Vec<&String>>)->bool{
        match subset{
            Some(xs)=>requested && 0<subset_chars(V::report_pairs(selected),0)<64000 &&
                xs@==V::report_pairs(selected).map_values(|p:(&String,&String)|p.0),
            None=>!requested || subset_chars(V::report_pairs(selected),0)==0 || subset_chars(V::report_pairs(selected),0)>=64000,
        }
    }
    spec fn initial_result<V:ScopeData>(req:Scope<V>,reported:&Reported,graph:&V::Graph,wanted:Roots,checkout:bool,
                reads:UtilityLog<V>,read_end:UtilityLog<V>,prior:ReportLog<V>,end:ReportLog<V>,out:KeyResult<V,V>)->bool{
        let initial=UtilityInputs{scopes:req.scope_inputs,utilities:req.utilities,failed:req.utility_error};
        exists|selected:Reported,roots:Roots,subset:Option<Vec<&String>>,inputs:KeyResult<V,UtilityInputs<V>>|{
            let header=#[trigger] V::header(subset,roots.deep_view(),wanted.deep_view(),selected.deep_view());
            &&& selected.deep_view()==chosen_rows(V::report_pairs(reported),wanted.deep_view(),Map::empty())
            &&& roots.deep_view()==match req.requested{None=>Set::empty(),Some(names)=>names.deep_view().intersect(selected.deep_view().dom())}
            &&& parser_subset::<V>(&selected,req.requested.is_some(),subset)
            &&& #[trigger] workspace_result(checkout,selected@.len() as usize,subset,initial,req.restore_only,reads,read_end,inputs)
            &&& match inputs{
                Err(e)=>prior==end && out==Err(e),
                Ok(data)=>after_inputs(header,graph,&req.targets,reported,&roots,Selection{wanted,selected,scope_roots:req.scope_roots},
                    data,checkout,req.restore_only,prior,end,out),
            }
        }
    }
    spec fn resolved<V:ScopeData>(req:Scope<V>,checkout:bool,reads:UtilityLog<V>,read_end:UtilityLog<V>,prior:ReportLog<V>,end:ReportLog<V>,out:KeyResult<V,V>)->bool{
        match report_graph_rows(V::input_pairs(&req.targets),Map::empty()){
            Err(e)=>prior==end && reads==read_end && out==Err(e),
            Ok(g)=>exists|graph:V::Graph,reported:Reported,result:KeyResult<V,Roots>|
                graph.imports()==g && (match req.reported{None=>reported.deep_view()==Map::empty() && reported@==Map::empty(),Some(m)=>reported==m})
                && #[trigger] reached::<V>(&graph,&reported,&req.requested,result) &&
                match result{
                    Err(e)=>prior==end && reads==read_end && out==Err(e),
                    Ok(wanted)=>initial_result(req,&reported,&graph,wanted,checkout,reads,read_end,prior,end,out),
                },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        resolved(req,checkout,old(workspace).log(),final(workspace).log(),old(io).steps(),final(io).steps(),out),
    ))]
    fn resolve_scope<V: ScopeData, W: Workspace<V>, P: ReportReader<V>>(
        req: Scope<V>,
        checkout: bool,
        workspace: &mut W,
        io: &mut P,
    ) -> KeyResult<V, V> {
        let reported = match req.reported {
            Some(m) => m,
            None => V::empty_reports(),
        };
        let graph = report_graph(SourceRows::Scope(V::rows(&req.targets)))?;
        let wanted = wanted_reports::<V>(&graph, &reported, &req.requested)?;
        let selected = select_reports::<V>(&reported, &wanted);
        let roots = match &req.requested {
            Some(names) => selected_roots::<V>(names, &selected),
            None => Roots::new(),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            if req.requested.is_none(){vstd::assert_sets_equal!(roots.deep_view(),Set::<Name>::empty());}
            assert(roots.deep_view()==match req.requested{None=>Set::empty(),Some(names)=>names.deep_view().intersect(selected.deep_view().dom())});
        }
        let subset = report_subset::<V>(&selected, req.requested.is_some());
        #[cfg(verus_keep_ghost)]
        proof! {assert(parser_subset::<V>(&selected,req.requested.is_some(),subset));}
        let output = V::header_json(&subset, &roots, &wanted, &selected);
        let read = workspace_inputs(
            checkout,
            V::report_count(&selected),
            subset,
            UtilityInputs {
                scopes: req.scope_inputs,
                utilities: req.utilities,
                failed: req.utility_error,
            },
            req.restore_only,
            workspace,
        );
        #[cfg(verus_keep_ghost)]
        proof! {
            let init=UtilityInputs{scopes:req.scope_inputs,utilities:req.utilities,failed:req.utility_error};
            assert(workspace_result(checkout,selected@.len() as usize,subset,init,req.restore_only,old(workspace).log(),workspace.log(),read));
            assert(output==V::header(subset,roots.deep_view(),wanted.deep_view(),selected.deep_view()));
        }
        let inputs = read?;
        finish_scope(
            output,
            &graph,
            req.targets,
            &reported,
            &roots,
            Selection {
                wanted,
                selected,
                scope_roots: req.scope_roots,
            },
            inputs,
            checkout,
            req.restore_only,
            io,
        )
    }

    type Reported = BTreeMap<String, String>;

    #[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    struct Checkout<V> {
        targets: BTreeMap<String, V>,
        requested: Option<Roots>,
        scope_roots: Option<Roots>,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        restore_only: bool,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum ReportStep<V:KeyData>{
        Modules(KeyResult<V,Option<Reported>>),
        Compiler(usize,KeyResult<V,V>),
        Resolve(Scope<V>,bool,KeyResult<V,V>),
        Project(V,KeyResult<V,V>),
    }
    type ReportLog<V>=Seq<ReportStep<V>>;
    trait ReportReader<V:KeyData>{
        spec fn steps(&self)->ReportLog<V>;
        spec fn strict(data:Seq<u8>)->KeyResult<V,Checkout<V>>;
        spec fn scope(data:Seq<u8>)->KeyResult<V,Scope<V>>;
        spec fn value(data:Seq<u8>)->KeyResult<V,V>;
        fn decode_checkout(data:&[u8])->(r:KeyResult<V,Checkout<V>>) ensures r==Self::strict(data@);
        fn decode_scope(data:&[u8])->(r:KeyResult<V,Scope<V>>) ensures r==Self::scope(data@);
        fn decode_project(data:&[u8])->(r:KeyResult<V,V>) ensures r==Self::value(data@);
        fn modules(&mut self)->(r:KeyResult<V,Option<Reported>>)
            ensures final(self).steps()==old(self).steps().push(ReportStep::Modules(r));
        fn resolve(&mut self,req:Scope<V>,checkout:bool)->(r:KeyResult<V,V>)
            ensures final(self).steps()==old(self).steps().push(ReportStep::Resolve(req,checkout,r));
        fn project(&mut self,req:V)->(r:KeyResult<V,V>)
            ensures final(self).steps()==old(self).steps().push(ReportStep::Project(req,r));
    }
    spec fn checkout_request<V>(data:Checkout<V>,reports:Option<Reported>,req:Scope<V>)->bool{
        &&& req.targets==data.targets
        &&& req.requested==data.requested
        &&& req.scope_roots==data.scope_roots
        &&& req.restore_only==data.restore_only
        &&& req.reported==reports
        &&& req.scope_inputs@==Map::empty()
        &&& req.utilities.is_none()
        &&& !req.utility_error
    }
    spec fn checked_out<V:KeyData,S:ReportReader<V>>(data:Seq<u8>,prior:ReportLog<V>,end:ReportLog<V>,r:KeyResult<V,V>)->bool{
        match S::strict(data){
            Err(e)=>end==prior && r==Err(e),
            Ok(c)=>(r matches Err(e) && end==prior.push(ReportStep::Modules(Err(e)))) ||
                exists|reports:Option<Reported>,req:Scope<V>| #[trigger] checkout_request(c,reports,req)
                    && end==prior.push(ReportStep::Modules(Ok(reports))).push(ReportStep::Resolve(req,true,r)),
        }
    }
    spec fn report_action<V:KeyData,S:ReportReader<V>>(input:KeyResult<V,Vec<u8>>,mode:ReportMode,
            prior:ReportLog<V>,end:ReportLog<V>,r:KeyResult<V,V>)->bool{
        match input {
            Err(e)=>end==prior && r==Err(e),
            Ok(data)=>match mode{
                ReportMode::Checkout=>checked_out::<V,S>(data@,prior,end,r),
                ReportMode::Report(true)=>match S::scope(data@){
                    Err(e)=>end==prior && r==Err(e),
                    Ok(req)=>end==prior.push(ReportStep::Resolve(req,false,r)),
                },
                ReportMode::Report(false)=>match S::value(data@){
                    Err(e)=>end==prior && r==Err(e),
                    Ok(req)=>end==prior.push(ReportStep::Project(req,r)),
                },
            },
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait ReportReader<V: KeyData> {
        fn decode_checkout(data: &[u8]) -> KeyResult<V, Checkout<V>>;
        fn decode_scope(data: &[u8]) -> KeyResult<V, Scope<V>>;
        fn decode_project(data: &[u8]) -> KeyResult<V, V>;
        fn modules(&mut self) -> KeyResult<V, Option<Reported>>;
        fn resolve(&mut self, req: Scope<V>, checkout: bool) -> KeyResult<V, V>;
        fn project(&mut self, req: V) -> KeyResult<V, V>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl ReportReader<Value> for Native {
        // verus-boundary c890ff611c326bf4822df30ed9f09d0c8fd9aaf8ca670b5f08db381781b76990 Deserialize the supplied bytes with the original serde deny_unknown_fields checkout schema.
        fn decode_checkout(data: &[u8]) -> Result<Checkout<Value>> {
            Ok(serde_json::from_slice(data)?)
        }
        // verus-boundary 214f48b26bbf1403465191ca51c9fe2dcdf8feb41ce2c2d9ab0736201f1e8e6d Deserialize the supplied bytes with the original serde scope schema and default fields.
        fn decode_scope(data: &[u8]) -> Result<Scope<Value>> {
            Ok(serde_json::from_slice(data)?)
        }
        // verus-boundary 9efd57fae486cbf4d03a9f9b24ac735866f214c0b9da68447eb4fc3f33f59edc Decode the supplied projection input as a serde_json value.
        fn decode_project(data: &[u8]) -> Result<Value> {
            Ok(serde_json::from_slice(data)?)
        }
        // verus-boundary e9b1faefb63f16c04decbd192c13f4a37dbf747c925e7d7f31f1f3d563031bd7 Forward the report_selection modules observation without interpreting its result.
        fn modules(&mut self) -> Result<Option<Reported>> {
            crate::report_selection::runtime::modules()
        }
        // verus-boundary cd67b48d3996817f9a55fe6888ecdc0cdd2c7552352bb64030ffbcaa571139cf Forward the original request and checkout flag to resolve_scope with native workspace and projection readers.
        fn resolve(&mut self, req: Scope<Value>, checkout: bool) -> Result<Value> {
            resolve_scope(req, checkout, self, &mut Native)
        }
        // verus-boundary c4b020e551224b50276dca71a9bbb6ea809eb6500ff2eb22c49f006e650175d3 Forward the decoded projection unchanged to project_reports, a separate proof obligation.
        fn project(&mut self, req: Value) -> Result<Value> {
            project_reports(req)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(req=>ensures checkout_request(data,reported,req)))]
    fn checkout_scope<V>(data: Checkout<V>, reported: Option<Reported>) -> Scope<V> {
        Scope {
            targets: data.targets,
            reported,
            requested: data.requested,
            scope_roots: data.scope_roots,
            restore_only: data.restore_only,
            scope_inputs: BTreeMap::new(),
            utilities: None,
            utility_error: false,
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        checked_out::<V,S>(data@,old(io).steps(),final(io).steps(),out),
    ))]
    fn read_checkout<V: KeyData, S: ReportReader<V>>(data: &[u8], io: &mut S) -> KeyResult<V, V> {
        let input = S::decode_checkout(data)?;
        let reported = io.modules()?;
        let req = checkout_scope(input, reported);
        io.resolve(req, true)
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary c464df58541a4f103e833ee5bbd30fe8bb7ec1a4ba9e7fac8cd2bae01b2956d1 Bind the native report reader to read_checkout with the supplied byte slice.
    pub(crate) fn checkout_reports(data: &[u8]) -> Result<Value> {
        read_checkout(data, &mut Native)
    }

    enum ReportMode {
        Checkout,
        Report(bool),
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        report_action::<V,S>(input,mode,old(io).steps(),final(io).steps(),out),
    ))]
    fn report_input<V: KeyData, S: ReportReader<V>>(
        input: KeyResult<V, Vec<u8>>,
        mode: ReportMode,
        io: &mut S,
    ) -> KeyResult<V, V> {
        let data = input?;
        match mode {
            ReportMode::Checkout => read_checkout(data.as_slice(), io),
            ReportMode::Report(scope) => {
                if scope {
                    io.resolve(S::decode_scope(data.as_slice())?, false)
                } else {
                    io.project(S::decode_project(data.as_slice())?)
                }
            }
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
        match result{
            Ok(v)=>code==0 && final(io).events()==old(io).events().push(KeyEvent::Output(v)),
            Err(e)=>code==1 && final(io).events()==old(io).events().push(KeyEvent::Diagnostic("report targets: "@,e)),
        },
    ))]
    fn report_result<A, V, E, C: KeyConsole<A, V, E>>(
        result: std::result::Result<V, E>,
        io: &mut C,
    ) -> u8 {
        match result {
            Ok(value) => {
                io.stdout(value);
                0
            }
            Err(e) => {
                io.stderr("report targets: ", e);
                1
            }
        }
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 98a8815aa96f760d85bca7eb2adf5a9a672652bc4ebd0f757890a5e6a8186ed9 Pass the native file read to report_input in checkout mode, bind the streams and convert the verified status to ExitCode.
    pub fn checkout(file: &std::ffi::OsStr) -> ExitCode {
        ExitCode::from(report_result(
            report_input(
                fs::read(file).map_err(Into::into),
                ReportMode::Checkout,
                &mut Native,
            ),
            &mut Native,
        ))
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary f9f25fd3b801ec41f9de49174e3026c94ad97eaecb1803402d87dd4fe5489acd Pass the unmodified scope flag and native file read to report_input, bind the streams and convert the verified status to ExitCode.
    pub fn report(file: &std::ffi::OsStr, scope: bool) -> ExitCode {
        ExitCode::from(report_result(
            report_input(
                fs::read(file).map_err(Into::into),
                ReportMode::Report(scope),
                &mut Native,
            ),
            &mut Native,
        ))
    }

    // The native reader owns the platform lookup. Its two failure cases are
    // modeled separately so a refusal keeps its original error identity.
    #[cfg(verus_keep_ghost)]
    verus! {
    struct EnvError { id:int }
    enum Failure { Unsupported(String), Refused(EnvError) }
    trait EnvironmentReader {
        spec fn observation(&self,dir:Name,os:Name,arch:Name)->std::result::Result<Env,Failure>;
        spec fn boxed(msg:Name)->EnvError;
        fn read(self,dir:&str,os:&str,arch:&str)->(out:std::result::Result<Env,Failure>)
            ensures out==self.observation(dir@,os@,arch@);
        fn unsupported(msg:String)->(e:EnvError) ensures e==Self::boxed(msg@);
    }
    }
    #[cfg(not(verus_keep_ghost))]
    type EnvError = Box<dyn Error>;
    #[cfg(not(verus_keep_ghost))]
    use crate::Failure;
    #[cfg(not(verus_keep_ghost))]
    trait EnvironmentReader {
        fn read(self, dir: &str, os: &str, arch: &str) -> std::result::Result<Env, Failure>;
        fn unsupported(msg: String) -> EnvError;
    }
    #[cfg(not(verus_keep_ghost))]
    impl EnvironmentReader for Native {
        // verus-boundary 22056c6155de79af278d6d5cfa9432bbae342da4aab9606c54889ad1f2f2544d Pass the supplied directory, system and machine unchanged to the publication binary environment reader.
        fn read(self, dir: &str, os: &str, arch: &str) -> std::result::Result<Env, Failure> {
            crate::environment(
                Path::new(dir),
                crate::Platform {
                    system: os.into(),
                    machine: arch.into(),
                },
            )
        }
        // verus-boundary b6fee252efc565a56375f006d5742550f228b653da125aaddc85d1303fb6bb86 Box the original unsupported message using the standard library error conversion.
        fn unsupported(msg: String) -> EnvError {
            Box::<dyn Error>::from(msg)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==match reader.observation("."@,if os@=="macos"@ {"darwin"@} else {os@}, arch@){
            Ok(value)=>Ok(value),
            Err(Failure::Refused(e))=>Err(e),
            Err(Failure::Unsupported(msg))=>Err(S::boxed(msg@)),
        },
    ))]
    fn host_environment<S: EnvironmentReader>(
        os: &str,
        arch: &str,
        reader: S,
    ) -> std::result::Result<Env, EnvError> {
        let system = if os == "macos" { "darwin" } else { os };
        match reader.read(".", system, arch) {
            Ok(value) => Ok(value),
            Err(Failure::Refused(err)) => Err(err),
            Err(Failure::Unsupported(msg)) => Err(S::unsupported(msg)),
        }
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 3bde8c3c5b4995fcc507aa1544df6b281cfb83ea413fa5754ddea4ef6993c850 Read std::env::consts OS and ARCH and forward both unchanged to host_environment with the native reader.
    pub(crate) fn current_environment() -> Result<crate::Environment> {
        host_environment(env::consts::OS, env::consts::ARCH, Native)
    }

    #[cfg(test)]
    #[test]
    fn host_environment_maps_only_macos_and_preserves_refusals() {
        struct PlatformRead(
            &'static str,
            &'static str,
            std::result::Result<Env, Failure>,
        );
        impl EnvironmentReader for PlatformRead {
            fn read(self, dir: &str, os: &str, arch: &str) -> std::result::Result<Env, Failure> {
                assert_eq!((dir, os, arch), (".", self.0, self.1));
                self.2
            }
            fn unsupported(msg: String) -> EnvError {
                <Native as EnvironmentReader>::unsupported(msg)
            }
        }
        let env = (
            "toolchain".to_owned(),
            vec!["r/arm".to_owned()],
            "platform".to_owned(),
        );
        assert_eq!(
            host_environment(
                "macos",
                "aarch64",
                PlatformRead("darwin", "aarch64", Ok(env.clone()))
            )
            .unwrap(),
            env
        );
        let err = std::io::Error::other("refused");
        let refused = host_environment(
            "linux",
            "x86_64",
            PlatformRead("linux", "x86_64", Err(Failure::Refused(Box::new(err)))),
        )
        .unwrap_err();
        assert_eq!(
            refused
                .downcast_ref::<std::io::Error>()
                .unwrap()
                .to_string(),
            "refused"
        );
        let unsupported = host_environment(
            "MacOS",
            "other",
            PlatformRead(
                "MacOS",
                "other",
                Err(Failure::Unsupported("unsupported".into())),
            ),
        )
        .unwrap_err();
        assert_eq!(unsupported.to_string(), "unsupported");
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary bbadb6f0a98cab292ba7ccb3e6eab86e585a0f4dc9a4d4e2fb502bb0169f1906 Forward the supplied native roots to keyed_targets in non-planning mode and drop only the auxiliary directory.
    pub(crate) fn targets(args: &[OsString]) -> Result<Value> {
        keyed_targets(args, false, &mut KeyReader(None)).map(|(data, _)| data)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 0d3aa538acef0f4df7a0d9bde3dcfa1f9cb8b3863aaf45b73a17bd59ba6173a6 Supply the checked root spelling to the ordinary key pipeline. A missing historical observation is not a reason to change the original selection.
    pub(crate) fn replay_targets(args: &[OsString], source: &str) -> Option<Value> {
        let pair = crate::compiler_alias::runtime::inputs(source)?;
        let mut reader = KeyReader(Some(pair));
        keyed_targets(args, false, &mut reader).ok().map(|(data, _)| data)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait InstallReader<V:KeyData>:ReportReader<V>{
        type Arg;
        spec fn as_root(arg:&Self::Arg)->Option<&str>;
        fn root_name(arg:&Self::Arg)->(name:Option<&str>) ensures name==Self::as_root(arg);
        fn compiler(&mut self,args:&[Self::Arg])->(out:KeyResult<V,V>)
            ensures final(self).steps()==old(self).steps().push(ReportStep::Compiler(args.len(),out));
    }
    spec fn decoded_roots<V:KeyData,S:InstallReader<V>>(args:Seq<S::Arg>,names:Set<Name>)->KeyResult<V,Set<Name>>
        decreases args.len()
    {
        if args.len()==0{Ok(names)}
        else{match S::as_root(&args[0]){
            None=>Err(V::Graph::message("invalid root"@)),
            Some(s)=>decoded_roots::<V,S>(args.drop_first(),names.insert(s@)),
        }}
    }
    spec fn contains_all<V:KeyData>(data:&V,names:Set<Name>)->bool{
        forall|name:Name| #[trigger] names.contains(name) ==> data.member(name).is_some()
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait InstallReader<V: KeyData>: ReportReader<V> {
        type Arg;
        fn root_name(arg: &Self::Arg) -> Option<&str>;
        fn compiler(&mut self, args: &[Self::Arg]) -> KeyResult<V, V>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl InstallReader<Value> for Native {
        type Arg = OsString;
        // verus-boundary ead6555e60cab066345f93affaf59c39079ec9d4f1d611bbdbef8e92874c6739 Borrow a native argument as UTF-8 with OsStr::to_str, preserving absence on invalid encoding.
        fn root_name(arg: &OsString) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary b4678a3718e6af2781a2c265f4be84ab88a9587f75c603e5d5a96e033cc9b87c Pass through the supplied native arguments to the original compiler targets reader.
        fn compiler(&mut self, args: &[OsString]) -> Result<Value> {
            targets(args)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        decoded_roots::<V,S>(args@,Set::empty())==match out{Err(e)=>Err(e),Ok(xs)=>Ok(xs.deep_view())},
    ))]
    fn restore_roots<V: KeyData, S: InstallReader<V>>(args: &[S::Arg]) -> KeyResult<V, Roots> {
        let mut roots = Roots::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(args@.skip(0)==args@);vstd::assert_sets_equal!(roots.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=args.len(),decoded_roots::<V,S>(args@.skip(i as int),roots.deep_view())==decoded_roots::<V,S>(args@,Set::empty()),
            decreases args.len()-i,
        ))]
        while i < args.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(args@.skip(i as int)[0]==args@[i as int]);
                assert(args@.skip(i as int).drop_first()==args@.skip(i+1));
            }
            let Some(root) = S::root_name(&args[i]) else {
                return Err(V::Graph::error("invalid root"));
            };
            V::store_root(&mut roots, root);
            i += 1;
        }
        Ok(roots)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==contains_all(data,roots.deep_view())))]
    fn all_roots<V: KeyData>(data: &V, roots: &Roots) -> bool {
        let mut iter = V::Graph::roots(roots);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant contains_all(data,refs(V::Graph::remaining(&iter)).to_set())==contains_all(data,roots.deep_view()),
            decreases V::Graph::remaining(&iter).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(V::Graph::remaining(&iter)));
            let Some(name) = V::Graph::next_root(&mut iter) else {
                return true;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest=refs(V::Graph::remaining(&iter));
                assert(refs(prev@).drop_first()==rest);
                assert(refs(prev@)[0]==name@);
                broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
                assert(refs(prev@)==seq![name@]+rest);
                vstd::assert_sets_equal!(refs(prev@).to_set(),rest.to_set().insert(name@));
                let total=refs(prev@).to_set();
                if contains_all(data,total){
                    assert(total.contains(name@));
                    assert forall|k:Name| #[trigger] rest.to_set().contains(k) implies data.member(k).is_some() by {assert(total.contains(k));}
                }else if contains_all(data,rest.to_set()) && data.member(name@).is_some(){
                    assert forall|k:Name| #[trigger] total.contains(k) implies data.member(k).is_some() by {
                        if k!=name@{assert(rest.to_set().contains(k));}
                    }
                }
                assert(contains_all(data,refs(prev@).to_set())==(contains_all(data,rest.to_set()) && data.member(name@).is_some()));
            }
            if data.entry(name.as_str()).is_none() {
                return false;
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn applied<V:KeyData>(data:V,projection:&V,names:Seq<Name>)->KeyResult<V,V>
        decreases names.len()
    {
        if names.len()==0{Ok(data)}
        else{
            let name=names[0];
            let with_report=data.with_report(name,*projection.at("targets"@).at(name));
            match projection.at("selected"@).at(name).as_name(){
                None=>Err(V::Graph::message("invalid report path"@)),
                Some(p)=>applied(with_report.with_utility(name,*projection.at("utilities"@).at(p@)),projection,names.drop_first())
            }
        }
    }
    spec fn install_rows<V:KeyData>(data:V,projection:&V)->KeyResult<V,V>{
        match projection.at("selected"@).object_keys(){
            None=>Err(V::Graph::message("invalid report scope"@)),
            Some(xs)=>applied(data,projection,xs),
        }
    }
    spec fn keep_original<V:KeyData>(data:V,projection:&V)->KeyResult<V,V>{
        match projection.at("wanted"@).as_name_set(){
            Err(e)=>Err(e),
            Ok(wanted)=>match projection.at("supporting"@).as_name_set(){
                Err(e)=>Err(e),
                Ok(support)=>match install_rows(data,projection){
                    Err(e)=>Err(e),
                    Ok(all)=>if !all.target_object(){Err(V::Graph::message("missing compiler targets"@))}
                        else{Ok(all.filtered(wanted.deep_view().union(support.deep_view())))}
                }
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==install_rows(data,projection)))]
    fn apply_reports<V: KeyData>(data: V, projection: &V) -> KeyResult<V, V> {
        let mut current = data;
        let selected = projection.field("selected");
        let Some(mut it) = selected.fields() else {
            return Err(V::Graph::error("invalid report scope"));
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant selected==projection.at("selected"@),applied(current,projection,V::remaining(&it))==install_rows(data,projection),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some(name) = V::next_field(&mut it) else {
                return Ok(current);
            };
            current.report_row(name, projection.field("targets").field(name));
            let Some(path) = selected.field(name).label() else {
                return Err(V::Graph::error("invalid report path"));
            };
            current.utility_row(name, projection.field("utilities").field(path));
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==keep_original(data,projection)))]
    fn installed_projection<V: KeyData>(data: V, projection: &V) -> KeyResult<V, V> {
        let wanted = projection.field("wanted").name_set()?;
        let supporting = projection.field("supporting").name_set()?;
        let mut out = apply_reports(data, projection)?;
        // Projected keys also bind report inputs. Retain the original compiler rows.
        if out.filter_targets(&wanted, &supporting).is_none() {
            return Err(V::Graph::error("missing compiler targets"));
        }
        Ok(out)
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    type Restored<V>=KeyResult<V,Option<V>>;
    spec fn restore_request<V>(rows:BTreeMap<String,V>,reports:Reported,roots:Set<Name>,req:Scope<V>)->bool{
        &&& req.targets==rows
        &&& req.reported==Some(reports)
        &&& req.requested matches Some(r) && r.deep_view()==roots
        &&& req.scope_roots==req.requested
        &&& req.restore_only
        &&& req.scope_inputs@==Map::empty()
        &&& req.utilities.is_none()
        &&& !req.utility_error
    }
    spec fn selected_projection<V:KeyData>(data:V,req:Scope<V>,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)->bool{
        (out matches Err(e) && end==prior.push(ReportStep::Resolve(req,true,Err(e)))) ||
        exists|projection:V| end==#[trigger] prior.push(ReportStep::Resolve(req,true,Ok(projection)))
            && out==match keep_original(data,&projection){Err(e)=>Err(e),Ok(value)=>Ok(Some(value))}
    }
    spec fn restore_from<V:KeyData>(data:V,reported:Reported,names:Set<Name>,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)->bool{
        let targets=data.at("targets"@);
        if !contains_all(targets,names){end==prior && out==Ok(None)}
        else{match targets.as_compiler_rows(){
            Err(e)=>end==prior && out==Err(e),
            Ok(rows)=>exists|req:Scope<V>| #[trigger] restore_request(rows,reported,names,req) &&
                selected_projection(data,req,prior,end,out),
        }}
    }
    spec fn observed_targets<V:KeyData>(data:V,reported:Reported,names:Set<Name>,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)->bool{
        restore_from(data,reported,names,prior.push(ReportStep::Compiler(0,Ok(data))),end,out)
    }
    spec fn after_roots<V:KeyData>(reported:Reported,names:Set<Name>,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)->bool{
        (out matches Err(e) && end==prior.push(ReportStep::Compiler(0,Err(e)))) ||
        exists|data:V| #[trigger] observed_targets(data,reported,names,prior,end,out)
    }
    spec fn from_registration<V:KeyData,S:InstallReader<V>>(args:Seq<S::Arg>,reported:Reported,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)->bool{
        if reported@.len()==0{end==prior && out==Ok(None)}
        else{match decoded_roots::<V,S>(args,Set::empty()){
            Err(e)=>end==prior && out==Err(e),
            Ok(names)=>after_roots(reported,names,prior,end,out),
        }}
    }
    proof fn used_targets<V:KeyData,S:InstallReader<V>>(args:Seq<S::Arg>,reported:Reported,names:Set<Name>,data:V,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)
        requires reported@.len()>0, decoded_roots::<V,S>(args,Set::empty())==Ok(names),
            observed_targets(data,reported,names,prior,end,out),
        ensures from_registration::<V,S>(args,reported,prior,end,out)
    {
        assert(after_roots(reported,names,prior,end,out));
    }
    spec fn installed_reports<V:KeyData,S:InstallReader<V>>(args:Seq<S::Arg>,prior:ReportLog<V>,end:ReportLog<V>,out:Restored<V>)->bool{
        (out matches Err(e) && end==prior.push(ReportStep::Modules(Err(e)))) ||
        (out==Ok(None) && end==prior.push(ReportStep::Modules(Ok(None)))) ||
        exists|reported:Reported| #[trigger] from_registration::<V,S>(args,reported,prior.push(ReportStep::Modules(Ok(Some(reported)))),end,out)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        selected_projection(data,req,old(io).steps(),final(io).steps(),out),
    ))]
    fn restore_projection<V: KeyData, S: ReportReader<V>>(
        data: V,
        req: Scope<V>,
        io: &mut S,
    ) -> KeyResult<V, Option<V>> {
        let projection = io.resolve(req, true)?;
        Ok(Some(installed_projection(data, &projection)?))
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        restore_from(data,reported,roots.deep_view(),old(io).steps(),final(io).steps(),out),
    ))]
    fn restore_reports<V: KeyData, S: ReportReader<V>>(
        data: V,
        reported: Reported,
        roots: Roots,
        io: &mut S,
    ) -> KeyResult<V, Option<V>> {
        let targets = data.field("targets");
        if !all_roots(targets, &roots) {
            return Ok(None);
        }
        let rows = targets.compiler_rows()?;
        let req = checkout_scope(
            Checkout {
                targets: rows,
                requested: Some(V::copy_roots(&roots)),
                scope_roots: Some(roots),
                restore_only: true,
            },
            Some(reported),
        );
        #[cfg(verus_keep_ghost)]
        proof! {assert(restore_request(rows,reported,roots.deep_view(),req));}
        restore_projection(data, req, io)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        from_registration::<V,S>(args@,reported,old(io).steps(),final(io).steps(),out),
    ))]
    fn registered_reports<V: KeyData, S: InstallReader<V>>(
        args: &[S::Arg],
        reported: Reported,
        io: &mut S,
    ) -> KeyResult<V, Option<V>> {
        if V::report_count(&reported) == 0 {
            return Ok(None);
        }
        let roots = restore_roots::<V, S>(args)?;
        // Utility claims can point outside the compiler imports of the requested roots.
        let data = io.compiler(&[])?;
        let result = restore_reports(data, reported, roots, io);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(restore_from(data,reported,roots.deep_view(),old(io).steps().push(ReportStep::Compiler(0,Ok(data))),io.steps(),result));
            assert(decoded_roots::<V,S>(args@,Set::empty())==Ok(roots.deep_view()));
            used_targets::<V,S>(args@,reported,roots.deep_view(),data,old(io).steps(),io.steps(),result);
        }
        result
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        installed_reports::<V,S>(args@,old(io).steps(),final(io).steps(),out),
    ))]
    fn with_reports<V: KeyData, S: InstallReader<V>>(
        args: &[S::Arg],
        io: &mut S,
    ) -> KeyResult<V, Option<V>> {
        let Some(reported) = io.modules()? else {
            return Ok(None);
        };
        registered_reports(args, reported, io)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        match reported {
            Ok(Some(value))=>out==Ok(value) && final(io).events()==old(io).events(),
            Ok(None)=>final(io).events()==old(io).events().push(KeyEvent::Lookup(args@,out)),
            Err(e)=>final(io).events()==old(io).events()
                .push(KeyEvent::Diagnostic("Report scope unavailable; restoring compiler imports: "@,e))
                .push(KeyEvent::Lookup(args@,out)),
        },
    ))]
    fn restore_selection<A, V, E, C: KeyConsole<A, V, E>>(
        args: &[A],
        reported: std::result::Result<Option<V>, E>,
        io: &mut C,
    ) -> std::result::Result<V, E> {
        match reported {
            Ok(Some(data)) => Ok(data),
            Ok(None) => io.lookup(args),
            Err(error) => {
                io.stderr(
                    "Report scope unavailable; restoring compiler imports: ",
                    error,
                );
                io.lookup(args)
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 9eb95908ec894e02bbc8540a5a3e4d90d00f1151f97b6152f26927616c5d6600 Bind the original native roots and streams to verified with_reports and restore_selection.
    pub(crate) fn restore_targets(args: &[OsString]) -> Result<Value> {
        restore_selection(args, with_reports(args, &mut Native), &mut Native)
    }

    type Targets<'a, V> = BTreeMap<&'a str, V>;
    type Packages<'a, V> = BTreeMap<&'a str, Package<V>>;
    type Env = (String, Vec<String>, String);
    type KeyResult<V, T> = Derived<<V as KeyData>::Graph, T>;

    #[cfg(verus_keep_ghost)]
    verus! {
    type TargetMap<V>=Map<Name,V>;
    spec fn pairs<V>(keys:Seq<(&String,&V)>)->Seq<(Name,V)>{
        keys.map_values(|pair:(&String,&V)|(pair.0@,*pair.1))
    }
    trait KeyData:Family{
        type Graph:ReadyGraph;
        fn report_row(&mut self,name:&str,row:&Self)->(r:()) ensures *final(self)==old(self).with_report(name@,*row);
        fn utility_row(&mut self,name:&str,row:&Self)->(r:()) ensures *final(self)==old(self).with_utility(name@,*row);
        fn filter_targets(&mut self,wanted:&Roots,support:&Roots)->(r:Option<()>) ensures match r{None=>!old(self).target_object(),Some(())=>old(self).target_object() && *final(self)==old(self).filtered(wanted.deep_view().union(support.deep_view()))};
        fn copy_roots(xs:&Roots)->(r:Roots) ensures r==*xs;
        fn store_root(xs:&mut Roots,name:&str)->(r:()) ensures final(xs).deep_view()==old(xs).deep_view().insert(name@);
        fn compiler_rows(&self)->(r:KeyResult<Self,BTreeMap<String,Self>>) ensures r==self.as_compiler_rows();
        fn name_set(&self)->(r:KeyResult<Self,Roots>) ensures r==self.as_name_set();
        fn report_count(reported:&Reported)->(r:usize) ensures r==reported@.len();
        fn empty_object()->(r:Self) ensures r==Self::empty_lock();
        fn unknown_package(name:&str)->(r:<Self::Graph as OrderGraph>::Fault) ensures r==Self::unknown(name@);
        fn lake_rows<'a>(&'a self,field:&str)->(r:KeyResult<Self,&'a [Self]>) ensures match r{Err(e)=>self.lake_entries(field@)==Err(e),Ok(xs)=>self.lake_entries(field@)==Ok(xs@)};
        fn copy_rows(xs:&[Self])->(r:Vec<Self>) ensures r@==xs@;
        fn clear_packages(self)->(r:Option<Self>) ensures r==self.without_packages();
        fn subset_wire(&self,ps:&Vec<&Self>,rs:&Vec<&Self>)->(r:Self) ensures r==self.lock_input(values(ps@),values(rs@));
        fn full_wire(&self,ps:&[Self],rs:&[Self])->(r:Self) ensures r==self.lock_input(ps@,rs@);
        fn null(&self)->(r:bool) ensures r==self.json_null();
        fn entry<'a>(&'a self,key:&str)->(r:Option<&'a Self>) ensures r==self.member(key@);
        spec fn remaining(iter:&Fields<'_>)->Seq<Name>;
        fn fields(&self)->(r:Option<Fields<'_>>) ensures match r{None=>self.object_keys().is_none(),Some(xs)=>self.object_keys()==Some(Self::remaining(&xs))};
        fn next_field<'a>(it:&mut Fields<'a>)->(r:Option<&'a str>)
            ensures match r{
                None=>Self::remaining(old(it)).len()==0,
                Some(k)=>Self::remaining(old(it)).len()>0 && k@==Self::remaining(old(it))[0]
                    && Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
            };
        fn packages<'a>()->(r:Packages<'a,Self>) ensures Self::package_map(&r)==Map::empty();
        fn targets<'a>()->(r:Targets<'a,Self>) ensures Self::target_map(&r)==Map::empty();
        fn has_package(cache:&Packages<'_,Self>,owner:&str)->(r:bool) ensures r==Self::package_map(cache).contains_key(owner@);
        fn cache_package<'a>(cache:&mut Packages<'a,Self>,owner:&'a str,pkg:Package<Self>)->(r:()) ensures Self::package_map(final(cache))==Self::package_map(old(cache)).insert(owner@,pkg);
        fn package<'a>(cache:&'a Packages<'_,Self>,owner:&str)->(r:&'a Package<Self>) requires Self::package_map(cache).contains_key(owner@), ensures *r==Self::package_map(cache)[owner@];
        fn put_target<'a>(targets:&mut Targets<'a,Self>,name:&'a str,row:Self)->(r:()) ensures Self::target_map(final(targets))==Self::target_map(old(targets)).insert(name@,row);
        fn decode(&self)->(r:KeyResult<Self,Self::Graph>) ensures r==self.decoded();
        fn finish(self,env:&Env,targets:&Targets<'_,Self>)->(r:Self) ensures r==self.with_keys(*env,Self::target_map(targets));
        fn field<'a>(&'a self,key:&str)->(r:&'a Self) ensures r==self.at(key@);
        fn label(&self)->(r:Option<&str>) ensures r==self.as_name();
        fn is_false(&self)->(r:bool) ensures r==self.json_false();
        fn projected(&self,name:&str)->(r:KeyResult<Self,(Self,bool)>) ensures r==self.settings(name@);
        fn hash(&self)->(r:KeyResult<Self,String>) ensures r==self.digest();
        fn imports_for<'a>(graph:&'a Self::Graph,key:&str)->(r:Option<&'a Vec<String>>) ensures match r{None=>!graph.imports().contains_key(key@),Some(xs)=>graph.imports().contains_key(key@) && xs.deep_view()==graph.imports()[key@],};
        fn dependencies<'a>(graph:&'a Self::Graph,key:&str)->(r:&'a Vec<String>) requires graph.imports().contains_key(key@), ensures r.deep_view()==graph.imports()[key@];
        fn target<'a>(table:&'a Targets<'_,Self>,key:&String)->(r:&'a Self) requires Self::target_map(table).contains_key(key@), ensures *r==Self::target_map(table)[key@];
        fn key_input(env:&Env,owner:&str,pin:&str,path:&str,build:&Self,settings:&String,file:&String,keys:&Vec<(&String,&Self)>)->(r:Self) ensures r==Self::wire(*env,owner@,pin@,path@,*build,settings@,file@,pairs(keys@));
        fn target_row(key:&String,deps:&Vec<String>)->(r:Self) ensures r==Self::row(key@,deps.deep_view());
        spec fn package_map(cache:&Packages<'_,Self>)->Cache<Self>;
        spec fn decoded(&self)->KeyResult<Self,Self::Graph>;
        spec fn with_keys(&self,env:Env,targets:TargetMap<Self>)->Self;
        spec fn at(&self,key:Name)->&Self;
        spec fn as_name(&self)->Option<&str>;
        spec fn with_report(&self,name:Name,row:Self)->Self;
        spec fn with_utility(&self,name:Name,row:Self)->Self;
        spec fn target_object(&self)->bool;
        spec fn filtered(&self,names:Set<Name>)->Self;
        spec fn as_compiler_rows(&self)->KeyResult<Self,BTreeMap<String,Self>>;
        spec fn as_name_set(&self)->KeyResult<Self,Roots>;
        spec fn empty_lock()->Self;
        spec fn unknown(name:Name)-><Self::Graph as OrderGraph>::Fault;
        spec fn lake_entries(&self,field:Name)->KeyResult<Self,Seq<Self>>;
        spec fn without_packages(&self)->Option<Self>;
        spec fn ordered(ps:Seq<Self>)->Seq<Self>;
        spec fn lock_input(&self,ps:Seq<Self>,rs:Seq<Self>)->Self;
        spec fn json_null(&self)->bool;
        spec fn member(&self,key:Name)->Option<&Self>;
        spec fn object_keys(&self)->Option<Seq<Name>>;
        spec fn json_false(&self)->bool;
        spec fn settings(&self,name:Name)->KeyResult<Self,(Self,bool)>;
        spec fn target_map(table:&Targets<'_,Self>)->TargetMap<Self>;
        spec fn digest(&self)->KeyResult<Self,String>;
        spec fn wire(env:Env,owner:Name,pin:Name,path:Name,build:Self,settings:Name,file:Name,keys:Seq<(Name,Self)>)->Self;
        spec fn row(key:Name,deps:Seq<Name>)->Self;
    }

    enum SourceStep<V:KeyData,A,P>{
        Environment(KeyResult<V,Env>),
        Graph(Seq<A>,bool,KeyResult<V,(V,P)>),
        Load(Name,P,KeyResult<V,Package<V>>),
        File(Name,KeyResult<V,String>),
    }

    trait KeySource<V:KeyData>{
        type Arg;
        type Path;
        spec fn log(&self)->Seq<SourceStep<V,Self::Arg,Self::Path>>;
        fn environment(&mut self)->(r:KeyResult<V,Env>) ensures final(self).log()==old(self).log().push(SourceStep::Environment(r));
        fn graph_for(&mut self,args:&[Self::Arg],planning:bool)->(r:KeyResult<V,(V,Self::Path)>) ensures final(self).log()==old(self).log().push(SourceStep::Graph(args@,planning,r));
        fn load(&mut self,owner:&str,interface:&Self::Path)->(r:KeyResult<V,Package<V>>) ensures final(self).log()==old(self).log().push(SourceStep::Load(owner@,*interface,r));
        fn file(&mut self,path:&str)->(r:KeyResult<V,String>)
            ensures final(self).log()==old(self).log().push(SourceStep::File(path@,r));
    }
    type Reads<V,S>=Seq<SourceStep<V,<S as KeySource<V>>::Arg,<S as KeySource<V>>::Path>>;

    spec fn pair_list<V:KeyData>(deps:Seq<Name>,targets:TargetMap<V>)->Seq<(Name,V)>{
        deps.map_values(|d:Name|(d,*targets[d].at("key"@)))
    }

    spec fn row_input<V:KeyData>(module:&V,owner:Name,pkg:&Package<V>,name:Name,headers:Imports)
        ->KeyResult<V,(Name,Name,String)> {
        match pkg.config.settings(name){
            Err(e)=>Err(e),
            Ok((settings,custom))=>if !headers.contains_key(name){Err(V::Graph::message("incomplete header graph"@))}
                else{match module.at("source"@).as_name(){
                    None=>Err(V::Graph::message("missing source"@)),
                    Some(path)=>match settings.digest(){
                        Err(e)=>Err(e),
                        Ok(h)=>Ok((pin_from_names(pkg,custom,headers[name]),path@,h)),
                    }
                }}
        }
    }

    spec fn row_generated<V:KeyData,S:KeySource<V>>(env:&Env,module:&V,owner:Name,pkg:&Package<V>,name:Name,
        graph:Imports,headers:Imports,targets:TargetMap<V>,prefix:Reads<V,S>,log:Reads<V,S>,out:KeyResult<V,V>)->bool{
        match row_input(module,owner,pkg,name,headers){
            Err(e)=>log==prefix && out==Err(e),
            Ok((pin,path,h))=>log.len()==prefix.len()+1 && log==prefix.push(log.last()) && match log.last(){
                SourceStep::File(file,r)=>file==path && out==match r{
                    Err(e)=>Err(e),
                    Ok(d)=>match V::wire(*env,owner,pin,path,*module.at("build"@),h@,d@,pair_list(graph[name],targets)).digest(){
                        Err(e)=>Err(e),
                        Ok(hash)=>Ok(V::row(hash@,graph[name])),
                    },
                },
                _=>false,
            },
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait KeyData: Family {
        type Graph: ReadyGraph;
        fn report_row(&mut self, name: &str, row: &Self) -> ();
        fn utility_row(&mut self, name: &str, row: &Self) -> ();
        fn filter_targets(&mut self, wanted: &Roots, support: &Roots) -> Option<()>;
        fn copy_roots(xs: &Roots) -> Roots;
        fn store_root(xs: &mut Roots, name: &str) -> ();
        fn compiler_rows(&self) -> KeyResult<Self, BTreeMap<String, Self>>;
        fn name_set(&self) -> KeyResult<Self, Roots>;
        fn report_count(reported: &Reported) -> usize;
        fn empty_object() -> Self;
        fn unknown_package(name: &str) -> <Self::Graph as OrderGraph>::Fault;
        fn lake_rows<'a>(&'a self, field: &str) -> KeyResult<Self, &'a [Self]>;
        fn copy_rows(xs: &[Self]) -> Vec<Self>;
        fn clear_packages(self) -> Option<Self>;
        fn subset_wire(&self, ps: &Vec<&Self>, rs: &Vec<&Self>) -> Self;
        fn full_wire(&self, ps: &[Self], rs: &[Self]) -> Self;
        fn null(&self) -> bool;
        fn entry<'a>(&'a self, key: &str) -> Option<&'a Self>;
        fn fields(&self) -> Option<Fields<'_>>;
        fn next_field<'a>(it: &mut Fields<'a>) -> Option<&'a str>;
        fn packages<'a>() -> Packages<'a, Self>;
        fn targets<'a>() -> Targets<'a, Self>;
        fn has_package(cache: &Packages<'_, Self>, owner: &str) -> bool;
        fn cache_package<'a>(
            cache: &mut Packages<'a, Self>,
            owner: &'a str,
            pkg: Package<Self>,
        ) -> ();
        fn package<'a>(cache: &'a Packages<'_, Self>, owner: &str) -> &'a Package<Self>;
        fn put_target<'a>(targets: &mut Targets<'a, Self>, name: &'a str, row: Self) -> ();
        fn decode(&self) -> KeyResult<Self, Self::Graph>;
        fn finish(self, env: &Env, targets: &Targets<'_, Self>) -> Self;
        fn field<'a>(&'a self, key: &str) -> &'a Self;
        fn label(&self) -> Option<&str>;
        fn is_false(&self) -> bool;
        fn projected(&self, name: &str) -> KeyResult<Self, (Self, bool)>;
        fn hash(&self) -> KeyResult<Self, String>;
        fn imports_for<'a>(graph: &'a Self::Graph, key: &str) -> Option<&'a Vec<String>>;
        fn dependencies<'a>(graph: &'a Self::Graph, key: &str) -> &'a Vec<String>;
        fn target<'a>(table: &'a Targets<'_, Self>, key: &String) -> &'a Self;
        fn key_input(
            env: &Env,
            owner: &str,
            pin: &str,
            path: &str,
            build: &Self,
            settings: &String,
            file: &String,
            keys: &Vec<(&String, &Self)>,
        ) -> Self;
        fn target_row(key: &String, deps: &Vec<String>) -> Self;
    }
    #[cfg(not(verus_keep_ghost))]
    impl KeyData for Value {
        type Graph = BTreeMap<String, Vec<String>>;
        // verus-boundary 3cf3c2dba4a490f1f13e4d66eb3a038cee79ceee234641e090d7fe6d0cbc8208 Copy the supplied report row into the native JSON reports object.
        fn report_row(&mut self, name: &str, row: &Self) -> () {
            self["reports"][name] = row.clone();
        }
        // verus-boundary e3a693455aacf47282acaf30d057db3964d81e93b01d1dea8e99b2f380d08614 Copy the original utility value into the named module in native JSON.
        fn utility_row(&mut self, name: &str, row: &Self) -> () {
            self["modules"][name]["report_utility"] = row.clone();
        }
        // verus-boundary 7360a4a6eed8cfd51d68aec2ea9fe676da5fe647349bd1b3e7c39c18165b4770 Use serde_json Map::retain with the verified restore_target callback. Assume a single visit per key and byte-preserving retention of the existing values.
        fn filter_targets(&mut self, wanted: &Roots, support: &Roots) -> Option<()> {
            self["targets"]
                .as_object_mut()?
                .retain(|name, _| restore_target(wanted.contains(name), support.contains(name)));
            Some(())
        }
        // verus-boundary bee93c769a2c5ae48e3774ba6f1c7b2ee0dacb391a10662f9f54b3acb491a0ce Clone the original BTreeSet of requested names for the two checkout fields.
        fn copy_roots(xs: &Roots) -> Roots {
            xs.clone()
        }
        // verus-boundary 3ccdd9fa4312b7744bfe7045b4253600216e02f07d5805191d669b72b5cd1121 Insert one decoded root into the original native ordered set.
        fn store_root(xs: &mut Roots, name: &str) -> () {
            xs.insert(name.to_owned());
        }
        // verus-boundary 0164ac1a259f1c28912f612ee29e6f7f1e2dd723c4e22f4df3adc3712a51ec94 Decode the supplied target object into the original native owned row map.
        fn compiler_rows(&self) -> KeyResult<Self, BTreeMap<String, Self>> {
            Ok(serde_json::from_value(self.clone())?)
        }
        // verus-boundary fb006a27fb951759def41dfbfc4d566cc02eee8ce6d659f726932d1d4b66e1a3 Deserialize the supplied JSON name array as the original sorted set.
        fn name_set(&self) -> KeyResult<Self, Roots> {
            Ok(serde_json::from_value(self.clone())?)
        }
        // verus-boundary ed0df83345964d37c8c05a7cd52faefe6b09d4814b6be6bfa7e351c224ec5f87 Read the size of the registered report map.
        fn report_count(reported: &Reported) -> usize {
            reported.len()
        }
        // verus-boundary f10b6fae2e443f7118ab6492640b01a1e1f6dd5ca6ef00c3a6df885133252e03 Construct the original empty JSON object for absent manifests.
        fn empty_object() -> Self {
            json!({})
        }
        // verus-boundary 70f39ecc7b508991e06b72d849f3c2f246435f474397e7ef1e23f2f06edab252 Format and box the original unknown compiler package diagnostic.
        fn unknown_package(name: &str) -> <Self::Graph as OrderGraph>::Fault {
            format!("unknown compiler package: {name}").into()
        }
        // verus-boundary 22901ad833b9ebfc8f03a092496fecf2655b8eecef2863328653629dfe4b14eb Forward the existing module_settings::rows decoder, retaining missing and malformed array semantics.
        fn lake_rows<'a>(&'a self, field: &str) -> KeyResult<Self, &'a [Self]> {
            rows(self, field)
        }
        // verus-boundary f3dd5e61ba27714836344110a074d0c3ef68059879df9708b5f56b21be23a4ae Clone the native manifest array in stored order.
        fn copy_rows(xs: &[Self]) -> Vec<Self> {
            xs.to_vec()
        }
        // verus-boundary 8c780f65f0becd57674c567fb2df8380b921a0fa10c3fe671658c69257059c44 Remove the packages member using serde_json object mutation, retaining non-object absence.
        fn clear_packages(self) -> Option<Self> {
            let mut lock = self;
            lock.as_object_mut()?.remove("packages");
            Some(lock)
        }
        // verus-boundary e475e95d699bd17b1ce144e2450f7843fb4e88c67328c3270972272d44f5ae82 Serialize the manifest and both supplied borrowed row lists as one JSON triple.
        fn subset_wire(&self, ps: &Vec<&Self>, rs: &Vec<&Self>) -> Self {
            json!([self, ps, rs])
        }
        // verus-boundary 2dad8d2b5bf42bb02a1d085199a335002edd4f47453d59fc83ea2ab22f8a0583 Serialize the manifest and unchanged input slices as the original JSON triple.
        fn full_wire(&self, ps: &[Self], rs: &[Self]) -> Self {
            json!([self, ps, rs])
        }
        // verus-boundary c86a7a9c5fd1b928e13da44363e94a00394143ec0ca16920bd11971c96c47949 Observe the native JSON null variant without string coercion.
        fn null(&self) -> bool {
            self.is_null()
        }
        // verus-boundary 89fd00b0a5ddc07180098529af34733fa0352fc42588d80fed6dde645d7dbb1e Borrow an optional JSON member, preserving missing versus explicit null.
        fn entry<'a>(&'a self, key: &str) -> Option<&'a Self> {
            self.get(key)
        }
        // verus-boundary 5f965a273949af85181387caf101360967657498b66d6a417c8127951acf6b86 Borrow the native serde_json object key iterator without materializing or filtering the keys.
        fn fields(&self) -> Option<Fields<'_>> {
            self.as_object().map(|o| o.keys())
        }
        // verus-boundary 750dc21ce1618941a1b7523ca476ab735406147296c385c9f6eab990c3ad4313 Forward one native map key iterator step and borrow its string slice.
        fn next_field<'a>(it: &mut Fields<'a>) -> Option<&'a str> {
            it.next().map(String::as_str)
        }
        // verus-boundary 3297c575c206800e4e7e87714f6bd012a7bc9ebf18d1c73f68e9a450447c8e77 Construct the empty borrowed-key package map.
        fn packages<'a>() -> Packages<'a, Self> {
            BTreeMap::new()
        }
        // verus-boundary 515543ce7ba58e38c9cd9880057b000fcf3a9e3f3b514b30759adf09d5c08354 Construct the empty borrowed-key target map.
        fn targets<'a>() -> Targets<'a, Self> {
            BTreeMap::new()
        }
        // verus-boundary 26b859bea20a4901ce2e60e457ab9b43daae6035d1a5acccd960e4ba35db5221 Observe native package cache membership by borrowed string.
        fn has_package(cache: &Packages<'_, Self>, owner: &str) -> bool {
            cache.contains_key(owner)
        }
        // verus-boundary fa3af58510d4757c091cdf83c539be276544a39ad306c4334e32b41e7e9ce86e Insert a loaded package keyed by its original owner.
        fn cache_package<'a>(
            cache: &mut Packages<'a, Self>,
            owner: &'a str,
            pkg: Package<Self>,
        ) -> () {
            cache.insert(owner, pkg);
        }
        // verus-boundary 9663628893e5114da7fa0c65e998852269f46ac7caf7fa35f9fe3088cd25b990 Borrow the package already loaded for this owner.
        fn package<'a>(cache: &'a Packages<'_, Self>, owner: &str) -> &'a Package<Self> {
            &cache[owner]
        }
        // verus-boundary fc3167ddc65074b71c5f35b5fe077588805ea829dbcb3378bf024bfe0f936392 Insert the original target row under its borrowed module name.
        fn put_target<'a>(targets: &mut Targets<'a, Self>, name: &'a str, row: Self) -> () {
            targets.insert(name, row);
        }
        // verus-boundary f2e3a03b5b5fb5e6fd1310ad5bb30a720bf863ab51dc0771987b62a27ff73c06 Deserialize the supplied JSON as the original BTreeMap of dependency vectors.
        fn decode(&self) -> KeyResult<Self, Self::Graph> {
            Ok(serde_json::from_value(self.clone())?)
        }
        // verus-boundary 8bc135cc093119c97f1d5ad0306fbc031381aefa54170a6291de47d296c0810f Serialize the supplied environment and ordered target map into the two original fields.
        fn finish(self, env: &Env, targets: &Targets<'_, Self>) -> Self {
            let mut data = self;
            data["environment"] = json!(env);
            data["targets"] = json!(targets);
            data
        }
        // verus-boundary 3fda317d82ca64cc3f51543a1659a0a958101109a76228b56d96f22318253150 Index the native serde_json value by name with JSON null for absent fields.
        fn field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary 992e5363afb70779e7ae78c487cbc49c329ce23f177366384740ef8ffdbcfbc2 Borrow a native JSON string without coercion.
        fn label(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 54e32e1bd2469329eb3f9977000f3e9041882fc24382c30b4fff0cc1b9da4ac5 Observe whether the supplied serde_json value equals the boolean false.
        fn is_false(&self) -> bool {
            self == false
        }
        // verus-boundary f4c5ef3b075debc380d8131768a0dd419da5c6170c1e53d1ffc04edc69296cb4 Forward the graph's Lake configuration to the shared build-bound compiler projection.
        fn projected(&self, name: &str) -> KeyResult<Self, (Self, bool)> {
            project_compiler(self, name)
        }
        // verus-boundary 116c424c57e5d2ee1d905a26b849ffbbc1cdef42258a8dba3b3667ed9f736a19 Apply the original staged_compiler::fingerprint codec and digest to the supplied JSON.
        fn hash(&self) -> KeyResult<Self, String> {
            fingerprint(self)
        }
        // verus-boundary 36433a57f78f2c4ebb92b29b2ddda5460179a6f62412faaf2309e2019fbb827d Borrow the external header list by name from its native string map.
        fn imports_for<'a>(graph: &'a Self::Graph, key: &str) -> Option<&'a Vec<String>> {
            graph.get(key)
        }
        // verus-boundary c68ad046b8c5e7718fd7182d5feba728519fc0db2faad8bcfef0769587e1f104 Borrow the known dependency vector by string key in its stored order.
        fn dependencies<'a>(graph: &'a Self::Graph, key: &str) -> &'a Vec<String> {
            &graph[key]
        }
        // verus-boundary 2ce1670565ba754fb4905bfcbc2cb44c8d41028125d40d2e7ed49f645b64e9d1 Index the native map for a dependency already proved to precede the current target.
        fn target<'a>(table: &'a Targets<'_, Self>, key: &String) -> &'a Self {
            &table[key.as_str()]
        }
        // verus-boundary 775adcba345fe764364b67e2308de7bd36321670a104065b4b9cab0436383881 Serialize the eight supplied fields and borrowed key pairs in the original JSON array order.
        fn key_input(
            env: &Env,
            owner: &str,
            pin: &str,
            path: &str,
            build: &Self,
            settings: &String,
            file: &String,
            keys: &Vec<(&String, &Self)>,
        ) -> Self {
            json!([env, owner, pin, path, build, settings, file, keys])
        }
        // verus-boundary 79c2d60f4066a6b25099f4a1989ff0f2877e23397541ca639bf44fc2bc1d0b75 Serialize a fingerprint and its stored dependency vector as the original target row.
        fn target_row(key: &String, deps: &Vec<String>) -> Self {
            json!({"key":key,"deps":deps})
        }
    }
    #[cfg(not(verus_keep_ghost))]
    trait KeySource<V: KeyData> {
        type Arg;
        type Path;
        fn environment(&mut self) -> KeyResult<V, Env>;
        fn graph_for(
            &mut self,
            args: &[Self::Arg],
            planning: bool,
        ) -> KeyResult<V, (V, Self::Path)>;
        fn load(&mut self, owner: &str, interface: &Self::Path) -> KeyResult<V, Package<V>>;
        fn file(&mut self, path: &str) -> KeyResult<V, String>;
    }
    #[cfg(not(verus_keep_ghost))]
    struct Native;
    #[cfg(not(verus_keep_ghost))]
    struct KeyReader(Option<(Value, Value)>);

    #[cfg(not(verus_keep_ghost))]
    impl KeySource<Value> for KeyReader {
        type Arg = OsString;
        type Path = crate::source_graph::runtime::PackageLayout;
        // verus-boundary 3c092c1e122e55b2c7d0197589556e2758480095906eb32dc5d4c3ace3dcd914 Read the actual local toolchain, OS and processor. For a complete-lock partition, reuse git_partition and environment_partitions on the checked equivalent inputs.
        fn environment(&mut self) -> KeyResult<Value, Env> {
            let mut env = current_environment()?;
            if let Some((config, manifest)) = &self.0 {
                let rows = manifest.lake_rows("packages")?;
                if let Some(pin) = git_partition(true, manifest, rows, || Ok((false, config.clone())))? {
                    let os = std::env::consts::OS;
                    let system = if os == "macos" { "darwin" } else { os };
                    env.1 = crate::environment_partitions(&pin, system, std::env::consts::ARCH);
                }
            }
            Ok(env)
        }
        // verus-boundary ac69b52020604c49bf8c69ea0188fb912b06eeec7dcfac3f554b1b516ac09395 Pass the original arguments and planning flag through to source_graph::graph_for.
        fn graph_for(
            &mut self,
            args: &[Self::Arg],
            planning: bool,
        ) -> KeyResult<Value, (Value, Self::Path)> {
            crate::source_graph::runtime::graph_for(args, planning)
        }
        // verus-boundary 6dc5072ba425f36b25d594aabd1ab0c185891461522c4f536d4a4a8f7fc310af Pass the captured inventory layout, optional replay inputs and native file adapter to load_package.
        fn load(
            &mut self,
            owner: &str,
            layout: &Self::Path,
        ) -> KeyResult<Value, Package<Value>> {
            load_package(
                layout.single,
                owner,
                layout.config_dir.to_str(),
                self.0.clone(),
                &mut Native,
            )
        }
        // verus-boundary 01e862429b717e026c267cdbe57edacb8a13fbe9526f5774594b02d47e07548a Forward the supplied source path to the registered file_sha observer.
        fn file(&mut self, path: &str) -> Result<String> {
            file_sha(Path::new(path))
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires deps.deep_view().to_set().subset_of(V::target_map(targets).dom()),
        ensures pairs(out@)==pair_list(deps.deep_view(),V::target_map(targets)),
    ))]
    fn dependency_keys<'a, 'b, V: KeyData>(
        deps: &'a Vec<String>,
        targets: &'b Targets<'_, V>,
    ) -> Vec<(&'a String, &'b V)> {
        let mut keys = Vec::with_capacity(deps.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant keys.len()==i,i<=deps.len(),deps.deep_view().to_set().subset_of(V::target_map(targets).dom()),
                pairs(keys@)==pair_list(deps.deep_view(),V::target_map(targets)).take(i as int),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            let d = &deps[i];
            #[cfg(verus_keep_ghost)]
            proof! {assert(deps.deep_view()[i as int]==d@);assert(deps.deep_view().to_set().contains(d@));}
            #[cfg(verus_keep_ghost)]
            let previous: Ghost<Seq<(&String, &V)>> = verus_exec_expr!(Ghost(keys@));
            let value = V::target(targets, d).field("key");
            keys.push((d, value));
            #[cfg(verus_keep_ghost)]
            proof! {
                let all=pair_list(deps.deep_view(),V::target_map(targets));
                assert(all[i as int]==(d@,*value));
                assert(keys@.len()==i+1);
                vstd::assert_seqs_equal!(pairs(keys@),all.take(i+1),j=>{
                    if j<i {
                        assert(keys@[j]==previous@[j]);
                        assert(pairs(previous@)[j]==all[j]);
                    } else {assert(j==i);assert(keys@[j]==(d,value));}
                });
            }
            i += 1;
        }
        keys
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires graph.imports().contains_key(name@),graph.imports()[name@].to_set().subset_of(V::target_map(targets).dom()),
        ensures row_generated::<V,S>(env,module,owner@,pkg,name@,graph.imports(),headers.imports(),V::target_map(targets),old(io).log(),final(io).log(),out),
    ))]
    fn module_key<V: KeyData, S: KeySource<V>>(
        env: &Env,
        module: &V,
        owner: &str,
        pkg: &Package<V>,
        name: &str,
        graph: &V::Graph,
        headers: &V::Graph,
        targets: &Targets<'_, V>,
        io: &mut S,
    ) -> KeyResult<V, V> {
        let (settings, custom) = pkg.config.projected(name)?;
        let Some(imports) = V::imports_for(headers, name) else {
            return Err(V::Graph::error("incomplete header graph"));
        };
        let pin = pkg.pin(custom, imports);
        let Some(path) = module.field("source").label() else {
            return Err(V::Graph::error("missing source"));
        };
        let deps = V::dependencies(graph, name);
        let keys = dependency_keys(deps, targets);
        let build = module.field("build");
        let settings = settings.hash()?;
        let file = io.file(path)?;
        let key = V::key_input(env, owner, pin, path, build, &settings, &file, &keys).hash()?;
        Ok(V::target_row(&key, deps))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Cache<V>=Map<Name,Package<V>>;
    spec fn owner_of<V:KeyData>(module:&V)->KeyResult<V,Name>{
        if !module.at("plugin_input"@).json_false() || !module.at("conditional_backends"@).json_false(){
            Err(V::Graph::message("module needs native compiler inputs"@))
        }else{match module.at("package"@).as_name(){
            None=>Err(V::Graph::message("missing package"@)),
            Some(owner)=>Ok(owner@),
        }}
    }
    spec fn package_for<V:KeyData,S:KeySource<V>>(module:&V,dir:&S::Path,prior:Cache<V>,end:Cache<V>,
        prefix:Reads<V,S>,log:Reads<V,S>,out:KeyResult<V,Name>)->bool{
        match owner_of(module){
            Err(e)=>out==Err(e) && prior==end && log==prefix,
            Ok(owner)=>if prior.contains_key(owner){
                end==prior && log==prefix && out==Ok(owner)
            }else{
                (out matches Err(e) && end==prior && log==prefix.push(SourceStep::Load(owner,*dir,Err(e))))
                || (end.contains_key(owner) && end==prior.insert(owner,end[owner]) &&
                    log==prefix.push(SourceStep::Load(owner,*dir,Ok(end[owner]))) && out==Ok(owner))
            }
        }
    }
    spec fn one_key<V:KeyData,S:KeySource<V>>(env:&Env,module:&V,dir:&S::Path,name:Name,graph:Imports,headers:Imports,
        prior:Cache<V>,end:Cache<V>,targets:TargetMap<V>,prefix:Reads<V,S>,log:Reads<V,S>,out:KeyResult<V,V>)->bool{
        (out matches Err(e) && package_for::<V,S>(module,dir,prior,end,prefix,log,Err(e))) ||
        exists|owner:Name,seen:Reads<V,S>| #[trigger] package_for::<V,S>(module,dir,prior,end,prefix,seen,Ok(owner))
            && end.contains_key(owner) && row_generated::<V,S>(env,module,owner,&end[owner],name,graph,headers,targets,seen,log,out)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        package_for::<V,S>(module,dir,V::package_map(old(cache)),V::package_map(final(cache)),old(io).log(),final(io).log(),
            match out{Err(e)=>Err(e),Ok(owner)=>Ok(owner@)}),
        out matches Ok(owner) ==> V::package_map(final(cache)).contains_key(owner@),
    ))]
    fn package_owner<'a, V: KeyData, S: KeySource<V>>(
        module: &'a V,
        dir: &S::Path,
        cache: &mut Packages<'a, V>,
        io: &mut S,
    ) -> KeyResult<V, &'a str> {
        if !module.field("plugin_input").is_false()
            || !module.field("conditional_backends").is_false()
        {
            return Err(V::Graph::error("module needs native compiler inputs"));
        }
        let Some(owner) = module.field("package").label() else {
            return Err(V::Graph::error("missing package"));
        };
        if !V::has_package(cache, owner) {
            V::cache_package(cache, owner, io.load(owner, dir)?);
        }
        Ok(owner)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires graph.imports().contains_key(name@),graph.imports()[name@].to_set().subset_of(V::target_map(targets).dom()),
        ensures one_key::<V,S>(env,module,dir,name@,graph.imports(),headers.imports(),V::package_map(old(cache)),V::package_map(final(cache)),
                V::target_map(targets),old(io).log(),final(io).log(),out),
    ))]
    fn compute_key<'a, V: KeyData, S: KeySource<V>>(
        env: &Env,
        module: &'a V,
        dir: &S::Path,
        name: &str,
        graph: &V::Graph,
        headers: &V::Graph,
        cache: &mut Packages<'a, V>,
        targets: &Targets<'_, V>,
        io: &mut S,
    ) -> KeyResult<V, V> {
        let owner = package_owner(module, dir, cache, io)?;
        let pkg = V::package(cache, owner);
        module_key(env, module, owner, pkg, name, graph, headers, targets, io)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary bf130491085dd5c7e2d202203f99cf4ea23a08e3543da750bdbb1a8dcde7d744 Run keyed_targets in planning mode and return the original graph and interface path.
    pub(crate) fn checkout_targets() -> Result<(Value, std::path::PathBuf)> {
        keyed_targets(&[], true, &mut KeyReader(None))
            .map(|(data, layout)| (data, layout.config_dir))
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 38d261dbac0d41d3d1f0e376a03a7dcb2bb2593fd9d7eb9dd0a5c8d7d0d994c7 Pass the diagnostic slot to the verified key path and return the original graph and interface path.
    pub(crate) fn checkout_targets_with_diagnostic(
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> Result<(Value, std::path::PathBuf)> {
        keyed_targets_with_diagnostic(&[], true, &mut KeyReader(None), diagnostic)
            .map(|(data, layout)| (data, layout.config_dir))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn keyed_prefix<V:KeyData,S:KeySource<V>>(env:&Env,data:&V,dir:&S::Path,graph:Imports,headers:Imports,
        order:Seq<Name>,prefix:Reads<V,S>,log:Reads<V,S>,cache:Cache<V>,targets:TargetMap<V>)->bool
        decreases order.len()
    {
        if order.len()==0 {prefix==log && cache==Map::empty() && targets==Map::empty()}
        else{
            let name=order.last();
            exists|prior:Cache<V>,before:TargetMap<V>,seen:Reads<V,S>,row:V|
                keyed_prefix::<V,S>(env,data,dir,graph,headers,order.drop_last(),prefix,seen,prior,before)
                && #[trigger] one_key::<V,S>(env,data.at("modules"@).at(name),dir,name,graph,headers,prior,cache,before,seen,log,Ok(row))
                && targets==before.insert(name,row)
        }
    }

    spec fn stopped_at<V:KeyData,S:KeySource<V>>(env:&Env,data:&V,dir:&S::Path,graph:Imports,headers:Imports,order:Seq<Name>,
        prefix:Reads<V,S>,log:Reads<V,S>,e:<V::Graph as OrderGraph>::Fault,i:int,prior:Cache<V>,end:Cache<V>,targets:TargetMap<V>,seen:Reads<V,S>)->bool{
        0<=i<order.len() && keyed_prefix::<V,S>(env,data,dir,graph,headers,order.take(i),prefix,seen,prior,targets)
            && one_key::<V,S>(env,data.at("modules"@).at(order[i]),dir,order[i],graph,headers,prior,end,targets,seen,log,Err(e))
    }
    spec fn failed_row<V:KeyData,S:KeySource<V>>(env:&Env,data:&V,dir:&S::Path,graph:Imports,headers:Imports,order:Seq<Name>,
        prefix:Reads<V,S>,log:Reads<V,S>,e:<V::Graph as OrderGraph>::Fault)->bool{
        exists|j:int,p:Cache<V>,u:Cache<V>,t:TargetMap<V>,s:Reads<V,S>|
            #[trigger] stopped_at::<V,S>(env,data,dir,graph,headers,order,prefix,log,e,j,p,u,t,s)
    }
    spec fn key_rows<V:KeyData,S:KeySource<V>>(env:&Env,data:&V,dir:&S::Path,graph:Imports,headers:Imports,order:Seq<Name>,
        prefix:Reads<V,S>,log:Reads<V,S>,out:KeyResult<V,TargetMap<V>>)->bool{
        match out{
            Ok(table)=>table.dom()==graph.dom() && exists|cache:Cache<V>|
                #[trigger] keyed_prefix::<V,S>(env,data,dir,graph,headers,order,prefix,log,cache,table),
            Err(e)=>failed_row::<V,S>(env,data,dir,graph,headers,order,prefix,log,e),
        }
    }
    proof fn stopped_rows<V:KeyData,S:KeySource<V>>(env:&Env,data:&V,dir:&S::Path,graph:Imports,headers:Imports,order:Seq<Name>,
        prefix:Reads<V,S>,log:Reads<V,S>,e:<V::Graph as OrderGraph>::Fault,i:int,prior:Cache<V>,end:Cache<V>,targets:TargetMap<V>,seen:Reads<V,S>)
        requires stopped_at::<V,S>(env,data,dir,graph,headers,order,prefix,log,e,i,prior,end,targets,seen),
        ensures key_rows::<V,S>(env,data,dir,graph,headers,order,prefix,log,Err(e)),
    {
        assert(failed_row::<V,S>(env,data,dir,graph,headers,order,prefix,log,e));
    }
    spec fn completed_rows<V: KeyData, S: KeySource<V>>(
        env: &Env, data: &V, dir: &S::Path, graph: Imports, headers: Imports,
        order: Seq<Name>, prefix: Reads<V,S>, log: Reads<V,S>, end: V,
    ) -> bool {
        exists|table: TargetMap<V>|
            #[trigger] key_rows::<V,S>(env, data, dir, graph, headers, order, prefix, log, Ok(table))
            && end == data.with_keys(*env, table)
    }

    spec fn graph_keys<V:KeyData,S:KeySource<V>>(env:&Env,data:&V,dir:&S::Path,prefix:Reads<V,S>,log:Reads<V,S>,out:KeyResult<V,(V,S::Path)>)->bool{
        match data.at("graph"@).decoded(){
            Err(e)=>prefix==log && out==Err(e),
            Ok(graph)=>match data.at("external"@).decoded(){
                Err(e)=>prefix==log && out==Err(e),
                Ok(headers)=>match derived(&graph) {
                    Err(e)=>prefix==log && out==Err(e),
                    Ok(order)=>precedence(graph.imports(),order) && order.to_set()==graph.imports().dom() && match out{
                        Err(e)=>key_rows::<V,S>(env,data,dir,graph.imports(),headers.imports(),order,prefix,log,Err(e)),
                        Ok((end,p))=>p==*dir && completed_rows::<V,S>(env,data,dir,
                            graph.imports(),headers.imports(),order,prefix,log,end),
                    },
                }
            }
        }
    }
    proof fn completed_graph<V: KeyData, S: KeySource<V>>(
        env: &Env, data: &V, dir: &S::Path, graph: &V::Graph, headers: &V::Graph,
        order: Seq<Name>, prefix: Reads<V,S>, log: Reads<V,S>, table: TargetMap<V>,
    )
        requires
            data.at("graph"@).decoded() == Ok(*graph),
            data.at("external"@).decoded() == Ok(*headers),
            derived(graph) == Ok(order),
            precedence(graph.imports(), order),
            order.to_set() == graph.imports().dom(),
            key_rows::<V,S>(env, data, dir, graph.imports(), headers.imports(), order, prefix, log, Ok(table)),
        ensures graph_keys::<V,S>(env, data, dir, prefix, log, Ok((data.with_keys(*env, table), *dir))),
    {
        // The table returned by build_keys witnesses the successful graph result.
        assert(completed_rows::<V,S>(env, data, dir, graph.imports(), headers.imports(),
            order, prefix, log, data.with_keys(*env, table)));
    }

    spec fn graph_issue<V:KeyData>(data:&V,diagnostic:&Option<GraphDiagnostic>)->bool {
        match (data.at("graph"@).decoded(),data.at("external"@).decoded()) {
            (Ok(graph),Ok(_))=>order_issue(&graph,diagnostic),
            _=>diagnostic.is_none(),
        }
    }
    spec fn keyed<V:KeyData,S:KeySource<V>>(args:Seq<S::Arg>,planning:bool,prefix:Reads<V,S>,log:Reads<V,S>,
        out:KeyResult<V,(V,S::Path)>,diagnostic:Option<&Option<GraphDiagnostic>>)->bool
    {
        let no_issue=match diagnostic {Some(slot)=>slot.is_none(),None=>true};
        (out matches Err(e) && log==prefix.push(SourceStep::Environment(Err(e))) && no_issue)
        || exists|env:Env|{
            let seen=#[trigger] prefix.push(SourceStep::Environment(Ok(env)));
            (out matches Err(e) && log==seen.push(SourceStep::Graph(args,planning,Err(e))) && no_issue)
            || exists|data:V,dir:S::Path| graph_keys::<V,S>(&env,&data,&dir,
                #[trigger] seen.push(SourceStep::Graph(args,planning,Ok((data,dir)))),log,out)
                && match diagnostic {Some(slot)=>graph_issue(&data,slot),None=>true}
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires precedence(graph.imports(),names.deep_view()),names.deep_view().to_set()==graph.imports().dom(),
        ensures key_rows::<V,S>(env,data,dir,graph.imports(),headers.imports(),names.deep_view(),old(io).log(),final(io).log(),
            match out{Err(e)=>Err(e),Ok(t)=>Ok(V::target_map(&t))}),
    ))]
    fn build_keys<'a, V: KeyData, S: KeySource<V>>(
        env: &Env,
        data: &V,
        dir: &S::Path,
        graph: &V::Graph,
        headers: &V::Graph,
        names: &Vec<&'a str>,
        io: &mut S,
    ) -> KeyResult<V, Targets<'a, V>> {
        let mut cache = V::packages();
        let mut targets = V::targets();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(names.deep_view().take(0).to_set(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=names.len(),precedence(graph.imports(),names.deep_view()),names.deep_view().to_set()==graph.imports().dom(),
                V::target_map(&targets).dom()==names.deep_view().take(i as int).to_set(),
                keyed_prefix::<V,S>(env,data,dir,graph.imports(),headers.imports(),names.deep_view().take(i as int),
                    old(io).log(),io.log(),V::package_map(&cache),V::target_map(&targets)),
            decreases names.len()-i,
        ))]
        while i < names.len() {
            let name = names[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                let xs=names.deep_view();
                assert(xs[i as int]==name@);
                assert(xs.take(i+1).drop_last()==xs.take(i as int));
                assert(xs.take(i+1).last()==name@);
                assert(xs.take(i+1)==xs.take(i as int).push(name@));
                xs.take(i as int).lemma_push_to_set_commute(name@);
            }
            let module = data.field("modules").field(name);
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Cache<V>, Reads<V, S>)> =
                verus_exec_expr!(Ghost((V::package_map(&cache), io.log())));
            let computed = compute_key(
                env, module, dir, name, graph, headers, &mut cache, &targets, io,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Err(e)=&computed{
                    let order=names.deep_view();
                    stopped_rows::<V,S>(env,data,dir,graph.imports(),headers.imports(),order,old(io).log(),io.log(),*e,i as int,prev@.0,V::package_map(&cache),V::target_map(&targets),prev@.1);
                }
            }
            V::put_target(&mut targets, name, computed?);
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(names.deep_view().take(i as int)==names.deep_view());}
        Ok(targets)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(diagnostic).is_none(),
        ensures graph_keys::<V,S>(env,&data,&dir,old(io).log(),final(io).log(),out),
        graph_issue(&data,final(diagnostic)),out.is_ok() ==> final(diagnostic).is_none(),
    ))]
    fn graph_targets<V: KeyData, S: KeySource<V>>(
        env: &Env,
        data: V,
        dir: S::Path,
        io: &mut S,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> KeyResult<V, (V, S::Path)> {
        let graph = data.field("graph").decode()?;
        let headers = data.field("external").decode()?;
        let names = dependency_order_with_diagnostic(&graph, diagnostic)?;
        let targets = build_keys(env, &data, &dir, &graph, &headers, &names, io)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            completed_graph::<V, S>(env, &data, &dir, &graph, &headers, names.deep_view(),
                old(io).log(), io.log(), V::target_map(&targets));
        }
        Ok((data.finish(env, &targets), dir))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        keyed::<V,S>(args@,planning,old(io).log(),final(io).log(),out,None),
    ))]
    fn keyed_targets<V: KeyData, S: KeySource<V>>(
        args: &[S::Arg],
        planning: bool,
        io: &mut S,
    ) -> KeyResult<V, (V, S::Path)> {
        let mut diagnostic = None;
        keyed_targets_with_diagnostic(args, planning, io, &mut diagnostic)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        keyed::<V,S>(args@,planning,old(io).log(),final(io).log(),out,Some(final(diagnostic))),
        out.is_ok() ==> final(diagnostic).is_none(),
    ))]
    fn keyed_targets_with_diagnostic<V: KeyData, S: KeySource<V>>(
        args: &[S::Arg],
        planning: bool,
        io: &mut S,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> KeyResult<V, (V, S::Path)> {
        *diagnostic = None;
        let env = io.environment()?;
        let (data, interface) = io.graph_for(args, planning)?;
        graph_targets(&env, data, interface, io, diagnostic)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait MatrixData: ScopeData {
        spec fn members(&self) -> Option<Map<Name,Self>>;
        fn copy_without_member(&self, name: &str) -> (out:Option<Self>)
            ensures match (self.members(),out) {
                (None,None) => true,
                (Some(row),Some(copy)) => copy.members()==Some(row.remove(name@)),
                _ => false,
            };
        fn same_value(&self, other: &Self) -> (out:bool)
            ensures out == (*self==*other),
                self.members().is_some() ==> out==(self.members()==other.members());
    }

    spec fn matrix_row<V: MatrixData>(plan: &V, checkout: &V) -> bool {
        match plan.members() {
            Some(row) => checkout.members()==Some(row.remove("shard"@)),
            None => false,
        }
    }

    // The native object iterator uses sorted unique names (serde_json BTreeMap).
    // Walking it to exhaustion on both sides compares the whole target domain.
    spec fn matrix_rows<V: MatrixData>(plan: InputPairs<V>, checkout: InputPairs<V>) -> bool
        decreases plan.len()
    {
        if plan.len()==0 { checkout.len()==0 }
        else if checkout.len()==0 { false }
        else {
            plan[0].0@==checkout[0].0@ && matrix_row(plan[0].1,checkout[0].1)
                && matrix_rows(plan.drop_first(),checkout.drop_first())
        }
    }

    spec fn matrix_matches<V: MatrixData>(plan: &V, checkout: &V) -> bool {
        match (plan.object_entries(),checkout.object_entries()) {
            (Some(left),Some(right)) => matrix_rows(left,right),
            _ => false,
        }
    }

    spec fn after_matrix_keys<V: MatrixData,S: KeySource<V>>(
        plan: &V, env: &Env, data: &V, dir: &S::Path,
        seen: Reads<V,S>, log: Reads<V,S>, out: KeyResult<V,V>,
    ) -> bool {
        exists|keyed:KeyResult<V,(V,S::Path)>|
            #[trigger] graph_keys::<V,S>(env,data,dir,seen,log,keyed)
            && out==match keyed {
                Err(e) => Err(e),
                Ok((checkout,_)) => matrix_result(plan,&checkout),
            }
    }

    spec fn matrix_result<V: MatrixData>(plan: &V, checkout: &V) -> KeyResult<V,V> {
        if matrix_matches(plan.at("targets"@),checkout.at("targets"@)) {
            Ok(*checkout.at("modules"@))
        } else {
            Err(V::Graph::message("worker compiler inputs differ from its plan"@))
        }
    }

    spec fn matrix_checkout_run<V: MatrixData,S: KeySource<V>>(
        plan: &V, prefix: Reads<V,S>, log: Reads<V,S>, out: KeyResult<V,V>,
    ) -> bool {
        (out matches Err(e) && log==prefix.push(SourceStep::Graph(Seq::empty(),true,Err(e))))
        || exists|data:V,dir:S::Path|{
            let seen=#[trigger] prefix.push(SourceStep::Graph(Seq::empty(),true,Ok((data,dir))));
            (out matches Err(e) && log==seen.push(SourceStep::Environment(Err(e))))
            || exists|env:Env| after_matrix_keys::<V,S>(
                plan,&env,&data,&dir,#[trigger] seen.push(SourceStep::Environment(Ok(env))),log,out)
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait MatrixData: ScopeData {
        fn copy_without_member(&self, name: &str) -> Option<Self>;
        fn same_value(&self, other: &Self) -> bool;
    }

    #[cfg(not(verus_keep_ghost))]
    impl MatrixData for Value {
        // verus-boundary 41ea0b6e85c8d9183c07ef9ac6012579338e293b9001af0d09626202fe4c21cb Clone the native JSON object and remove the supplied member alone.
        fn copy_without_member(&self, name: &str) -> Option<Self> {
            let mut fields = self.as_object()?.clone();
            fields.remove(name);
            Some(Value::Object(fields))
        }

        // verus-boundary e9ef2214b55cf918fbe2cc10da476b7535ce21452391830d9a261488f2e9678d Use native structural JSON equality, with object equality given by equality of the member maps.
        fn same_value(&self, other: &Self) -> bool {
            self == other
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
        ok==matrix_matches(plan,checkout),
    ))]
    fn match_matrix_targets<V: MatrixData>(plan: &V, checkout: &V) -> bool {
        let (Some(mut planned), Some(mut observed)) = (plan.object_rows(), checkout.object_rows())
        else {
            return false;
        };
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant matrix_matches(plan,checkout)==
                matrix_rows(V::object_left(&planned),V::object_left(&observed)),
            decreases V::object_left(&planned).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(InputPairs<V>,InputPairs<V>)> =
                verus_exec_expr!(Ghost((V::object_left(&planned), V::object_left(&observed))));
            let left = V::next_object(&mut planned);
            let right = V::next_object(&mut observed);
            #[cfg(verus_keep_ghost)]
            proof! { reveal_with_fuel(matrix_rows, 2); }
            let ((name, row), (current_name, current)) = match (left, right) {
                (None, None) => return true,
                (Some(left), Some(right)) => (left, right),
                _ => return false,
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(matrix_rows(before@.0,before@.1)==
                    (name@==current_name@ && matrix_row(row,current)
                        && matrix_rows(V::object_left(&planned),V::object_left(&observed))));
            }
            if name.as_str() != current_name.as_str() {
                return false;
            }
            let Some(expected) = row.copy_without_member("shard") else {
                return false;
            };
            if !expected.same_value(current) {
                return false;
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==matrix_result(plan,checkout)))]
    fn checked_matrix_modules<V: MatrixData>(plan: &V, checkout: &V) -> KeyResult<V, V> {
        if !match_matrix_targets(plan.field("targets"), checkout.field("targets")) {
            return Err(V::Graph::error(
                "worker compiler inputs differ from its plan",
            ));
        }
        Ok(checkout.field("modules").duplicate_json())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_checkout_run::<V,S>(plan,old(io).log(),final(io).log(),out),
    ))]
    fn read_matrix_checkout<V: MatrixData, S: KeySource<V>>(
        plan: &V,
        io: &mut S,
    ) -> KeyResult<V, V> {
        let args: &[S::Arg] = &[];
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(args@,Seq::<S::Arg>::empty());}
        let (data, interface) = io.graph_for(args, true)?;
        let env = io.environment()?;
        let mut diagnostic = None;
        let (checkout, _) = graph_targets(&env, data, interface, io, &mut diagnostic)?;
        checked_matrix_modules(plan, &checkout)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary abfc55c36a2ca2e0e79e84b6ef44d833531ac26253d28f4183c7447d401ee01b Supply the checkout's existing KeyReader to the verified historical matrix checkout.
    pub(crate) fn matrix_checkout(plan: &Value) -> Result<Value> {
        read_matrix_checkout(plan, &mut KeyReader(None))
    }

    #[cfg(test)]
    enum Input {
        Environment(Result<Env>),
        Graph(bool, Result<Value>),
        Load(&'static str, Result<Value>),
        Package(&'static str, Package<Value>),
        File(&'static str, Result<String>),
    }
    #[cfg(test)]
    struct Reader(std::collections::VecDeque<Input>);
    #[cfg(test)]
    impl KeySource<Value> for Reader {
        type Arg = OsString;
        type Path = std::path::PathBuf;
        fn environment(&mut self) -> Result<Env> {
            let Some(Input::Environment(r)) = self.0.pop_front() else {
                panic!("unexpected environment read")
            };
            r
        }
        fn graph_for(&mut self, args: &[OsString], planning: bool) -> Result<(Value, Self::Path)> {
            let Some(Input::Graph(mode, r)) = self.0.pop_front() else {
                panic!("unexpected graph read")
            };
            assert_eq!(planning, mode);
            if mode {
                assert!(args.is_empty());
            } else {
                assert_eq!(args, &[OsString::from("C")]);
            }
            Ok((r?, "interface".into()))
        }
        fn load(&mut self, owner: &str, interface: &Self::Path) -> Result<Package<Value>> {
            let (expected, loaded) = match self.0.pop_front() {
                Some(Input::Load(expected, config)) => (
                    expected,
                    config.map(|config| Package {
                        config,
                        plain: "plain".into(),
                        mathlib: "math".into(),
                        complete: "all".into(),
                    }),
                ),
                Some(Input::Package(expected, package)) => (expected, Ok(package)),
                _ => panic!("unexpected package load {owner}"),
            };
            assert_eq!(owner, expected);
            assert_eq!(interface, Path::new("interface"));
            loaded
        }
        fn file(&mut self, path: &str) -> Result<String> {
            let Some(Input::File(expected, r)) = self.0.pop_front() else {
                panic!("unexpected source {path}")
            };
            assert_eq!(path, expected);
            r
        }
    }
    #[cfg(test)]
    fn read_keys(steps: Vec<Input>, planning: bool) -> Result<Value> {
        let mut io = Reader(steps.into());
        let args = if planning {
            Vec::new()
        } else {
            vec![OsString::from("C")]
        };
        let out = keyed_targets(&args, planning, &mut io);
        assert!(io.0.is_empty());
        let (value, dir) = out?;
        assert_eq!(dir, Path::new("interface"));
        Ok(value)
    }
    #[cfg(test)]
    fn input_env() -> Input {
        Input::Environment(Ok((
            "lean".into(),
            vec!["linux".into()],
            "toolchain".into(),
        )))
    }
    #[cfg(test)]
    fn module(name: &str) -> Value {
        json!({"source":format!("{name}.lean"),"build":".","package":"toy","plugin_input":false,"conditional_backends":false})
    }

    #[cfg(test)]
    #[test]
    fn matrix_checkout_reads_graph_then_environment_and_returns_native_modules() {
        let modules = json!({
            "A":{"package":"toy","source":"lib/A.lean","build":"toy-out",
                "extra_builds":[],"shared_builds":[],"report":false,"report_utility":null,
                "conditional_backends":false,"plugin_input":false},
            "Other":module("Other"),
        });
        let data = json!({"graph":{"A":[]},"external":{"A":[]},"modules":modules,"roots":["A"]});
        let config = json!({"name":"toy","version":"0.7.1"});
        let file = "a".repeat(64);
        let hash = |text: &str| format!("{:x}", Sha256::digest(text.as_bytes()));
        let settings = hash(if option_env!("LEAN_CACHE_COMPILER_KEY_FORMAT").is_some() {
            r#"{"lean_exe":[],"lean_lib":[],"name":"toy","version":"0.7.1"}"#
        } else {
            r#"{"lean_exe":[],"lean_lib":[],"name":"toy"}"#
        });
        let key = hash(&format!(
            r#"[["lean",["linux"],"toolchain"],"toy","plain","lib/A.lean","toy-out","{settings}","{file}",[]]"#
        ));
        let plan = json!({"targets":{"A":{"key":key,"deps":[],"shard":"lane"}}});
        let mut io = Reader(
            vec![
                Input::Graph(true, Ok(data.clone())),
                input_env(),
                Input::Load("toy", Ok(config)),
                Input::File("lib/A.lean", Ok(file)),
            ]
            .into(),
        );
        assert_eq!(read_matrix_checkout(&plan, &mut io).unwrap(), modules);
        assert!(io.0.is_empty());

        for (steps, first_error) in [
            (
                vec![Input::Graph(true, Err("read graph".into()))],
                "read graph",
            ),
            (
                vec![
                    Input::Graph(true, Ok(data)),
                    Input::Environment(Err("compiler environment".into())),
                ],
                "compiler environment",
            ),
        ] {
            let mut io = Reader(steps.into());
            let err = read_matrix_checkout(&json!({}), &mut io).unwrap_err();
            assert_eq!(err.to_string(), first_error);
            assert!(io.0.is_empty());
        }
    }

    #[cfg(test)]
    #[test]
    fn matrix_checkout_compares_every_target_field_except_shard() {
        let checkout = json!({
            "modules":{"A":module("A"),"B":module("B"),"C":module("C")},
            "targets":{"A":{"key":"a","deps":[]},"B":{"key":"b","deps":["A","C"]},"C":{"key":"c","deps":[]}},
        });
        let exact = json!({
            "targets":{"A":{"key":"a","deps":[],"shard":null},
                       "B":{"key":"b","deps":["A","C"],"shard":{"nested":"ignored"}},
                       "C":{"key":"c","deps":[]}},
        });
        assert_eq!(
            checked_matrix_modules(&exact, &checkout).unwrap(),
            checkout["modules"]
        );
        assert_eq!(
            checked_matrix_modules(&json!({"targets":checkout["targets"]}), &checkout).unwrap(),
            checkout["modules"]
        );
        let empty = json!({"targets":{},"modules":{}});
        assert_eq!(checked_matrix_modules(&empty, &empty).unwrap(), json!({}));
        let mut cases = vec![json!({}), json!({"targets":null}), json!({"targets":{}})];
        let mut missing_target = exact.clone();
        missing_target["targets"]
            .as_object_mut()
            .unwrap()
            .remove("B");
        cases.push(missing_target);
        let mut extra_target = exact.clone();
        extra_target["targets"]["D"] = json!({"key":"c","deps":[]});
        cases.push(extra_target);
        let mut missing_key = exact.clone();
        missing_key["targets"]["A"]
            .as_object_mut()
            .unwrap()
            .remove("key");
        cases.push(missing_key);
        let mut missing_deps = exact.clone();
        missing_deps["targets"]["B"]
            .as_object_mut()
            .unwrap()
            .remove("deps");
        cases.push(missing_deps);
        for (target, field, value) in [
            ("A", "key", json!("wrong")),
            ("B", "deps", json!([])),
            ("B", "deps", json!(["C", "A"])),
            ("B", "deps", json!(["A", "A"])),
            ("B", "ignored", Value::Null),
        ] {
            let mut changed = exact.clone();
            changed["targets"][target][field] = value;
            cases.push(changed);
        }
        let mut nested_shard = exact;
        nested_shard["targets"]["B"]["deps"] = json!([{"shard":"A"}]);
        cases.push(nested_shard);
        for plan in cases {
            assert_eq!(
                checked_matrix_modules(&plan, &checkout)
                    .unwrap_err()
                    .to_string(),
                "worker compiler inputs differ from its plan",
                "{plan}"
            );
        }
    }

    #[cfg(test)]
    #[test]
    fn matrix_checkout_uses_865_effective_lock_and_d5_increment() {
        // 865a9dbf checkout projection from no-dag-input/static-wires.
        // Graph, seed environment, and the lock returned by Lake are observations at
        // the existing Rust test boundary. Neither row set is a recorded worker run.
        let files = ["D5/A.lean", "D5/B.lean", "D5/C.lean"];
        let data = json!({
            "graph":{"D5.A":[],"D5.B":[],"D5.C":["D5.A"]},
            "external":{"D5.A":[],"D5.B":[],"D5.C":[]},
            "modules":{
                "D5.A":{"package":"trureturing","source":files[0],"build":".",
                        "conditional_backends":false,"plugin_input":false},
                "D5.B":{"package":"trureturing","source":files[1],"build":".",
                        "conditional_backends":false,"plugin_input":false},
                "D5.C":{"package":"trureturing","source":files[2],"build":".",
                        "conditional_backends":false,"plugin_input":false},
            },
        });
        let first = [
            "ad1142d13cf2fd72a36bf06daf18ef6c685c00bdcddbb26179147a599690ac2d",
            "6fd76f400d9e9e40a7a05ec7ed2a923a0500817a3cea3e90c212a9c4070261cf",
            "000dfc6f915e380942beb9e92f2eec1c5650ea3e49b5360a9eb7fc31a144a1d2",
        ];
        let next = [
            "b2c373aa9775b841394f89c552a533f46646775ab8d791ca0916f28cbcd30d2f",
            "6fd76f400d9e9e40a7a05ec7ed2a923a0500817a3cea3e90c212a9c4070261cf",
            "24ae8629e3a5df2feae8b9ca0f36e6fd635e6d4e565b738230d591b00d72dc48",
        ];
        for (keys, a_sha, with_other_target) in [
            (
                first,
                "7dfa90925050cfb4224fd7b966ea6d85829abe0dc3037b12ea9424b8914a20f2",
                false,
            ),
            (
                next,
                "af68e0db0ee3b3bbc4659394b6bd095d3f232106756dd91ed79d9eb1bb5b29b9",
                true,
            ),
        ] {
            let mut config =
                json!({"name":"trureturing","lean_lib":[{"name":"D5"},{"name":"Other"}]});
            if with_other_target {
                config["lean_exe"] = json!([{"name":"auditor","root":"Other.Auditor"}]);
            }
            let read = |plan: &Value| {
                let lock = json!({"name":"trureturing","version":"1.1.0","packages":[]});
                let mut lake = Lake(Vec::new().into_iter());
                let package = package_from_lock(config.clone(), lock, &mut lake).unwrap();
                assert_eq!(
                    package.plain,
                    "4702ba18927835cdb55976be21efd812fc508536710e89b1179b2dbf2f10be9d"
                );
                let mut io = Reader(
                    vec![
                        Input::Graph(true, Ok(data.clone())),
                        Input::Environment(Ok((
                            "leanprover/lean4:v4.35.0".into(),
                            vec!["1111111111111111111111111111111111111111/linux-arm64".into()],
                            String::new(),
                        ))),
                        Input::Package("trureturing", package),
                        Input::File(files[0], Ok(a_sha.into())),
                        Input::File(
                            files[1],
                            Ok(
                                "ff6ccb9663e4a33b6109b07fcec532aff2024c64c7338f04f102a991395a7026"
                                    .into(),
                            ),
                        ),
                        Input::File(
                            files[2],
                            Ok(
                                "961cb8f273c57e0cb11d06699b5e23b4a31f66022ae5c0477533ee4e69f468be"
                                    .into(),
                            ),
                        ),
                    ]
                    .into(),
                );
                let out = read_matrix_checkout(plan, &mut io);
                assert!(io.0.is_empty());
                out
            };
            let plan = json!({"targets":{
                "D5.A":{"key":keys[0],"deps":[],"shard":"D5"},
                "D5.B":{"key":keys[1],"deps":[],"shard":"D5"},
                "D5.C":{"key":keys[2],"deps":["D5.A"],"shard":"D5"},
            }});
            assert_eq!(read(&plan).unwrap(), data["modules"]);
            if !with_other_target {
                let mut wrong = plan;
                wrong["targets"]["D5.A"]["key"] = json!(first[1]);
                assert_eq!(
                    read(&wrong).unwrap_err().to_string(),
                    "worker compiler inputs differ from its plan"
                );
            }
        }
    }

    #[cfg(test)]
    #[test]
    fn keyed_targets_keep_eight_fields_original_import_order_and_single_package_load() {
        use Input::*;
        let data = json!({"graph":{"A":[],"B":[],"C":["B","A","B"]},
            "external":{"A":["Init"],"B":["Mathlib.Data"],"C":["Unknown"]},
            "modules":{"A":module("A"),"B":module("B"),"C":module("C")},"roots":["C"]});
        // Fixed original compact wire bytes, independent of the production JSON builder.
        let hash = |text: &str| format!("{:x}", Sha256::digest(text.as_bytes()));
        let settings = hash(if option_env!("LEAN_CACHE_COMPILER_KEY_FORMAT").is_some() {
            r#"{"lean_exe":[],"lean_lib":[],"name":"toy","version":"0.7.1"}"#
        } else {
            r#"{"lean_exe":[],"lean_lib":[],"name":"toy"}"#
        });
        let key = |name: &str, pin: &str, digest: &str, pairs: &str| {
            hash(&format!(
                r#"[["lean",["linux"],"toolchain"],"toy","{pin}","{name}.lean",".","{settings}","{digest}",{pairs}]"#
            ))
        };
        let a = key("A", "plain", &"a".repeat(64), "[]");
        let b = key("B", "math", &"b".repeat(64), "[]");
        let pairs = format!(r#"[["B","{b}"],["A","{a}"],["B","{b}"]]"#);
        let c = key("C", "all", &"c".repeat(64), &pairs);
        let mut expected = data.clone();
        expected["environment"] = json!(["lean", ["linux"], "toolchain"]);
        expected["targets"] = json!({"A":{"key":a,"deps":[]},"B":{"key":b,"deps":[]},"C":{"key":c,"deps":["B","A","B"]}});
        for mode in [true, false] {
            let actual = read_keys(
                vec![
                    input_env(),
                    Graph(mode, Ok(data.clone())),
                    Load("toy", Ok(json!({"name":"toy","version":"0.7.1"}))),
                    File("A.lean", Ok("a".repeat(64))),
                    File("B.lean", Ok("b".repeat(64))),
                    File("C.lean", Ok("c".repeat(64))),
                ],
                mode,
            )
            .unwrap();
            assert_eq!(actual, expected);
        }
    }

    #[cfg(test)]
    #[test]
    fn keyed_targets_stop_on_first_environment_graph_or_native_input_error() {
        use Input::*;
        let fail = |steps| read_keys(steps, true).unwrap_err().to_string();
        assert_eq!(fail(vec![Environment(Err("platform".into()))]), "platform");
        assert_eq!(
            fail(vec![input_env(), Graph(true, Err("read graph".into()))]),
            "read graph"
        );
        let error = |data| fail(vec![input_env(), Graph(true, Ok(data))]);
        for (deps, msg) in [
            (json!(["Missing"]), "missing dependency: Missing"),
            (json!(["A"]), "cycle in compiler dependencies"),
        ] {
            assert_eq!(error(json!({"graph":{"A":deps},"external":{}})), msg);
        }
        let data = |row| json!({"graph":{"A":[]},"external":{},"modules":{"A":row}});
        for row in [
            json!({}),
            json!({"plugin_input":true}),
            json!({"plugin_input":false,"conditional_backends":true}),
        ] {
            assert_eq!(error(data(row)), "module needs native compiler inputs");
        }
        assert_eq!(
            error(data(
                json!({"plugin_input":false,"conditional_backends":false})
            )),
            "missing package"
        );
    }
    #[cfg(test)]
    #[test]
    fn keyed_targets_records_first_missing_importer_and_dependency_before_cycle() {
        let data = json!({
            "graph": {"Loop":["Loop"], "Z":["MissingLaterRow"], "A":["Loop","z","a"]},
            "external": {}
        });
        let mut io = Reader(vec![input_env(), Input::Graph(true, Ok(data))].into());
        let mut diagnostic = None;
        let error = keyed_targets_with_diagnostic(&[], true, &mut io, &mut diagnostic).unwrap_err();
        assert_eq!(error.to_string(), "missing dependency: z");
        assert!(matches!(
            diagnostic,
            Some(GraphDiagnostic::MissingEdge { importer, dependency })
                if importer == "A" && dependency == "z"
        ));
        assert!(io.0.is_empty());
    }

    #[cfg(test)]
    #[test]
    fn keyed_targets_records_only_the_closed_import_cycle() {
        for (graph, expected) in [
            (
                json!({"A":["Leaf","B"],"B":["Leaf","C"],"C":["D"],"D":["B"],"Leaf":[]}),
                vec!["B", "C", "D", "B"],
            ),
            (json!({"Loop":["Loop"]}), vec!["Loop", "Loop"]),
        ] {
            let data = json!({"graph": graph, "external": {}});
            let mut io = Reader(vec![input_env(), Input::Graph(true, Ok(data))].into());
            let mut diagnostic = None;
            let error =
                keyed_targets_with_diagnostic(&[], true, &mut io, &mut diagnostic).unwrap_err();
            assert_eq!(error.to_string(), "cycle in compiler dependencies");
            let Some(GraphDiagnostic::Cycle { path }) = diagnostic else {
                panic!("expected the closed import cycle");
            };
            assert_eq!(path, expected);
            assert!(io.0.is_empty());
        }
    }

    #[cfg(test)]
    #[test]
    fn keyed_targets_clears_previous_graph_diagnostic_before_reading_inputs() {
        let cyclic = json!({"graph":{"Loop":["Loop"]},"external":{}});
        let empty = json!({"graph":{},"external":{}});
        let mut diagnostic = None;
        for (steps, error) in [
            (vec![Input::Environment(Err("platform".into()))], "platform"),
            (vec![input_env(), Input::Graph(true, Err("read graph".into()))], "read graph"),
            (
                vec![
                    input_env(),
                    Input::Graph(true, Ok(json!({"graph":{"A":["missing"]},"external":0}))),
                ],
                "invalid type: integer `0`, expected a map",
            ),
        ] {
            let mut io = Reader(vec![input_env(), Input::Graph(true, Ok(cyclic.clone()))].into());
            assert_eq!(
                keyed_targets_with_diagnostic(&[], true, &mut io, &mut diagnostic)
                    .unwrap_err()
                    .to_string(),
                "cycle in compiler dependencies"
            );
            assert!(matches!(
                diagnostic.as_ref(),
                Some(GraphDiagnostic::Cycle { .. })
            ));
            assert!(io.0.is_empty());

            let mut io = Reader(steps.into());
            assert_eq!(
                keyed_targets_with_diagnostic(&[], true, &mut io, &mut diagnostic)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert!(diagnostic.is_none());
            assert!(io.0.is_empty());
        }
        let mut io = Reader(vec![input_env(), Input::Graph(true, Ok(empty))].into());
        let (out, dir) = keyed_targets_with_diagnostic(&[], true, &mut io, &mut diagnostic).unwrap();
        assert_eq!(out["targets"], json!({}));
        assert_eq!(dir, Path::new("interface"));
        assert!(diagnostic.is_none());
        assert!(io.0.is_empty());
    }

    #[cfg(test)]
    #[test]
    fn keyed_targets_preserve_package_projection_header_and_file_error_order() {
        use Input::*;
        let graph = || json!({"graph":{"A":[],"Next":["A"]},"external":{},"modules":{"A":{"package":"toy","plugin_input":false,"conditional_backends":false}}});
        let run = |data, config| {
            read_keys(
                vec![input_env(), Graph(true, Ok(data)), Load("toy", config)],
                true,
            )
            .unwrap_err()
            .to_string()
        };
        assert_eq!(run(graph(), Err("package".into())), "package");
        assert_eq!(
            run(graph(), Ok(json!(null))),
            "invalid Lake project configuration"
        );
        assert_eq!(run(graph(), Ok(json!({}))), "incomplete header graph");
        let mut p = graph();
        p["external"]["A"] = json!([]);
        assert_eq!(run(p.clone(), Ok(json!({}))), "missing source");
        p["modules"]["A"] = module("A");
        assert_eq!(
            read_keys(
                vec![
                    input_env(),
                    Graph(true, Ok(p)),
                    Load("toy", Ok(json!({}))),
                    File("A.lean", Err("source changed".into()))
                ],
                true
            )
            .unwrap_err()
            .to_string(),
            "source changed"
        );
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum KeyEvent<A,V,E>{
        Lookup(Seq<A>,std::result::Result<V,E>),
        Output(V),
        Diagnostic(Name,E),
    }
    trait KeyConsole<A,V,E>{
        spec fn events(&self)->Seq<KeyEvent<A,V,E>>;
        fn lookup(&mut self,args:&[A])->(r:std::result::Result<V,E>)
            ensures final(self).events()==old(self).events().push(KeyEvent::Lookup(args@,r));
        fn stdout(&mut self,value:V)
            ensures final(self).events()==old(self).events().push(KeyEvent::Output(value));
        fn stderr(&mut self,prefix:&str,error:E)
            ensures final(self).events()==old(self).events().push(KeyEvent::Diagnostic(prefix@,error));
    }
    spec fn issued<A,V,E>(args:Seq<A>,prior:Seq<KeyEvent<A,V,E>>,end:Seq<KeyEvent<A,V,E>>,code:u8)->bool{
        (code==0 && exists|v:V| end==#[trigger] prior.push(KeyEvent::Lookup(args,Ok(v))).push(KeyEvent::Output(v))) ||
        (code==1 && exists|e:E| end==#[trigger] prior.push(KeyEvent::Lookup(args,Err(e))).push(KeyEvent::Diagnostic(""@,e)))
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait KeyConsole<A, V, E> {
        fn lookup(&mut self, args: &[A]) -> std::result::Result<V, E>;
        fn stdout(&mut self, value: V);
        fn stderr(&mut self, prefix: &str, error: E);
    }
    #[cfg(not(verus_keep_ghost))]
    impl KeyConsole<OsString, Value, Box<dyn Error>> for Native {
        // verus-boundary 2eb222a36ae9b5b0d8b6696849628caa7b76c91cfcf9dba2da33a999f098a795 Forward the supplied native root slice unchanged to the original targets reader.
        fn lookup(&mut self, args: &[OsString]) -> Result<Value> {
            targets(args)
        }
        // verus-boundary 224b966c2f6c7702608cfba4c59b9445c36bde6a9d020c68b71466ca3ce7d431 Use the native JSON display formatter on stdout followed by one newline.
        fn stdout(&mut self, value: Value) {
            println!("{value}");
        }
        // verus-boundary aca1d054c4783387b89bb75d8a5e55057d35a6ea40aefeb0e071703b3e891768 Display the supplied prefix and native error on stderr followed by one newline.
        fn stderr(&mut self, prefix: &str, error: Box<dyn Error>) {
            eprintln!("{prefix}{error}");
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
        issued(args@,old(io).events(),final(io).events(),code),
    ))]
    fn run_keys<A, V, E, C: KeyConsole<A, V, E>>(args: &[A], io: &mut C) -> u8 {
        match io.lookup(args) {
            Ok(value) => {
                io.stdout(value);
                0
            }
            Err(error) => {
                io.stderr("", error);
                1
            }
        }
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary e1ed7efe65ab53f06075a12e242d37757e91c8ce53f9ed732dc7373cc2c6220e Bind the native arguments and streams to run_keys and convert the verified byte to ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(run_keys(args, &mut Native))
    }

    #[cfg(test)]
    #[derive(Debug, PartialEq)]
    enum KeyCall {
        Lookup(Vec<OsString>),
        Stdout(String),
        Stderr(String),
    }
    #[cfg(test)]
    #[derive(Default)]
    struct KeyMock {
        calls: Vec<KeyCall>,
        answer: Option<Result<Value>>,
    }
    #[cfg(test)]
    impl KeyConsole<OsString, Value, Box<dyn Error>> for KeyMock {
        fn lookup(&mut self, args: &[OsString]) -> Result<Value> {
            self.calls.push(KeyCall::Lookup(args.to_vec()));
            self.answer.take().expect("unexpected target lookup")
        }
        fn stdout(&mut self, value: Value) {
            self.calls.push(KeyCall::Stdout(format!("{value}\n")));
        }
        fn stderr(&mut self, prefix: &str, error: Box<dyn Error>) {
            self.calls
                .push(KeyCall::Stderr(format!("{prefix}{error}\n")));
        }
    }
    #[cfg(test)]
    #[test]
    fn source_keys_emits_only_the_original_result_or_first_error() {
        let args = vec![
            OsString::from("Z"),
            OsString::from("A"),
            OsString::from("Z"),
        ];
        let mut io = KeyMock {
            answer: Some(Ok(json!({"targets":{"Z":{"deps":["A","A"]}}}))),
            ..Default::default()
        };
        assert_eq!(run_keys(&args, &mut io), 0);
        assert_eq!(
            io.calls,
            vec![
                KeyCall::Lookup(args),
                KeyCall::Stdout("{\"targets\":{\"Z\":{\"deps\":[\"A\",\"A\"]}}}\n".into())
            ]
        );
        let mut io = KeyMock {
            answer: Some(Err("missing dependency: Z".into())),
            ..Default::default()
        };
        assert_eq!(run_keys(&[], &mut io), 1);
        assert_eq!(
            io.calls,
            vec![
                KeyCall::Lookup(vec![]),
                KeyCall::Stderr("missing dependency: Z\n".into())
            ]
        );
    }
    #[cfg(test)]
    #[test]
    fn restore_selection_keeps_reported_keys_or_silently_retries_the_original_roots() {
        let args = vec!["Z".into(), "A".into(), "Z".into()];
        let mut io = KeyMock::default();
        let original =
            json!({"targets":{"Z":{"key":"compiler"}},"reports":{"Z":{"key":"projected"}}});
        assert_eq!(
            restore_selection(&args, Ok(Some(original.clone())), &mut io).unwrap(),
            original
        );
        assert!(io.calls.is_empty());
        let fallback = json!({"targets":{"Z":{"key":"plain"}}});
        io.answer = Some(Ok(fallback.clone()));
        assert_eq!(
            restore_selection(&args, Ok(None), &mut io).unwrap(),
            fallback
        );
        assert_eq!(io.calls, vec![KeyCall::Lookup(args.clone())]);
        let mut io = KeyMock {
            answer: Some(Err("unknown root".into())),
            ..Default::default()
        };
        assert_eq!(
            restore_selection(&args, Ok(None), &mut io)
                .unwrap_err()
                .to_string(),
            "unknown root"
        );
        assert_eq!(io.calls, vec![KeyCall::Lookup(args)]);
    }
    #[cfg(test)]
    #[test]
    fn restore_selection_warns_before_lookup_and_returns_the_first_fallback_error() {
        #[cfg(unix)]
        let bad_root = <OsString as std::os::unix::ffi::OsStringExt>::from_vec(vec![0xff, b'A']);
        #[cfg(not(unix))]
        let bad_root = OsString::from("bad root");
        let args = vec![OsString::from("B"), bad_root, OsString::from("B")];
        let expected = vec![
            KeyCall::Stderr(
                "Report scope unavailable; restoring compiler imports: invalid root\n".into(),
            ),
            KeyCall::Lookup(args.clone()),
        ];
        let mut io = KeyMock {
            answer: Some(Err(std::io::Error::other("source unavailable").into())),
            ..Default::default()
        };
        let err = restore_selection(&args, Err("invalid root".into()), &mut io).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().to_string(),
            "source unavailable"
        );
        assert_eq!(io.calls, expected);
        let value = json!({"targets":{"B":{"key":"compiler"}}});
        let mut io = KeyMock {
            answer: Some(Ok(value.clone())),
            ..Default::default()
        };
        assert_eq!(
            restore_selection(&args, Err("invalid root".into()), &mut io).unwrap(),
            value
        );
        assert_eq!(io.calls, expected);
    }
    #[cfg(test)]
    #[derive(Default)]
    struct ReportMock {
        compiler: Option<Result<Value>>,
        modules: Option<Result<Option<Reported>>>,
        request: Option<(Scope<Value>, bool)>,
        project: Option<Value>,
        answer: Option<Result<Value>>,
    }
    #[cfg(test)]
    impl ReportReader<Value> for ReportMock {
        fn decode_checkout(data: &[u8]) -> Result<Checkout<Value>> {
            Native::decode_checkout(data)
        }
        fn decode_scope(data: &[u8]) -> Result<Scope<Value>> {
            Native::decode_scope(data)
        }
        fn decode_project(data: &[u8]) -> Result<Value> {
            Native::decode_project(data)
        }
        fn modules(&mut self) -> Result<Option<Reported>> {
            self.modules.take().expect("unexpected module lookup")
        }
        fn resolve(&mut self, req: Scope<Value>, checkout: bool) -> Result<Value> {
            assert!(self.modules.is_none());
            self.request = Some((req, checkout));
            self.answer.take().expect("unexpected scope resolution")
        }
        fn project(&mut self, req: Value) -> Result<Value> {
            self.project = Some(req);
            self.answer.take().expect("unexpected projection")
        }
    }
    #[cfg(test)]
    #[test]
    fn checkout_reports_rejects_extra_fields_before_consulting_modules() {
        let mut io = ReportMock::default();
        for key in [
            "utilities",
            "reported",
            "scope_inputs",
            "selected",
            "utility_error",
        ] {
            let data = json!({"targets":{},(key):{}}).to_string().into_bytes();
            let e = report_input(Ok(data), ReportMode::Checkout, &mut io).unwrap_err();
            assert!(e.to_string().contains(&format!("unknown field `{key}`")));
        }
        io.modules = Some(Err("unsafe report declaration".into()));
        let error = read_checkout(br#"{"targets":{}}"#, &mut io).unwrap_err();
        assert_eq!(error.to_string(), "unsafe report declaration");
        assert!(io.request.is_none());
        assert!(io.modules.is_none());
    }
    #[cfg(test)]
    #[test]
    fn checkout_reports_forwards_only_checkout_inputs_and_registered_modules() {
        let data = json!({"targets":{"A":{"key":"original","deps":[]}},"requested":["A"],"scope_roots":[],"restore_only":true});
        let modules = Reported::from([("A".into(), "A.lean".into())]);
        let result = json!({"targets":{"A":{"compiler_input":"original","key":null}}});
        let mut io = ReportMock {
            modules: Some(Ok(Some(modules.clone()))),
            answer: Some(Ok(result.clone())),
            ..Default::default()
        };
        assert_eq!(
            report_input(
                Ok(data.to_string().into_bytes()),
                ReportMode::Checkout,
                &mut io
            )
            .unwrap(),
            result
        );
        let (req, checkout) = io.request.unwrap();
        assert!(checkout && req.restore_only);
        assert_eq!(req.targets["A"], data["targets"]["A"]);
        assert_eq!(req.requested, Some(Roots::from(["A".into()])));
        assert_eq!(req.scope_roots, Some(Roots::new()));
        assert_eq!(req.reported, Some(modules));
        assert!(req.scope_inputs.is_empty() && req.utilities.is_none() && !req.utility_error);
        assert!(io.project.is_none());
    }
    #[cfg(test)]
    #[test]
    fn report_commands_keep_scope_projection_first_error_and_exact_streams() {
        let mut io = ReportMock::default();
        let mut console = KeyMock::default();
        for mode in [
            ReportMode::Checkout,
            ReportMode::Report(false),
            ReportMode::Report(true),
        ] {
            let result = report_input(Err("read failed".into()), mode, &mut io);
            assert_eq!(report_result(result, &mut console), 1);
            assert_eq!(
                console.calls,
                vec![KeyCall::Stderr("report targets: read failed\n".into())]
            );
            console.calls.clear();
        }
        let invalid =
            report_input(Ok(b"{}".to_vec()), ReportMode::Report(true), &mut io).unwrap_err();
        assert!(invalid.to_string().contains("missing field `targets`"));
        io.answer = Some(Err("missing compiler targets".into()));
        let result = report_input(Ok(b"{}".to_vec()), ReportMode::Report(false), &mut io);
        assert_eq!(io.project.take(), Some(json!({})));
        assert_eq!(report_result(result, &mut console), 1);
        assert_eq!(
            console.calls,
            vec![KeyCall::Stderr(
                "report targets: missing compiler targets\n".into()
            )]
        );
        console.calls.clear();
        io.answer = Some(Ok(json!({"subset":["A","B"]})));
        let result = report_input(
            Ok(br#"{"targets":{},"reported":{"A":"A.lean"}}"#.to_vec()),
            ReportMode::Report(true),
            &mut io,
        );
        let (req, checkout) = io.request.unwrap();
        assert!(!checkout && !req.restore_only && !req.utility_error);
        assert_eq!(req.reported.unwrap()["A"], "A.lean");
        assert_eq!(report_result(result, &mut console), 0);
        assert_eq!(
            console.calls,
            vec![KeyCall::Stdout("{\"subset\":[\"A\",\"B\"]}\n".into())]
        );
    }
    #[cfg(test)]
    impl InstallReader<Value> for ReportMock {
        type Arg = OsString;
        fn root_name(arg: &OsString) -> Option<&str> {
            arg.to_str()
        }
        fn compiler(&mut self, args: &[OsString]) -> Result<Value> {
            assert!(args.is_empty());
            assert!(self.modules.is_none());
            self.compiler.take().expect("unexpected compiler lookup")
        }
    }
    #[cfg(test)]
    fn install_reader() -> ReportMock {
        ReportMock {
            modules: Some(Ok(Some(Reported::from([("A".into(), "A.lean".into())])))),
            ..Default::default()
        }
    }
    #[cfg(test)]
    #[test]
    fn with_reports_stops_before_lookup_for_absent_empty_and_invalid_roots() {
        #[cfg(unix)]
        let invalid = <OsString as std::os::unix::ffi::OsStringExt>::from_vec(vec![255]);
        #[cfg(not(unix))]
        let invalid = OsString::from("unknown");
        let args = vec![OsString::from("A"), invalid];
        for reports in [None, Some(Reported::new())] {
            let mut io = ReportMock {
                modules: Some(Ok(reports)),
                ..Default::default()
            };
            assert!(with_reports(&args, &mut io).unwrap().is_none());
            assert!(io.modules.is_none());
        }
        let mut io = ReportMock {
            modules: Some(Err("unsafe report declaration".into())),
            ..Default::default()
        };
        assert_eq!(
            with_reports(&args, &mut io).unwrap_err().to_string(),
            "unsafe report declaration"
        );
        #[cfg(unix)]
        assert_eq!(
            with_reports(&args, &mut install_reader())
                .unwrap_err()
                .to_string(),
            "invalid root"
        );
    }
    #[cfg(test)]
    #[test]
    fn with_reports_missing_root_skips_scope_and_resolution_failure_warns_before_retry() {
        let args = vec!["A".into(), "X".into(), "A".into()];
        let mut io = install_reader();
        io.compiler = Some(Err("broken graph".into()));
        assert_eq!(
            with_reports(&args, &mut io).unwrap_err().to_string(),
            "broken graph"
        );
        let mut io = install_reader();
        io.compiler = Some(Ok(json!({"targets":{"A":{"key":"a"}}})));
        let out = with_reports(&args, &mut io).unwrap();
        assert!(out.is_none());
        assert!(io.request.is_none() && io.compiler.is_none());
        let mut io = install_reader();
        io.compiler = Some(Ok(json!({"targets":{"A":{},"X":{}}})));
        io.answer = Some(Err("missing claim module".into()));
        let mut console = KeyMock {
            answer: Some(Err("original import error".into())),
            ..Default::default()
        };
        let first = with_reports(&args, &mut io);
        let err = restore_selection(&args, first, &mut console).unwrap_err();
        assert_eq!(err.to_string(), "original import error");
        assert_eq!(
            console.calls,
            vec![
                KeyCall::Stderr(
                    "Report scope unavailable; restoring compiler imports: missing claim module\n"
                        .into()
                ),
                KeyCall::Lookup(args)
            ]
        );
    }
    #[cfg(test)]
    #[test]
    fn with_reports_preserves_compiler_keys_and_support_outside_requested_imports() {
        let data = json!({"targets":{"A":{"key":"a","deps":["B"]},"B":{"key":"b"},"C":{"key":"c"},"D":{"key":"d"},"E":{"key":"e"}},
            "modules":{"A":{"source":"A.lean"},"C":{"source":"C.lean"}},"environment":["lean"]});
        let projection = json!({"targets":{"A":{"key":"report","compiler_input":"a"},"C":{"key":"extra"}},"selected":{"A":"A.lean","C":"C.lean"},
            "utilities":{"A.lean":{"claimModule":"D"}},"wanted":["A","B","C"],"supporting":["D"]});
        let mut io = install_reader();
        io.compiler = Some(Ok(data.clone()));
        io.answer = Some(Ok(projection.clone()));
        let out = with_reports(&["A".into(), "A".into()], &mut io)
            .unwrap()
            .unwrap();
        let (req, checkout) = io.request.unwrap();
        assert!(req.restore_only && checkout);
        assert_eq!(req.requested, Some(Roots::from(["A".into()])));
        assert_eq!(req.scope_roots, req.requested);
        assert_eq!(req.reported.unwrap()["A"], "A.lean");
        assert!(req.utilities.is_none() && req.scope_inputs.is_empty() && !req.utility_error);
        assert_eq!(req.targets.len(), 5);
        let mut expected = data;
        expected["targets"].as_object_mut().unwrap().remove("E");
        expected["reports"] = projection["targets"].clone();
        expected["modules"]["A"]["report_utility"] = json!({"claimModule":"D"});
        expected["modules"]["C"]["report_utility"] = Value::Null;
        assert_eq!(out, expected);
    }
    #[cfg(test)]
    #[test]
    fn installed_projection_preserves_decode_and_path_error_order() {
        let mut projection = json!({"wanted":"bad","supporting":false,"selected":false});
        let error = |p: &Value| installed_projection(json!({}), p).unwrap_err().to_string();
        assert_eq!(
            error(&projection),
            serde_json::from_value::<Roots>(json!("bad"))
                .unwrap_err()
                .to_string()
        );
        projection["wanted"] = json!([]);
        assert_eq!(
            error(&projection),
            serde_json::from_value::<Roots>(json!(false))
                .unwrap_err()
                .to_string()
        );
        projection["supporting"] = json!([]);
        assert_eq!(error(&projection), "invalid report scope");
        projection["selected"] = json!({"A":42});
        assert_eq!(error(&projection), "invalid report path");
        projection["selected"] = json!({});
        assert_eq!(error(&projection), "missing compiler targets");
    }
    #[cfg(test)]
    fn scope_input(input: Value) -> Result<Value> {
        resolve_scope(
            serde_json::from_value::<Scope<Value>>(input)?,
            false,
            &mut Native,
            &mut Native,
        )
    }
    #[cfg(test)]
    #[test]
    fn scope_checks_decode_then_missing_edges_then_cycles_before_registration() {
        let mut data = json!({"targets":{"A":{"deps":["A"]},"B":{"deps":["absent"]},"C":{"deps":7}},"reported":{"missing":"path"}});
        let error = |v: &Value| scope_input(v.clone()).unwrap_err().to_string();
        assert_eq!(
            error(&data),
            serde_json::from_value::<Vec<String>>(json!(7))
                .unwrap_err()
                .to_string()
        );
        data["targets"]["C"]["deps"] = json!([]);
        assert_eq!(error(&data), "missing dependency: absent");
        data["targets"]["B"]["deps"] = json!([]);
        assert_eq!(error(&data), "cycle in compiler dependencies");
        data["targets"]["A"]["deps"] = json!([]);
        assert_eq!(
            error(&data),
            "reported module is outside the compiler release"
        );
    }
    #[cfg(test)]
    #[test]
    fn scope_selects_known_requested_closure_and_preserves_absent_versus_empty() {
        let mut input = json!({"targets":{"A":{"deps":["B"],"key":"a"},"B":{"deps":[],"key":"b"},"C":{"deps":[],"key":"c"},"D":{"deps":[],"key":"d"},"E":{"deps":[],"key":"e"}},
            "reported":{"A":"A.lean","B":"B.lean","C":"C.lean","E":"E.lean"},"requested":["A","absent"],"scope_roots":["A","absent"]});
        assert_eq!(
            scope_input(input.clone()).unwrap(),
            json!({"subset":["A","B"],"roots":["A"],"wanted":["A","B"],"selected":{"A":"A.lean","B":"B.lean"}})
        );
        input["requested"] = Value::Null;
        let all = scope_input(input.clone()).unwrap();
        assert_eq!(
            all,
            json!({"subset":null,"roots":[],"wanted":["A","B","C","D","E"],"selected":input["reported"]})
        );
        input["requested"] = json!([]);
        let none = scope_input(input).unwrap();
        assert_eq!(none["selected"], json!({}));
        assert_eq!(none["wanted"], json!([]));
        assert_eq!(none["roots"], json!([]));
        assert_eq!(none["subset"], Value::Null);
    }
    #[cfg(test)]
    #[test]
    fn scope_subset_counts_unicode_scalars_and_one_separator_per_name() {
        for length in [63998, 63999, 64000] {
            let name = "α".repeat(length);
            let input = json!({"targets":{(name.clone()):{"deps":[],"key":"long"}},
                "reported":{(name.clone()):"long.lean"},"requested":[name]});
            let out = scope_input(input).unwrap();
            assert_eq!(
                out["subset"],
                if length == 63998 {
                    json!([name])
                } else {
                    Value::Null
                }
            );
        }
        let mut names = Reported::from([("a".into(), "x".into()), ("β".repeat(63997), "y".into())]);
        assert!(report_subset::<Value>(&names, true).is_none());
        names.remove("a");
        assert!(report_subset::<Value>(&names, true).is_some());
        assert!(report_subset::<Value>(&names, false).is_none());
    }
    #[cfg(test)]
    struct TestWorkspace {
        reply: Option<Result<Value>>,
        calls: Vec<Vec<String>>,
        warnings: Vec<String>,
    }
    #[cfg(test)]
    impl Workspace<Value> for TestWorkspace {
        fn capture(&mut self, args: &[&str]) -> Result<Value> {
            self.calls
                .push(args.iter().map(|s| s.to_string()).collect());
            self.reply.take().expect("unexpected workspace call")
        }
        fn warn(&mut self, prefix: &str, e: Box<dyn Error>) {
            self.warnings.push(format!("{prefix}{e}"));
        }
    }
    #[cfg(test)]
    fn workspace_fixture(reply: Result<Value>) -> TestWorkspace {
        TestWorkspace {
            reply: Some(reply),
            calls: Vec::new(),
            warnings: Vec::new(),
        }
    }
    #[cfg(test)]
    fn prior_inputs() -> UtilityInputs<Value> {
        UtilityInputs {
            scopes: BTreeMap::from([("prior".into(), Roots::new())]),
            utilities: Some(BTreeMap::new()),
            failed: false,
        }
    }
    #[cfg(test)]
    #[test]
    fn workspace_checks_checkout_count_subset_and_decode_order() {
        let mut io = workspace_fixture(Ok(
            json!({"scope_inputs":{"A.lean":["C"]},"utilities":{"A.lean":{"claimModule":"D"}}}),
        ));
        for (checkout, count) in [(false, 1), (true, 0)] {
            let out =
                workspace_inputs(checkout, count, None, prior_inputs(), false, &mut io).unwrap();
            assert!(out.scopes.contains_key("prior") && io.calls.is_empty());
        }
        let names = ["A".to_owned(), "Ω.B".to_owned()];
        let initial = UtilityInputs {
            failed: true,
            ..prior_inputs()
        };
        let got = workspace_inputs(
            true,
            2,
            Some(names.iter().collect()),
            initial,
            false,
            &mut io,
        )
        .unwrap();
        assert_eq!(io.calls, [["--targets", "A Ω.B"]]);
        assert!(got.failed && io.warnings.is_empty());
        assert_eq!(
            got.scopes,
            BTreeMap::from([("A.lean".into(), Roots::from(["C".into()]))])
        );
        assert_eq!(got.utilities.unwrap()["A.lean"]["claimModule"], "D");
        for (scope, error) in [
            (
                json!(7),
                serde_json::from_value::<ScopeInputs>(json!(7)).unwrap_err(),
            ),
            (
                json!({}),
                serde_json::from_value::<RowMap<Value>>(json!(false)).unwrap_err(),
            ),
        ] {
            let mut io = workspace_fixture(Ok(json!({"scope_inputs":scope,"utilities":false})));
            let err = workspace_inputs(true, 1, None, prior_inputs(), true, &mut io)
                .err()
                .unwrap();
            assert_eq!(err.to_string(), error.to_string());
            assert_eq!(io.calls, [Vec::<String>::new()]);
            assert!(io.warnings.is_empty());
        }
    }
    #[cfg(test)]
    #[test]
    fn workspace_warns_only_on_restore_reader_failure_and_preserves_prior_inputs() {
        for restore in [false, true] {
            let mut io = workspace_fixture(Err("reader failed".into()));
            let read = workspace_inputs(true, 1, None, prior_inputs(), restore, &mut io);
            assert_eq!(io.calls, [Vec::<String>::new()]);
            if restore {
                let got = read.unwrap();
                assert_eq!(
                    io.warnings,
                    [
                        "Report inputs unavailable; restoring matching compiler artifacts: reader failed"
                    ]
                );
                assert!(got.failed);
                assert_eq!(got.scopes, prior_inputs().scopes);
                assert_eq!(got.utilities, prior_inputs().utilities);
            } else {
                assert_eq!(read.err().unwrap().to_string(), "reader failed");
                assert!(io.warnings.is_empty());
            }
        }
    }
    #[cfg(test)]
    fn report_scope_fixture() -> Value {
        json!({"targets":{"A":{"deps":["B"],"key":"a"},"B":{"deps":[],"key":"b"},
                "C":{"deps":[],"key":"c"},"D":{"deps":[],"key":"d"},"E":{"deps":[],"key":"e"}},
            "reported":{"A":"A.lean","B":"B.lean","C":"C.lean","E":"E.lean"},
            "requested":["A","absent"],"scope_roots":["A","absent"],
            "utilities":{"A.lean":{"claimModule":"D"}},"scope_inputs":{"A.lean":["C"],"B.lean":["E"]}})
    }
    #[cfg(test)]
    #[test]
    fn scope_checks_all_claim_fields_before_filtering_outside_dependencies() {
        let mut bad = report_scope_fixture();
        bad["utilities"]["A.lean"]["claimModule"] = json!("absent");
        bad["utilities"]["C.lean"] = json!({});
        for restore in [false, true] {
            bad["restore_only"] = json!(restore);
            assert_eq!(
                scope_input(bad.clone()).unwrap_err().to_string(),
                "missing claim module"
            );
        }
        bad["utilities"]["C.lean"] = json!({"claimModule":"D"});
        bad["restore_only"] = json!(false);
        assert_eq!(
            scope_input(bad.clone()).unwrap_err().to_string(),
            "report dependency is outside the compiler publication"
        );
        bad["restore_only"] = json!(true);
        let filtered = scope_input(bad.clone()).unwrap();
        assert_eq!(filtered["selected"], json!({"B":"B.lean","C":"C.lean"}));
        assert!(filtered["targets"]["A"]["key"].is_null());
        assert!(filtered["targets"]["B"]["key"].is_string());
        bad["utility_error"] = json!(true);
        let fallback = scope_input(bad.clone()).unwrap();
        assert_eq!(fallback["selected"], json!({}));
        assert_eq!(fallback["wanted"], json!(["A", "B"]));
        bad["restore_only"] = json!(false);
        assert_eq!(
            scope_input(bad).unwrap_err().to_string(),
            "report utility inputs unavailable"
        );
    }
    #[cfg(test)]
    #[test]
    fn scope_expands_only_registered_requested_roots_before_projecting_claims() {
        let input = report_scope_fixture();
        let full = scope_input(input.clone()).unwrap();
        assert_eq!(full["subset"], json!(["A", "B"]));
        assert_eq!(full["roots"], json!(["A"]));
        assert_eq!(full["wanted"], json!(["A", "B", "C"]));
        assert_eq!(full["supporting"], json!(["D"]));
        assert_eq!(full["scope_roots"], json!(["A", "C", "absent"]));
        assert_eq!(
            full["selected"],
            json!({"A":"A.lean","B":"B.lean","C":"C.lean"})
        );
        assert_eq!(full["targets"]["A"]["report_inputs"], json!(["A", "D"]));
        assert_eq!(
            full["targets"]["E"],
            json!({"key":null,"deps":[],"compiler_input":"e","report_inputs":[]})
        );
        assert_eq!(full["targets"]["D"], input["targets"]["D"]);
        let mut more = input;
        more["requested"] = json!(["A", "B", "C"]);
        more["targets"]["E"]["deps"] = json!(["D"]);
        let both = scope_input(more).unwrap();
        assert_eq!(both["scope_roots"], json!(["A", "C", "E", "absent"]));
        assert_eq!(both["wanted"], json!(["A", "B", "C", "D", "E"]));
        assert_eq!(both["supporting"], json!([]));
    }
    #[cfg(test)]
    #[test]
    fn scope_skips_expansion_without_scope_or_active_report_roots() {
        let mut input = report_scope_fixture();
        input["scope_roots"] = Value::Null;
        let none = scope_input(input.clone()).unwrap();
        assert_eq!(none["scope_roots"], Value::Null);
        assert_eq!(none["wanted"], json!(["A", "B"]));
        input["scope_roots"] = json!(["E"]);
        input["targets"]["D"]["deps"] = json!(["B"]);
        input["requested"] = json!(["D"]);
        let ignored = scope_input(input.clone()).unwrap();
        assert_eq!(ignored["roots"], json!([]));
        assert_eq!(ignored["scope_roots"], json!(["E"]));
        assert_eq!(ignored["wanted"], json!(["B", "D"]));
        assert_eq!(ignored["selected"], json!({"B":"B.lean"}));
        input["requested"] = json!([]);
        input["utility_error"] = json!(true);
        let empty = scope_input(input.clone()).unwrap();
        assert_eq!(empty["selected"], json!({}));
        assert_eq!(empty["wanted"], json!([]));
        input["utility_error"] = json!(false);
        input["requested"] = Value::Null;
        let all = scope_input(input).unwrap();
        assert_eq!(all["selected"].as_object().unwrap().len(), 4);
        assert!(all["subset"].is_null());
    }
    #[cfg(test)]
    #[test]
    fn report_rows_preserve_first_decode_failure_and_missing_row_order() {
        let reported =
            Reported::from([("A".into(), "A.lean".into()), ("B".into(), "B.lean".into())]);
        let mut selected = Reported::from([("A".into(), "A.lean".into())]);
        let data = json!({"targets":{"A":{"report_inputs":17},"B":{"report_inputs":false}}});
        let error = |chosen: &Reported| {
            merge_reports(RowMap::new(), data.clone(), &reported, chosen)
                .err()
                .unwrap()
                .to_string()
        };
        assert_eq!(
            error(&selected),
            serde_json::from_value::<Vec<String>>(json!(17))
                .unwrap_err()
                .to_string()
        );
        selected.remove("A");
        selected.insert("B".into(), "B.lean".into());
        assert_eq!(error(&selected), "missing report row");
    }
    #[cfg(test)]
    #[test]
    fn report_rows_move_selected_values_collect_support_and_clear_only_reported_keys() {
        let reported =
            Reported::from([("A".into(), "A.lean".into()), ("B".into(), "B.lean".into())]);
        let selected = Reported::from([("B".into(), "B.lean".into())]);
        let original = RowMap::from([
            ("A".into(), json!({"key":"a","extra":1})),
            ("B".into(), json!({"key":"b"})),
            ("C".into(), json!({"key":"c"})),
        ]);
        let data = json!({"targets":{"B":{"compiler_input":"b","key":"report","report_inputs":["B","C","C"]}},"empty_projections":{"B":{"key":"empty"}}});
        let merged = merge_reports(original, data.clone(), &reported, &selected).unwrap();
        assert_eq!(
            merged.rows["A"],
            json!({"key":null,"extra":1,"compiler_input":"a","report_inputs":[]})
        );
        assert_eq!(merged.rows["B"], data["targets"]["B"]);
        assert_eq!(merged.rows["C"], json!({"key":"c"}));
        assert_eq!(
            merged.projected,
            json!({"targets":{"B":null},"empty_projections":data["empty_projections"]})
        );
        assert_eq!(merged.support, Roots::from(["B".into(), "C".into()]));
    }
    #[cfg(test)]
    #[test]
    fn resolve_scope_keeps_initial_header_and_stops_before_projection_on_first_error() {
        let mut input = report_scope_fixture();
        input["utilities"] = Value::Null;
        let mut io = ReportMock::default();
        let mut workspace = workspace_fixture(Err("workspace first".into()));
        let req = || serde_json::from_value::<Scope<Value>>(input.clone()).unwrap();
        let initial = resolve_scope(req(), false, &mut workspace, &mut io).unwrap();
        assert_eq!(
            initial,
            json!({"subset":["A","B"],"roots":["A"],"wanted":["A","B"],"selected":{"A":"A.lean","B":"B.lean"}})
        );
        assert!(io.project.is_none() && workspace.calls.is_empty());
        let error = resolve_scope(req(), true, &mut workspace, &mut io).unwrap_err();
        assert_eq!(error.to_string(), "workspace first");
        assert_eq!(workspace.calls, [["--targets", "A B"]]);
        assert!(io.project.is_none() && workspace.warnings.is_empty());
        input["targets"]["B"]["deps"] = json!(["A"]);
        let error = resolve_scope(
            serde_json::from_value::<Scope<Value>>(input).unwrap(),
            true,
            &mut workspace,
            &mut io,
        )
        .unwrap_err();
        assert_eq!(error.to_string(), "cycle in compiler dependencies");
        assert_eq!(workspace.calls.len(), 1);
        assert!(io.project.is_none());
    }
    #[cfg(test)]
    #[test]
    fn resolve_scope_projects_expanded_targets_and_returns_only_transitive_extra_support() {
        let mut input = report_scope_fixture();
        input["targets"]["D"]["deps"] = json!(["B", "E"]);
        input["utilities"] = Value::Null;
        let req = || serde_json::from_value::<Scope<Value>>(input.clone()).unwrap();
        let workspace = || {
            workspace_fixture(Ok(
                json!({"scope_inputs":{"A.lean":["C"]},"utilities":{"A.lean":{"claimModule":"D"}}}),
            ))
        };
        let mut io = ReportMock {
            answer: Some(Err("projection error".into())),
            ..Default::default()
        };
        let error = resolve_scope(req(), true, &mut workspace(), &mut io).unwrap_err();
        assert_eq!(error.to_string(), "projection error");
        assert_eq!(
            io.project,
            Some(
                json!({"targets":input["targets"],"selected":{"A":"A.lean","B":"B.lean","C":"C.lean"},
            "utilities":{"A.lean":{"claimModule":"D"}}})
            )
        );
        let output = resolve_scope(req(), true, &mut workspace(), &mut Native).unwrap();
        assert_eq!(output["subset"], json!(["A", "B"]));
        assert_eq!(output["roots"], json!(["A"]));
        assert_eq!(output["reported"], input["reported"]);
        assert_eq!(output["utilities"], json!({"A.lean":{"claimModule":"D"}}));
        assert_eq!(output["supporting"], json!(["D", "E"]));
        assert_eq!(output["wanted"], json!(["A", "B", "C"]));
        assert_eq!(output["selected"], io.project.as_ref().unwrap()["selected"]);
        assert_eq!(output["empty_projections"], json!({}));
        assert_eq!(output["targets"]["A"]["compiler_input"], "a");
        assert_eq!(output["targets"]["A"]["report_inputs"], json!(["A", "D"]));
    }
    #[cfg(test)]
    #[test]
    fn resolve_scope_restores_without_utility_inputs_and_preserves_original_targets_without_registration()
     {
        let mut input = report_scope_fixture();
        input["restore_only"] = json!(true);
        input["utilities"] = Value::Null;
        let mut workspace = workspace_fixture(Err("unavailable".into()));
        let req = serde_json::from_value::<Scope<Value>>(input.clone()).unwrap();
        let out = resolve_scope(req, true, &mut workspace, &mut Native).unwrap();
        assert_eq!(
            workspace.warnings,
            ["Report inputs unavailable; restoring matching compiler artifacts: unavailable"]
        );
        assert_eq!(out["utilities"], json!({}));
        assert_eq!(out["selected"], json!({}));
        assert_eq!(out["wanted"], json!(["A", "B"]));
        assert_eq!(
            out["targets"]["A"],
            json!({"deps":["B"],"key":null,"compiler_input":"a","report_inputs":[]})
        );
        input["reported"] = Value::Null;
        let out = scope_input(input.clone()).unwrap();
        assert_eq!(out["targets"], input["targets"]);
        assert!(out.get("reported").is_none() && out.get("utilities").is_none());
    }
    #[cfg(test)]
    fn project_fixture() -> Value {
        let registry = "LeanInformationAudit.TemplateEnrollment";
        let contract = "LeanInformationAuditInterface.Contract.Registration";
        json!({"targets":{"M":{"key":"k","deps":["N"]},"N":{"key":"b","deps":[contract]},
            (contract):{"key":"c","deps":[]},(registry):{"key":"r","deps":[]},
            "A":{"key":"a","deps":[]}},
            "selected":{"A":"A.lean","M":"M.lean"},
            "utilities":{"M.lean":{"claimModule":"A","modulePath":"M.lean"}}})
    }
    #[cfg(test)]
    #[test]
    fn project_reports_preserve_inherited_registration_and_both_original_key_inputs() {
        let registry = "LeanInformationAudit.TemplateEnrollment";
        let input = project_fixture();
        let result = project_reports(input.clone()).unwrap();
        assert_eq!(
            result["targets"]["M"]["report_inputs"],
            json!(["A", registry, "M"])
        );
        assert_eq!(result["targets"]["M"]["deps"], json!(["N"]));
        assert_eq!(result["targets"]["M"]["compiler_input"], "k");
        assert_eq!(result["targets"]["A"]["report_inputs"], json!(["A"]));
        assert_eq!(result["targets"].as_object().unwrap().len(), 2);
        assert_eq!(result["empty_projections"]["M"]["deps"], json!(["A", "M"]));
        let digest = |keys: Value| {
            let expected = json!([
                "report-v1",
                "M",
                "stratalint-raw-lean-report-v4",
                input["utilities"]["M.lean"],
                keys
            ]);
            format!("{:x}", Sha256::digest(expected.to_string()))
        };
        assert_eq!(
            result["targets"]["M"]["key"],
            digest(json!([["A", "a"], [registry, "r"], ["M", "k"]]))
        );
        assert_eq!(
            result["empty_projections"]["M"]["key"],
            digest(json!([["A", "a"], ["M", "k"]]))
        );
    }
    #[cfg(test)]
    #[test]
    fn project_reports_deduplicate_self_claims_and_skip_alternative_for_bound_registry() {
        let registry = "LeanInformationAudit.TemplateEnrollment";
        let catalog = "LeanInformationAuditInterface.Contract.Catalog";
        let mut input = project_fixture();
        input["targets"][catalog] = json!({"key":"catalog","deps":[]});
        input["targets"]["N"]["deps"] = json!(["A", catalog, "A"]);
        input["utilities"]["M.lean"]["claimModule"] = json!("M");
        let same = project_reports(input.clone()).unwrap();
        assert_eq!(
            same["targets"]["M"]["report_inputs"],
            json!([registry, "M"])
        );
        assert_eq!(same["empty_projections"]["M"]["deps"], json!(["M"]));
        input["utilities"]["M.lean"]["claimModule"] = json!(registry);
        let direct = project_reports(input.clone()).unwrap();
        assert_eq!(direct["empty_projections"], json!({}));
        assert_eq!(
            direct["targets"]["M"]["report_inputs"],
            json!([registry, "M"])
        );
        input["targets"]["N"]["deps"] = json!(["A"]);
        input["utilities"]["M.lean"] = Value::Null;
        let plain = project_reports(input).unwrap();
        assert_eq!(plain["empty_projections"], json!({}));
        assert_eq!(plain["targets"]["M"]["report_inputs"], json!(["M"]));
    }
    #[cfg(test)]
    #[test]
    fn project_reports_check_objects_then_graph_then_target_path_and_claim() {
        let error = |v: &Value| project_reports(v.clone()).unwrap_err().to_string();
        let mut bad = json!({});
        assert_eq!(error(&bad), "missing compiler targets");
        bad["targets"] = json!({"M":{"deps":42}});
        assert_eq!(error(&bad), "missing utilities");
        bad["utilities"] = json!({});
        assert_eq!(error(&bad), "missing selection");
        bad["selected"] = json!({"Unknown":false});
        assert_eq!(
            error(&bad),
            serde_json::from_value::<Vec<String>>(json!(42))
                .unwrap_err()
                .to_string()
        );
        let mut input = project_fixture();
        input["selected"] = bad["selected"].take();
        input["targets"]["N"]["deps"] = json!(["M"]);
        assert_eq!(error(&input), "cycle in compiler dependencies");
        input["targets"]["N"]["deps"] = json!(["missing"]);
        assert_eq!(error(&input), "missing dependency: missing");
        input["targets"]["N"]["deps"] = json!([]);
        assert_eq!(error(&input), "unknown report target");
        input["selected"] = json!({"M":false});
        assert_eq!(error(&input), "invalid report path");
        input["selected"] = json!({"M":"M.lean"});
        input["utilities"]["M.lean"]["claimModule"] = Value::Null;
        assert_eq!(error(&input), "missing claim module");
    }
    #[cfg(test)]
    #[test]
    fn project_reports_check_alternate_key_before_registry_and_stop_in_dependency_order() {
        let registry = "LeanInformationAudit.TemplateEnrollment";
        let mut v = project_fixture();
        let error = |v: &Value| project_reports(v.clone()).unwrap_err().to_string();
        v["selected"] = json!({"M":"M.lean"});
        v["targets"].as_object_mut().unwrap().remove(registry);
        v["targets"]["M"]["key"] = Value::Null;
        assert_eq!(error(&v), "missing compiler key");
        v["utilities"]["M.lean"]["claimModule"] = json!("missing");
        assert_eq!(error(&v), "missing compiler key");
        v["utilities"]["M.lean"]["claimModule"] = json!("Absent");
        assert_eq!(error(&v), "unknown report dependency Absent");
        v["targets"]["M"]["key"] = json!("k");
        v["utilities"]["M.lean"]["claimModule"] = json!("missing");
        assert_eq!(error(&v), "unknown report dependency missing");
        v["utilities"]["M.lean"]["claimModule"] = json!("A");
        assert_eq!(error(&v), format!("unknown report dependency {registry}"));
    }
}
