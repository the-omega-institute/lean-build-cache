//! Historical generation keys use the entire lock set and retain Lake requirements.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (owner@ == registered@ && !duplicate)
))]
fn package(owner: &[u8], registered: &[u8], duplicate: bool) -> bool {
    !duplicate && equal_bytes(owner, registered)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == derived && distinct)
))]
fn complete(expected: usize, derived: usize, distinct: bool) -> bool {
    expected == derived && distinct
}

type Env = (String, Vec<String>, String);
type Read<V, T> = Result<T, <V as Codec>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Codec:Sized{
    type Fault;
    spec fn failure(msg:Text)->Self::Fault;
    fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::failure(msg@);
    spec fn slash(s:Text)->Option<(Text,Text)>;
    fn split(s:&str)->(out:Option<(&str,&str)>) ensures Self::slash(s@)==match out{Some((l,r))=>Some((l@,r@)),None=>None};
    spec fn execution(tool:Text,hosts:Seq<Text>,sep:Text,elan:Text)->Self;
    fn profile(tool:&str,hosts:&[&str],sep:&str,elan:&str)->(v:Self)
        ensures v==Self::execution(tool@,hosts.deep_view(),sep@,elan@);
    spec fn digest(&self)->Read<Self,String>;
    fn hash(&self)->(out:Read<Self,String>) ensures out==self.digest();
}
trait Inputs<V:Codec>:Sized{
    spec fn authorized(self)->(Self,Read<V,()>);
    fn require(&mut self)->(out:Read<V,()>) ensures (*final(self),out)==old(self).authorized();
    spec fn observed(self)->(Self,Read<V,Env>);
    fn environment(&mut self)->(out:Read<V,Env>) ensures (*final(self),out)==old(self).observed();
}
spec fn platforms<V:Codec>(xs:Seq<String>,hosts:Seq<Text>)->Read<V,Seq<Text>>
    decreases xs.len()
{
    if xs.len()==0{Ok(hosts)}
    else{match V::slash(xs[0]@){
        None=>Err(V::failure("missing host"@)),
        Some((_,host))=>platforms::<V>(xs.drop_first(),hosts.push(host)),
    }}
}
spec fn binding<V:Codec,S:Inputs<V>>(s:S)->(S,Read<V,String>){
    let (s,r)=s.authorized();
    match r{
        Err(e)=>(s,Err(e)),
        Ok(())=>{
            let (s,r)=s.observed();
            (s,match r{
                Err(e)=>Err(e),
                Ok((tool,xs,elan))=>match platforms::<V>(xs@,Seq::empty()){
                    Err(e)=>Err(e),
                    Ok(hosts)=>V::execution(tool@,hosts,"+"@,elan@).digest(),
                }
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Codec: Sized {
    type Fault;
    fn error(msg: &'static str) -> Self::Fault;
    fn split(s: &str) -> Option<(&str, &str)>;
    fn profile(tool: &str, hosts: &[&str], sep: &str, elan: &str) -> Self;
    fn hash(&self) -> Read<Self, String>;
}
#[cfg(not(verus_keep_ghost))]
trait Inputs<V: Codec>: Sized {
    fn require(&mut self) -> Read<V, ()>;
    fn environment(&mut self) -> Read<V, Env>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    platforms::<V>(xs@,Seq::empty())==match out{Err(e)=>Err(e),Ok(v)=>Ok(v.deep_view())},
))]
fn hosts<V: Codec>(xs: &[String]) -> Read<V, Vec<&str>> {
    let mut parts = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(parts.deep_view()==Seq::<Text>::empty());assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(), platforms::<V>(xs@,Seq::empty())==platforms::<V>(xs@.skip(i as int),parts.deep_view()),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        let Some((_, host)) = V::split(xs[i].as_str()) else {
            return Err(V::error("missing host"));
        };
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(parts.deep_view()));
        parts.push(host);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(parts.deep_view(),prior@.push(host@));assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        i += 1;
    }
    Ok(parts)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==binding::<V,S>(*old(s))))]
fn execution<V: Codec, S: Inputs<V>>(s: &mut S) -> Read<V, String> {
    s.require()?;
    let (tool, xs, elan) = s.environment()?;
    let platforms = hosts::<V>(&xs)?;
    V::profile(tool.as_str(), &platforms, "+", elan.as_str()).hash()
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::{current_environment, dependency_order, file_sha};
    use crate::source_graph::runtime::{INSPECTOR, REG, graph};
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, ffi::OsString, fs, path::Path, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Configs = BTreeMap<String, Value>;

    struct Native;
    impl Inputs<Value> for Native {
        // verus-boundary 4a3d3163e5e24e6a97ee5385f65b9cd9b6c391fd1ad19fc5e96325d135cb622d Forward to the existing report execution requirement with the original error.
        fn require(&mut self) -> Result<()> {
            crate::report_selection::runtime::require_execution()
        }
        // verus-boundary d4136b3385ce73f3dbbd5c2006852025a13a0959c7ec704388a355f5e0f134c6 Forward the original host toolchain, partitions and elan setting from current_environment.
        fn environment(&mut self) -> Result<Env> {
            current_environment()
        }
    }
    impl Codec for Value {
        type Fault = Box<dyn std::error::Error>;
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Convert the original static diagnostic into the CLI error type.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary d43bde0f02fd288f2707da55b4898fb31584c79c0cefc8803c32ada3f0236452 Borrow the two slices returned by the standard library at the first slash.
        fn split(s: &str) -> Option<(&str, &str)> {
            s.split_once('/')
        }
        // verus-boundary 4e85a891426bc7a44e455a58cafaf6bcfab3fcf10b716db2e469ad1d9019b80e Serialize the original tool and environment fields with the joined host names for the execution fingerprint.
        fn profile(tool: &str, hosts: &[&str], sep: &str, elan: &str) -> Self {
            json!({"toolchain":tool,"tools":["lake","lean"],"platform":hosts.join(sep),
        "environment":{"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","LEAN_OPTS":"","ELAN_TOOLCHAIN":elan}})
        }
        // verus-boundary 84749c5d1e7ce24c07dd83a2de657fa113a6ad66375e534ac6d910a98feeda2b Forward the exact serialized input to the existing historical fingerprint codec.
        fn hash(&self) -> Result<String> {
            fingerprint(self)
        }
    }

    fn packages(interface: &Path) -> Result<(String, Configs)> {
        let execution = execution::<Value, _>(&mut Native)?;
        let mut pins = Configs::new();
        let mut configs = Configs::new();
        for (path, owner) in [
            (Path::new("."), "trureturing"),
            (Path::new("Reg"), "reg"),
            (Path::new(INSPECTOR), "leanInspector"),
            (Path::new(REG), "regInspector"),
            (interface, "leanInspectorInterface"),
        ] {
            let lock = path.join("lake-manifest.json");
            if lock.is_file() {
                pins.insert(
                    path.to_str().ok_or("invalid manifest path")?.to_owned(),
                    serde_json::from_slice(&fs::read(lock)?)?,
                );
            }
            let dsl = path.join("lakefile.lean");
            let config = if dsl.try_exists()? {
                json!({"lakefile.lean":file_sha(&dsl)?})
            } else {
                let data: toml::Value =
                    toml::from_str(&fs::read_to_string(path.join("lakefile.toml"))?)?;
                let value = serde_json::to_value(data)?;
                let name = value["name"].as_str().ok_or("missing package name")?;
                if !package(
                    owner.as_bytes(),
                    name.as_bytes(),
                    configs.contains_key(name),
                ) {
                    return Err(format!("unexpected package registration {name}").into());
                }
                value
            };
            configs.insert(owner.to_owned(), config);
        }
        Ok((
            fingerprint(&json!(["lean-olean-v1", execution, pins]))?,
            configs,
        ))
    }

    pub(crate) fn derive(data: &Value, interface: &Path) -> Result<Value> {
        let graph: BTreeMap<String, Vec<String>> = serde_json::from_value(data["graph"].clone())?;
        let (domain, configs) = packages(interface)?;
        let mut targets: BTreeMap<&str, Value> = BTreeMap::new();
        for name in dependency_order(&graph)? {
            let row = &data["modules"][name];
            let owner = row["package"].as_str().ok_or("missing module owner")?;
            let source = row["source"].as_str().ok_or("missing source")?;
            let config = configs.get(owner).ok_or("unknown module owner")?;
            let (mut settings, _) = crate::module_settings::project(config, name)?;
            if let Some(require) = config.get("require") {
                settings["require"] = require.clone();
            }
            let deps = &graph[name];
            let keys: Vec<_> = deps
                .iter()
                .filter_map(|d| targets.get(d.as_str()).map(|t| (d, &t["key"])))
                .collect();
            if !complete(deps.len(), keys.len(), deps.windows(2).all(|p| p[0] < p[1])) {
                return Err("incomplete or unordered legacy prerequisites".into());
            }
            let key = fingerprint(&json!([
                domain,
                owner,
                source,
                row["build"],
                fingerprint(&settings)?,
                file_sha(Path::new(source))?,
                keys
            ]))?;
            targets.insert(name, json!({"key":key,"deps":deps}));
        }
        Ok(json!({"domain":domain,"targets":targets}))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match graph(args).and_then(|(data, interface)| derive(&data, &interface)) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("legacy checkpoint keys: {error}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[derive(Default)]
        struct Mock {
            reads: Vec<String>,
            fault: &'static str,
            parts: Vec<String>,
        }
        impl Mock {
            fn record(&mut self, key: &str) -> Result<()> {
                self.reads.push(key.into());
                if self.fault == key {
                    return Err(format!("failed {key}").into());
                }
                Ok(())
            }
        }
        impl Inputs<Value> for Mock {
            fn require(&mut self) -> Result<()> {
                self.record("authorize")
            }
            fn environment(&mut self) -> Result<Env> {
                self.record("environment")?;
                Ok(("tool".into(), self.parts.clone(), "elan".into()))
            }
        }
        #[test]
        fn execution_stops_on_registration_environment_and_missing_host() {
            for (fault, expected, reads) in [
                ("authorize", "failed authorize", &["authorize"][..]),
                (
                    "environment",
                    "failed environment",
                    &["authorize", "environment"][..],
                ),
                ("", "missing host", &["authorize", "environment"][..]),
            ] {
                let mut io = Mock {
                    fault,
                    parts: vec!["ok/a".into(), "unpartitioned".into(), "next/b".into()],
                    ..Mock::default()
                };
                assert_eq!(
                    execution::<Value, _>(&mut io).unwrap_err().to_string(),
                    expected
                );
                assert_eq!(io.reads, reads);
            }
        }
        #[test]
        fn execution_preserves_host_order_repetition_and_first_slash() {
            let mut io = Mock {
                parts: ["t/a/b", "/z", "other/z", "end/"].map(String::from).into(),
                ..Mock::default()
            };
            let value = execution::<Value, _>(&mut io).unwrap();
            let expected = json!({"toolchain":"tool","tools":["lake","lean"],"platform":"a/b+z+z+",
            "environment":{"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","LEAN_OPTS":"","ELAN_TOOLCHAIN":"elan"}});
            assert_eq!(value, fingerprint(&expected).unwrap());
            assert_eq!(io.reads, ["authorize", "environment"]);
            assert!(hosts::<Value>(&[]).unwrap().is_empty());
        }
    }
}
