//! Admit the source and optional prior layout before creating a PR preparation.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    current_work && packages && build && (!sharded || fixed_anchor)
)))]
pub fn material_ready(
    current_work: bool,
    packages: bool,
    build: bool,
    sharded: bool,
    fixed_anchor: bool,
) -> bool {
    current_work && packages && build && (!sharded || fixed_anchor)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (!supplied || matching_target)))]
pub fn accepts_layout(supplied: bool, matching_target: bool) -> bool {
    !supplied || matching_target
}

// The archive codec is an external process. Its source is a registered build input.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 24dacbfa65a02ec8d48548905a332b7b3fbf555324a293331a415c0ef319cd0b Embed the registered Python archive observer as the native child program. Its I/O and archive behavior are outside this Rust proof.
fn observer() -> &'static str {
    include_str!("preparation_pack.py")
}

pub mod runtime {
    #[cfg(not(verus_keep_ghost))]
    use super::observer;
    use super::{accepts_layout, material_ready};
    use crate::publication_policy::commit_id;
    #[cfg(not(verus_keep_ghost))]
    use crate::{observer_io, pr_preparation};
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::error::Error;
    #[cfg(not(verus_keep_ghost))]
    use std::ffi::{OsStr, OsString};
    #[cfg(not(verus_keep_ghost))]
    use std::io::{BufReader, Write};
    #[cfg(not(verus_keep_ghost))]
    use std::path::Path;
    #[cfg(not(verus_keep_ghost))]
    use std::process::{Command, Stdio};
    #[cfg(not(verus_keep_ghost))]
    use std::{env, fs::OpenOptions};
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

    #[cfg(not(verus_keep_ghost))]
    type Outcome<T> = Result<T, Box<dyn Error>>;

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Record: Sized {
        type Error;
        spec fn is_true(self,key:Seq<char>)->bool;
        fn flag_value(&self,key:&str)->(r:bool) ensures r==self.is_true(key@);
        spec fn field(self,key:Seq<char>)->Self;
        spec fn object(self)->bool;
        fn get_field<'a>(&'a self,key:&str)->(v:&'a Self) ensures *v==self.field(key@);
        fn same(&self,v:&Self)->(b:bool) ensures b==(*self==*v);
        fn is_map(&self)->(b:bool) ensures b==self.object();
        fn duplicate(&self)->(v:Self) ensures v==*self;
        spec fn message(text:Seq<char>)->Self::Error;
        spec fn string(self,key:Seq<char>)->Option<Seq<char>>;
        fn diagnose(text:&str)->(e:Self::Error) ensures e==Self::message(text@);
        fn text_field<'a>(&'a self,key:&str)->(r:Option<&'a str>)
            ensures self.string(key@)==match r {Some(t)=>Some(t@),None=>None};
    }
    trait Peer: Sized {
        type V: Record;
        spec fn received(self)->(Self,Result<Self::V,<Self::V as Record>::Error>);
        fn receive(&mut self)->(r:Result<Self::V,<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).received();
    }
    spec fn observation<P:Peer>(peer:P)->(P,Result<P::V,<P::V as Record>::Error>){
        let (next,received)=peer.received();
        (next,match received {
            Err(e)=>Err(e),
            Ok(value)=>match value.string("error"@) {
                Some(t)=>Err(P::V::message(t)), None=>Ok(value)
            }
        })
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Record: Sized {
        type Error;
        fn flag_value(&self, key: &str) -> bool;
        fn get_field<'a>(&'a self, key: &str) -> &'a Self;
        fn same(&self, v: &Self) -> bool;
        fn is_map(&self) -> bool;
        fn duplicate(&self) -> Self;
        fn diagnose(text: &str) -> Self::Error;
        fn text_field<'a>(&'a self, key: &str) -> Option<&'a str>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Record for Value {
        type Error = Box<dyn Error>;
        // verus-boundary 9ee5f93a6c73e512f5b25d1511fd5b507414871ef2d5008a1785a6f87f1e1d7d Borrow a property through the native JSON index, including the null result for a missing key.
        fn get_field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary 7f9c6e4c870424036ef8714f6aeed161d28ca9d412db55cdfa6550775ebc95ca Use serde_json value equality, including null and non-string values.
        fn same(&self, v: &Self) -> bool {
            self == v
        }
        // verus-boundary 8d105992168a0fe485b068a480c3610654b3f7ed2b6f827d1fb8606b7e241432 Read the object variant tag of the JSON value.
        fn is_map(&self) -> bool {
            self.is_object()
        }
        // verus-boundary d0167c310d430f32986591b9849e784e4634f359e15b84d27477622326c9cf9d Clone the complete JSON value via its native implementation.
        fn duplicate(&self) -> Self {
            self.clone()
        }
        // verus-boundary ea3a3090567874f61742bf5ba873241b77e1228acdb4dee1f2a66be229ed4d56 Project a JSON property through the native serde_json Boolean comparison, with no string or numeric coercion.
        fn flag_value(&self, key: &str) -> bool {
            self[key] == true
        }
        // verus-boundary 704b58eef0490d426e4c2a5103385e3ea28fbc7171c2e6dbef2627cb11cf1e3c Box the supplied UTF-8 diagnostic with no added prefix.
        fn diagnose(text: &str) -> Self::Error {
            text.into()
        }
        // verus-boundary 449fce8aa12bb33679455033e8dcd2db7bd07569c1050ac30c45122a6da67486 Borrow a string property from serde_json, preserving null and other types as absent.
        fn text_field<'a>(&'a self, key: &str) -> Option<&'a str> {
            self[key].as_str()
        }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Peer {
        type V: Record;
        fn receive(&mut self) -> Result<Self::V, <Self::V as Record>::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl<R: std::io::BufRead> Peer for R {
        type V = Value;
        // verus-boundary 4f365ad45d11986758d81bf61001cb6d736b281ce709de4737f81eebee056cda Forward the original buffered reader to observer_io::receive, which handles log lines and flushes.
        fn receive(&mut self) -> Outcome<Value> {
            observer_io::receive(self)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(stream),r)==observation(*old(stream)),
    ))]
    fn observed<P: Peer>(stream: &mut P) -> Result<P::V, <P::V as Record>::Error> {
        let value = stream.receive()?;
        match value.text_field("error") {
            Some(error) => Err(P::V::diagnose(error)),
            None => Ok(value),
        }
    }

    const USAGE: &str =
        "expected pack-preparation ROOT DIRECTORY [--anchor SHA [--previous-index FILE]]";
    struct Arguments<'a, A> {
        root: &'a A,
        directory: &'a A,
        anchor: Option<&'a A>,
        previous: Option<&'a A>,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Argument{
        spec fn unicode(&self)->Option<&str>;
        fn text(&self)->(out:Option<&str>) ensures out==self.unicode();
    }
    spec fn is_flag<A:Argument>(a:&A,name:&str)->bool{
        a.unicode() matches Some(t) && t@==name@
    }
    spec fn parsed<A:Argument>(args:&[A])->Result<Arguments<'_,A>,&'static str>{
        if args.len()==2 || ((args.len()==4 || (args.len()==6&&is_flag(&args[4],"--previous-index"))) && is_flag(&args[2],"--anchor")){
            Ok(Arguments{root:&args[0],directory:&args[1],
                anchor:if args.len()>2{Some(&args[3])}else{None},
                previous:if args.len()==6{Some(&args[5])}else{None}})
        }else{Err(USAGE)}
    }
    spec fn valid_anchor<A:Argument>(id:Option<&A>)->bool{
        id matches Some(s) && s.unicode() matches Some(text) && {
            let bytes=text.spec_bytes();
            bytes.len()==40 && forall|j:int|0<=j<bytes.len()==>
                (48<=#[trigger] bytes[j]<=57 || 97<=bytes[j]<=102)
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Argument {
        fn text(&self) -> Option<&str>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Argument for OsString {
        // verus-boundary 57baf38bd5d796a06f299e9d5237f6d1d608acf2a3e4466d40a81a92c7940033 Borrow the UTF-8 view of the original native argument or None for non-Unicode input.
        fn text(&self) -> Option<&str> {
            self.to_str()
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==is_flag(a,name),))]
    fn flag<A: Argument>(a: &A, name: &str) -> bool {
        match a.text() {
            Some(t) => t == name,
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==parsed(args),))]
    fn arguments<A: Argument>(args: &[A]) -> Result<Arguments<'_, A>, &'static str> {
        let n = args.len();
        if n != 2 && n != 4 && n != 6 {
            return Err(USAGE);
        }
        if n >= 4 && !flag(&args[2], "--anchor") {
            return Err(USAGE);
        }
        if n == 6 && !flag(&args[4], "--previous-index") {
            return Err(USAGE);
        }
        Ok(Arguments {
            root: &args[0],
            directory: &args[1],
            anchor: if n >= 4 { Some(&args[3]) } else { None },
            previous: if n == 6 { Some(&args[5]) } else { None },
        })
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_anchor(id),))]
    fn fixed<A: Argument>(id: Option<&A>) -> bool {
        if let Some(arg) = id {
            if let Some(text) = arg.text() {
                return commit_id(text.as_bytes());
            }
        }
        false
    }

    const NO_WORK: &str = "preparation has no current build-work fact";
    const NO_DIRECTORIES: &str = "preparation native directories are unavailable";
    const BAD_ANCHOR: &str = "sharded preparation requires a fixed dev history anchor";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn admissible<V:Record>(facts:V,sharded:bool,fixed:bool)->Result<(),V::Error>{
        if !facts.is_true("current_work"@) {Err(V::message(NO_WORK@))}
        else if !(facts.is_true("packages"@)&&facts.is_true("build"@)){Err(V::message(NO_DIRECTORIES@))}
        else if sharded&&!fixed {Err(V::message(BAD_ANCHOR@))}
        else {Ok(())}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==admissible(*facts,sharded,fixed),))]
    fn check_facts<V: Record>(facts: &V, sharded: bool, fixed: bool) -> Result<(), V::Error> {
        let work = facts.flag_value("current_work");
        let packages = facts.flag_value("packages");
        let build = facts.flag_value("build");
        if material_ready(work, packages, build, sharded, fixed) {
            return Ok(());
        }
        Err(V::diagnose(if !work {
            NO_WORK
        } else if !packages || !build {
            NO_DIRECTORIES
        } else {
            BAD_ANCHOR
        }))
    }

    const WRONG_TARGET: &str = "preparation base index belongs to a different target";
    const NO_MATERIAL: &str = "missing material receipt";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn layout_result<V:Record>(layout:V,context:V,supplied:bool)->Result<(),V::Error>{
        if supplied && layout.field("owner_ref"@)!=context.field("source"@).field("target_ref"@){
            Err(V::message(WRONG_TARGET@))
        }else{Ok(())}
    }
    spec fn material_result<V:Record>(done:V)->Result<V,V::Error>{
        let value=done.field("material"@);
        if value.object(){Ok(value)}else{Err(V::message(NO_MATERIAL@))}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==layout_result(*layout,*context,supplied),))]
    fn check_layout<V: Record>(layout: &V, context: &V, supplied: bool) -> Result<(), V::Error> {
        let owner = layout.get_field("owner_ref");
        let target = context.get_field("source").get_field("target_ref");
        if accepts_layout(supplied, owner.same(target)) {
            Ok(())
        } else {
            Err(V::diagnose(WRONG_TARGET))
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==material_result(*done),))]
    fn receipt<V: Record>(done: &V) -> Result<V, V::Error> {
        let material = done.get_field("material");
        if material.is_map() {
            Ok(material.duplicate())
        } else {
            Err(V::diagnose(NO_MATERIAL))
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString]) -> Outcome<()> {
        let Arguments {
            root,
            directory,
            anchor,
            previous,
        } = arguments(args)?;
        let root = Path::new(root).canonicalize()?;
        let context = pr_preparation::runtime::context(&root, OsStr::new("pack"))?;
        let fixed = fixed(anchor);
        let mut command = Command::new("python3");
        command
            .args(["-I", "-B", "-c", observer()])
            .arg(env::current_exe()?)
            .arg(&root)
            .arg(directory);
        if let Some(id) = anchor {
            command.arg(id);
        }
        if let Some(file) = previous {
            command.arg(file);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        let exchange = (|| -> Outcome<Value> {
            let facts = observed(&mut output)?;
            check_facts(&facts, anchor.is_some(), fixed)?;
            observer_io::send(&mut input, &json!({"context":context}))?;
            let layout = observed(&mut output)?;
            check_layout(&layout, &context, previous.is_some())?;
            observer_io::send(&mut input, &json!({"pack":true}))?;
            let done = observed(&mut output)?;
            receipt(&done)
        })();
        drop(input);
        drop(output);
        let status = child.wait()?;
        let material = exchange?;
        if !status.success() {
            return Err("preparation archive writer failed".into());
        }
        let source = &context["source"];
        let namespace = if anchor.is_some() {
            "lean-pr-preparation-shards-v1"
        } else {
            "lean-pr-preparation"
        };
        let name = format!(
            "{namespace}-{}-{}",
            source["pr"].as_str().unwrap(),
            source["head"].as_str().unwrap()
        );
        let lines = format!(
            "artifact_name={name}\nartifact_path={}\n",
            Path::new(directory).display()
        );
        if let Some(file) = env::var_os("GITHUB_OUTPUT").filter(|v| !v.is_empty()) {
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(file)?
                .write_all(lines.as_bytes())?;
        }
        let mut receipt = material;
        receipt["source"] = source.clone();
        receipt["runtime"] = context["runtime"].clone();
        receipt["status"] = json!("packed");
        print!("{lines}");
        println!("LEAN_PR_CACHE {receipt}");
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn arguments_require_an_anchor_before_any_previous_index_and_keep_both_paths() {
            let args = [
                "root",
                "out dir",
                "--anchor",
                "anything",
                "--previous-index",
                "",
            ]
            .map(OsString::from);
            for len in 0..=6 {
                let parsed = arguments(&args[..len]);
                if [2, 4, 6].contains(&len) {
                    let a = parsed.unwrap();
                    assert_eq!(a.root, "root");
                    assert_eq!(a.directory, "out dir");
                    assert_eq!(a.anchor, if len >= 4 { Some(&args[3]) } else { None });
                    assert_eq!(a.previous, if len == 6 { Some(&args[5]) } else { None });
                } else {
                    assert_eq!(parsed.err(), Some(USAGE));
                }
            }
            let mut extra = args.to_vec();
            extra.push("other".into());
            assert_eq!(arguments(&extra).err(), Some(USAGE));
            for i in [2, 4] {
                let mut wrong = args.clone();
                wrong[i] = args[6 - i].clone();
                assert_eq!(
                    arguments(&wrong).err(),
                    Some(
                        "expected pack-preparation ROOT DIRECTORY [--anchor SHA [--previous-index FILE]]"
                    )
                );
            }
        }
        #[test]
        fn fixed_anchor_uses_the_exact_commit_shape_without_rejecting_it_during_parsing() {
            assert!(!fixed::<OsString>(None));
            for (id, ok) in [
                ("0".repeat(40), true),
                ("a".repeat(40), true),
                ("A".repeat(40), false),
                ("0".repeat(39), false),
                ("f".repeat(41), false),
                ("é".repeat(20), false),
            ] {
                let args = ["root", "out", "--anchor", &id].map(OsString::from);
                assert_eq!(fixed(arguments(&args).unwrap().anchor), ok);
            }
            #[cfg(unix)]
            {
                use std::os::unix::ffi::OsStringExt;
                let raw = OsString::from_vec(vec![0xff]);
                let mut args = [
                    raw.clone(),
                    raw.clone(),
                    "--anchor".into(),
                    raw.clone(),
                    "--previous-index".into(),
                    raw.clone(),
                ];
                let a = arguments(&args).unwrap();
                assert!(!fixed(a.anchor));
                assert_eq!(a.previous, Some(&raw));
                args[2] = raw;
                assert_eq!(arguments(&args).err(), Some(USAGE));
            }
        }
        #[test]
        fn observed_keeps_the_first_text_error_and_consumes_only_one_reply() {
            let mut bytes =
                &b"{\"error\":\"bad index\\n\",\"material\":{}}\n{\"error\":\"\"}\n2\n"[..];
            assert_eq!(observed(&mut bytes).unwrap_err().to_string(), "bad index\n");
            assert_eq!(observed(&mut bytes).unwrap_err().to_string(), "");
            assert_eq!(observed(&mut bytes).unwrap(), json!(2));
        }
        #[test]
        fn observed_keeps_non_text_errors_as_data_and_preserves_decode_and_eof_failures() {
            let mut bytes = &b"{\"log\":{},\"error\":false}\nnull\n{bad}\n"[..];
            assert_eq!(
                observed(&mut bytes).unwrap(),
                json!({"log":{},"error":false})
            );
            assert_eq!(observed(&mut bytes).unwrap(), Value::Null);
            assert!(
                observed(&mut bytes)
                    .unwrap_err()
                    .downcast_ref::<serde_json::Error>()
                    .is_some()
            );
            assert_eq!(
                observed(&mut bytes).unwrap_err().to_string(),
                "cache observation stream closed"
            );
        }
        #[test]
        fn facts_require_three_true_booleans_before_the_sharded_anchor() {
            for mask in 0..32 {
                let [w, p, b, s, a] = [1, 2, 4, 8, 16].map(|bit| mask & bit != 0);
                let facts = json!({"current_work":w,"packages":p,"build":b});
                let result = check_facts(&facts, s, a).map_err(|e| e.to_string());
                let expected = if !w {
                    Err("preparation has no current build-work fact")
                } else if !(b && p) {
                    Err("preparation native directories are unavailable")
                } else if s && !a {
                    Err("sharded preparation requires a fixed dev history anchor")
                } else {
                    Ok(())
                };
                assert_eq!(
                    result.as_ref().map(|_| ()).map_err(String::as_str),
                    expected,
                    "mask {mask}"
                );
            }
        }
        #[test]
        fn facts_do_not_coerce_strings_numbers_or_missing_directories() {
            assert_eq!(
                check_facts(&json!({"current_work":"true"}), true, false)
                    .unwrap_err()
                    .to_string(),
                NO_WORK
            );
            for bad in [
                json!({"current_work":true,"build":true}),
                json!({"current_work":true,"build":1,"packages":true}),
                json!({"current_work":true,"build":true,"packages":null}),
            ] {
                assert_eq!(
                    check_facts(&bad, true, false).unwrap_err().to_string(),
                    NO_DIRECTORIES
                );
            }
        }
        #[test]
        fn previous_index_requires_the_exact_source_target_only_when_supplied() {
            let context = json!({"target_ref":"main","source":{"target_ref":"dev"}});
            assert!(check_layout(&json!({"owner_ref":"dev"}), &context, true).is_ok());
            for layout in [
                json!({"owner_ref":"main"}),
                json!({"owner_ref":"Dev"}),
                json!({"owner_ref":["dev"]}),
                json!({}),
            ] {
                assert!(check_layout(&layout, &context, false).is_ok());
                assert_eq!(
                    check_layout(&layout, &context, true)
                        .unwrap_err()
                        .to_string(),
                    "preparation base index belongs to a different target"
                );
            }
        }
        #[test]
        fn layout_compares_json_values_including_null_without_coercion() {
            for key in [Value::Null, json!(1), json!({"a":true})] {
                let context = json!({"source":{"target_ref":key}});
                assert!(check_layout(&json!({"owner_ref":key}), &context, true).is_ok());
                assert!(
                    check_layout(&json!({"owner_ref":key.to_string()}), &context, true).is_err()
                );
            }
            assert!(check_layout(&json!({}), &json!({"source":null}), true).is_ok());
        }
        #[test]
        fn receipt_requires_an_object_and_returns_only_the_material_field() {
            for v in [json!({}), json!({"extra":[1,2],"status":false})] {
                assert_eq!(receipt(&json!({"material":v,"other":42})).unwrap(), v);
            }
            for reply in [
                json!(false),
                json!({}),
                json!({"material":null}),
                json!({"material":[]}),
                json!({"material":"{}"}),
            ] {
                assert_eq!(
                    receipt(&reply).unwrap_err().to_string(),
                    "missing material receipt"
                );
            }
        }
    }
}
