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
        spec fn replaced(self,key:Seq<char>,v:Self)->Self;
        spec fn marked(self,key:Seq<char>,text:Seq<char>)->Self;
        fn put(&mut self,key:&str,v:&Self) ensures *final(self)==old(self).replaced(key@,*v);
        fn set_text(&mut self,key:&str,text:&str) ensures *final(self)==old(self).marked(key@,text@);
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
        fn put(&mut self, key: &str, v: &Self);
        fn set_text(&mut self, key: &str, text: &str);
        fn diagnose(text: &str) -> Self::Error;
        fn text_field<'a>(&'a self, key: &str) -> Option<&'a str>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Record for Value {
        type Error = Box<dyn Error>;
        // verus-boundary 375d7a659da54d4a0655714047dbea06b0e5c64b611dc67c79601f631b93f0e6 Clone the supplied JSON property into the material object at the caller-selected key.
        fn put(&mut self, key: &str, v: &Self) {
            self[key] = v.clone();
        }
        // verus-boundary 5fc9ad58b22802077e15432f2ebb09c904bdacbf7814361293e08d35f99c42f0 Encode the supplied string and overwrite the specified property on the material object.
        fn set_text(&mut self, key: &str, text: &str) {
            self[key] = json!(text);
        }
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

    struct Pipes<W, R> {
        input: W,
        output: R,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Channel: Peer {
        spec fn sent_record(self,key:Seq<char>,value:Self::V)->(Self,Result<(),<Self::V as Record>::Error>);
        spec fn sent_flag(self,key:Seq<char>,value:bool)->(Self,Result<(),<Self::V as Record>::Error>);
        fn send_record(&mut self,key:&str,value:&Self::V)->(r:Result<(),<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).sent_record(key@,*value);
        fn send_flag(&mut self,key:&str,value:bool)->(r:Result<(),<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).sent_flag(key@,value);
    }

    spec fn packed<P:Channel>(p:P)->(P,Result<P::V,<P::V as Record>::Error>){
        match p.sent_flag("pack"@,true){
            (w,Err(e))=>(w,Err(e)),
            (w,Ok(()))=>match observation(w){
                (r,Err(e))=>(r,Err(e)),
                (r,Ok(done))=>(r,material_result(done)),
            }
        }
    }
    spec fn authorize<P:Channel>(p:P,context:P::V,previous:bool)->(P,Result<P::V,<P::V as Record>::Error>){
        match p.sent_record("context"@,context){
            (w,Err(e))=>(w,Err(e)),
            (w,Ok(()))=>match observation(w){
                (r,Err(e))=>(r,Err(e)),
                (r,Ok(layout))=>match layout_result(layout,context,previous){
                    Err(e)=>(r,Err(e)),
                    Ok(())=>packed(r),
                }
            }
        }
    }
    spec fn exchanged<P:Channel>(p:P,context:P::V,sharded:bool,fixed:bool,previous:bool)
        ->(P,Result<P::V,<P::V as Record>::Error>){
        match observation(p){
            (r,Err(e))=>(r,Err(e)),
            (r,Ok(facts))=>match admissible(facts,sharded,fixed){
                Err(e)=>(r,Err(e)),
                Ok(())=>authorize(r,context,previous),
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Channel: Peer {
        fn send_record(
            &mut self,
            key: &str,
            value: &Self::V,
        ) -> Result<(), <Self::V as Record>::Error>;
        fn send_flag(&mut self, key: &str, value: bool) -> Result<(), <Self::V as Record>::Error>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl<W, R: std::io::BufRead> Peer for Pipes<W, R> {
        type V = Value;
        // verus-boundary 324e40dd0a8827da4cb8df5726dff13690c87a752f9b48abbc9e587e1a22868d Pass through the child output buffer to the observation reader.
        fn receive(&mut self) -> Outcome<Value> {
            self.output.receive()
        }
    }
    #[cfg(not(verus_keep_ghost))]
    impl<W: Write, R: std::io::BufRead> Channel for Pipes<W, R> {
        // verus-boundary 04071d44006ba16f9b6a5bdd7e16b6af3241c2c3ca9dc8700fbf5b79491d5056 Serialize the supplied key and JSON value through the existing observer_io::send protocol.
        fn send_record(&mut self, key: &str, value: &Value) -> Outcome<()> {
            observer_io::send(&mut self.input, &json!({(key):value}))
        }
        // verus-boundary a250782c3379877de88a89997150ef34b35ff40f3878a4dab60ae2070deb6bc7 Serialize the supplied key and Boolean through the existing observer_io::send protocol.
        fn send_flag(&mut self, key: &str, value: bool) -> Outcome<()> {
            observer_io::send(&mut self.input, &json!({(key):value}))
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(pipes),r)==exchanged(*old(pipes),*context,sharded,fixed,previous),
    ))]
    fn exchange<P: Channel>(
        pipes: &mut P,
        context: &P::V,
        sharded: bool,
        fixed: bool,
        previous: bool,
    ) -> Result<P::V, <P::V as Record>::Error> {
        let facts = observed(pipes)?;
        check_facts(&facts, sharded, fixed)?;
        pipes.send_record("context", context)?;
        let layout = observed(pipes)?;
        check_layout(&layout, context, previous)?;
        pipes.send_flag("pack", true)?;
        let done = observed(pipes)?;
        receipt(&done)
    }

    const WRITER_FAILED: &str = "preparation archive writer failed";
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Process:Sized {
        type Input;
        type Output;
        type Error;
        spec fn closed_input(self,input:Self::Input)->Self;
        spec fn closed_output(self,output:Self::Output)->Self;
        spec fn waited(self)->(Self,Result<bool,Self::Error>);
        fn close_input(&mut self,input:Self::Input)
            ensures *final(self)==old(self).closed_input(input);
        fn close_output(&mut self,output:Self::Output)
            ensures *final(self)==old(self).closed_output(output);
        fn wait_for_writer(&mut self)->(r:Result<bool,Self::Error>)
            ensures (*final(self),r)==old(self).waited();
    }

    spec fn concluded<C:Process,V:Record<Error=C::Error>>(child:C,pipes:Pipes<C::Input,C::Output>,exchange:Result<V,C::Error>)->(C,Result<V,C::Error>){
        let (done,status)=child.closed_input(pipes.input).closed_output(pipes.output).waited();
        (done,match status{
            Err(e)=>Err(e),
            Ok(success)=>match exchange{
                Err(e)=>Err(e),
                Ok(material)=>if success {Ok(material)} else{Err(V::message(WRITER_FAILED@))},
            }
        })
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Process {
        type Input;
        type Output;
        type Error;
        fn close_input(&mut self, input: Self::Input);
        fn close_output(&mut self, output: Self::Output);
        fn wait_for_writer(&mut self) -> Result<bool, Self::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Process for std::process::Child {
        type Input = std::process::ChildStdin;
        type Output = BufReader<std::process::ChildStdout>;
        type Error = Box<dyn Error>;
        // verus-boundary 2867f007e1f0cf0c5b4ce3af4871c508fae0f3f395d4429b4d9ba130d05c65ba Drop the native child stdin handle.
        fn close_input(&mut self, input: Self::Input) {
            drop(input);
        }
        // verus-boundary 66aeb7244826fabff94ee2b383d2e8b7f5a4301c32e4644b333e44f99df65d2f Drop the buffered child stdout handle.
        fn close_output(&mut self, output: Self::Output) {
            drop(output);
        }
        // verus-boundary 2c51d56cca727ab0e023c24ad90c3945b3952631c4bcf67454e448ce6375f3e1 Wait for the native process and project its exit status or return the original wait error.
        fn wait_for_writer(&mut self) -> Outcome<bool> {
            Ok(self.wait()?.success())
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(child),r)==concluded(*old(child),pipes,exchange),
    ))]
    fn conclude<C: Process, V: Record<Error = C::Error>>(
        child: &mut C,
        pipes: Pipes<C::Input, C::Output>,
        exchange: Result<V, C::Error>,
    ) -> Result<V, C::Error> {
        child.close_input(pipes.input);
        child.close_output(pipes.output);
        let success = child.wait_for_writer()?;
        let material = exchange?;
        if !success {
            return Err(V::diagnose(WRITER_FAILED));
        }
        Ok(material)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        r@ == if sharded {"lean-pr-preparation-shards-v1"@} else {"lean-pr-preparation"@},
    ))]
    fn namespace(sharded: bool) -> &'static str {
        if sharded {
            "lean-pr-preparation-shards-v1"
        } else {
            "lean-pr-preparation"
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn completion<V:Record>(material:V,context:V)->V{
        material.replaced("source"@,context.field("source"@))
                .replaced("runtime"@,context.field("runtime"@))
                .marked("status"@,"packed"@)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==completion(material,*context),))]
    fn completed<V: Record>(material: V, context: &V) -> V {
        let mut record = material;
        record.put("source", context.get_field("source"));
        record.put("runtime", context.get_field("runtime"));
        record.set_text("status", "packed");
        record
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Destination: Sized {
        type V:Record;
        type Path;
        spec fn formatted(namespace:Seq<char>,source:Self::V,directory:Self::Path)->Seq<char>;
        spec fn setting(self,key:Seq<char>)->(Self,Option<Self::Path>);
        spec fn empty(file:Self::Path)->bool;
        spec fn appended(self,file:Self::Path,lines:Seq<char>)->(Self,Result<(),<Self::V as Record>::Error>);
        spec fn printed(self,lines:Seq<char>,prefix:Seq<char>,receipt:Self::V)->Self;
        fn lines(namespace:&str,source:&Self::V,directory:&Self::Path)->(r:String)
            ensures r@==Self::formatted(namespace@,*source,*directory);
        fn location(&mut self,key:&str)->(r:Option<Self::Path>)
            ensures (*final(self),r)==old(self).setting(key@);
        fn is_empty(file:&Self::Path)->(b:bool) ensures b==Self::empty(*file);
        fn append(&mut self,file:&Self::Path,lines:&str)->(r:Result<(),<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).appended(*file,lines@);
        fn print(&mut self,lines:&str,prefix:&str,receipt:&Self::V)
            ensures *final(self)==old(self).printed(lines@,prefix@,*receipt);
    }
    spec fn reported<D:Destination>(out:D,context:D::V,directory:D::Path,sharded:bool,material:D::V)
        ->(D,Result<(),<D::V as Record>::Error>){
        let name=if sharded {"lean-pr-preparation-shards-v1"@} else {"lean-pr-preparation"@};
        let lines=D::formatted(name,context.field("source"@),directory);
        let (next,path)=out.setting("GITHUB_OUTPUT"@);
        let result=match path {
            Some(file)=>if D::empty(file){(next,Ok(()))}else{next.appended(file,lines)},
            None=>(next,Ok(())),
        };
        match result {
            (written,Err(e))=>(written,Err(e)),
            (written,Ok(()))=>(written.printed(lines,"LEAN_PR_CACHE"@,completion(material,context)),Ok(()))
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Destination {
        type V: Record;
        type Path;
        fn lines(namespace: &str, source: &Self::V, directory: &Self::Path) -> String;
        fn location(&mut self, key: &str) -> Option<Self::Path>;
        fn is_empty(file: &Self::Path) -> bool;
        fn append(
            &mut self,
            file: &Self::Path,
            lines: &str,
        ) -> Result<(), <Self::V as Record>::Error>;
        fn print(&mut self, lines: &str, prefix: &str, receipt: &Self::V);
    }
    #[cfg(not(verus_keep_ghost))]
    struct Native;

    #[cfg(not(verus_keep_ghost))]
    impl Destination for Native {
        type V = Value;
        type Path = OsString;
        // verus-boundary 76c21e43731040298f068a5d17f45743c08ae21096cf0f9aa9656a000f16a3f3 Format both original artifact lines using the admitted string PR and head fields and native path display.
        fn lines(namespace: &str, source: &Value, directory: &OsString) -> String {
            let name = format!(
                "{namespace}-{}-{}",
                source["pr"].as_str().unwrap(),
                source["head"].as_str().unwrap()
            );
            format!(
                "artifact_name={name}\nartifact_path={}\n",
                Path::new(directory).display()
            )
        }
        // verus-boundary 133bd5ccd0bba7dd0ed31407b7d662fe01b7aae56b519177a2c6efc55f4bb083 Read the named environment variable as a native path without UTF-8 conversion.
        fn location(&mut self, key: &str) -> Option<OsString> {
            env::var_os(key)
        }
        // verus-boundary 592d5e7c426ebd2f68cc75e2b1dce39343473602a06eb2fef7f7e9ffc8ef0e03 Query the native path string length without trimming it.
        fn is_empty(file: &OsString) -> bool {
            file.is_empty()
        }
        // verus-boundary 6d004c022fdca870d8e1d83a0d009451648ffddf99390ece9bca3b31330ec989 Use the original create-and-append file flags and write all line bytes, preserving open and write errors.
        fn append(&mut self, file: &OsString, lines: &str) -> Outcome<()> {
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(file)?
                .write_all(lines.as_bytes())?;
            Ok(())
        }
        // verus-boundary 79134931ce2b66c5ce681985c0bf8055e00da50fa42c6f9896b1fbf0a7240c43 Use the original stdout macros with the supplied lines, prefix and JSON, including native printing failures.
        fn print(&mut self, lines: &str, prefix: &str, receipt: &Value) {
            print!("{lines}");
            println!("{prefix} {receipt}");
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(out),r)==reported(*old(out),*context,*directory,sharded,material),
    ))]
    fn report<D: Destination>(
        out: &mut D,
        context: &D::V,
        directory: &D::Path,
        sharded: bool,
        material: D::V,
    ) -> Result<(), <D::V as Record>::Error> {
        let lines = D::lines(namespace(sharded), context.get_field("source"), directory);
        if let Some(file) = out.location("GITHUB_OUTPUT") {
            if !D::is_empty(&file) {
                out.append(&file, lines.as_str())?;
            }
        }
        let record = completed(material, context);
        out.print(lines.as_str(), "LEAN_PR_CACHE", &record);
        Ok(())
    }

    struct Writer<C: Process> {
        child: C,
        pipes: Pipes<C::Input, C::Output>,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Launcher:Destination{
        type Child:Process<Error=<Self::V as Record>::Error>;
        spec fn executable(self)->(Self,Result<Self::Path,<Self::V as Record>::Error>);
        spec fn spawned(self,program:Seq<char>,flags:Seq<&str>,args:Seq<&Self::Path>)
            ->(Self,Result<Writer<Self::Child>,<Self::V as Record>::Error>);
        fn current_exe(&mut self)->(r:Result<Self::Path,<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).executable();
        fn spawn(&mut self,program:&str,flags:[&str;3],args:Vec<&Self::Path>)
            ->(r:Result<Writer<Self::Child>,<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).spawned(program@,flags@,args@);
    }
    proof fn flags_are_ordered(flags:[&str;3])
        requires flags[0]=="-I",flags[1]=="-B",flags[2]=="-c",
        ensures flags@==seq!["-I","-B","-c"],
    {
        assert(flags@ =~= seq!["-I","-B","-c"]);
    }
    spec fn started<D:Launcher>(out:D,root:&D::Path,directory:&D::Path,anchor:Option<&D::Path>,previous:Option<&D::Path>)
        ->(D,Result<Writer<D::Child>,<D::V as Record>::Error>){
        match out.executable(){
            (next,Err(e))=>(next,Err(e)),
            (next,Ok(exe))=>{
                let args=Seq::empty().push(&exe).push(root).push(directory);
                let with_id=match anchor{None=>args,Some(id)=>args.push(id)};
                let full=match previous{None=>with_id,Some(path)=>with_id.push(path)};
                next.spawned("python3"@,seq!["-I","-B","-c"],full)
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Launcher: Destination {
        type Child: Process<Error = <Self::V as Record>::Error>;
        fn current_exe(&mut self) -> Result<Self::Path, <Self::V as Record>::Error>;
        fn spawn(
            &mut self,
            program: &str,
            flags: [&str; 3],
            args: Vec<&Self::Path>,
        ) -> Result<Writer<Self::Child>, <Self::V as Record>::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Launcher for Native {
        type Child = std::process::Child;
        // verus-boundary 8317f75959c7d045c45285dba559d9bf54f6e0b46407e2b072a5356d02f50de3 Obtain the current native executable path or propagate the system error.
        fn current_exe(&mut self) -> Outcome<OsString> {
            Ok(env::current_exe()?.into_os_string())
        }
        // verus-boundary 7bc435e38c5d78de44e93d29b2be6f04333dc67ce7f4d8153ed0273d2a97da7d Execute the registered embedded observer with the supplied program, flags and arguments. Successful piped spawn provides both child handles.
        fn spawn(
            &mut self,
            program: &str,
            flags: [&str; 3],
            args: Vec<&OsString>,
        ) -> Outcome<Writer<Self::Child>> {
            let mut child = Command::new(program)
                .args(flags)
                .arg(observer())
                .args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let pipes = Pipes {
                input: child.stdin.take().unwrap(),
                output: BufReader::new(child.stdout.take().unwrap()),
            };
            Ok(Writer { child, pipes })
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(out),r)==started(*old(out),root,directory,anchor,previous),
    ))]
    fn start<D: Launcher>(
        out: &mut D,
        root: &D::Path,
        directory: &D::Path,
        anchor: Option<&D::Path>,
        previous: Option<&D::Path>,
    ) -> Result<Writer<D::Child>, <D::V as Record>::Error> {
        let exe = out.current_exe()?;
        let mut args = Vec::with_capacity(5);
        args.push(&exe);
        args.push(root);
        args.push(directory);
        if let Some(id) = anchor {
            args.push(id);
        }
        if let Some(file) = previous {
            args.push(file);
        }
        let flags = ["-I", "-B", "-c"];
        #[cfg(verus_keep_ghost)]
        proof! {flags_are_ordered(flags);}
        out.spawn("python3", flags, args)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Checkout:Destination{
        spec fn canonical(self,root:Self::Path)->(Self,Result<Self::Path,<Self::V as Record>::Error>);
        spec fn checked(self,path:Self::Path,mode:Seq<char>)->(Self,Result<Self::V,<Self::V as Record>::Error>);
        fn canonicalize(&mut self,root:&Self::Path)->(r:Result<Self::Path,<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).canonical(*root);
        fn context(&mut self,path:&Self::Path,mode:&str)->(r:Result<Self::V,<Self::V as Record>::Error>)
            ensures (*final(self),r)==old(self).checked(*path,mode@);
    }
    spec fn entered<D:Checkout>(out:D,args:&[D::Path])
        ->(D,Result<(Arguments<'_,D::Path>,D::Path,D::V),<D::V as Record>::Error>)
        where D::Path:Argument
    {
        match parsed(args){
            Err(e)=>(out,Err(D::V::message(e@))),
            Ok(options)=>match out.canonical(*options.root){
                (next,Err(e))=>(next,Err(e)),
                (next,Ok(root))=>match next.checked(root,"pack"@){
                    (checked,Err(e))=>(checked,Err(e)),
                    (checked,Ok(context))=>(checked,Ok((options,root,context))),
                }
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Checkout: Destination {
        fn canonicalize(
            &mut self,
            root: &Self::Path,
        ) -> Result<Self::Path, <Self::V as Record>::Error>;
        fn context(
            &mut self,
            path: &Self::Path,
            mode: &str,
        ) -> Result<Self::V, <Self::V as Record>::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Checkout for Native {
        // verus-boundary d711a85432dcfd8e5946f977b3b27412efc2108e9f0a10e8ac0a983449777d6d Resolve the native root path through the filesystem or preserve its original I/O error.
        fn canonicalize(&mut self, root: &OsString) -> Outcome<OsString> {
            Ok(Path::new(root).canonicalize()?.into_os_string())
        }
        // verus-boundary 5f61072555a8914b4c3bd12df5b196c718ad3369623fab66699b89914e7ad836 Forward the native path and mode unchanged to pr_preparation::runtime::context; a successful source contains string pr and head fields.
        fn context(&mut self, path: &OsString, mode: &str) -> Outcome<Value> {
            pr_preparation::runtime::context(Path::new(path), OsStr::new(mode))
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(out),r)==entered(*old(out),args),
    ))]
    fn enter<'a, D: Checkout>(
        out: &mut D,
        args: &'a [D::Path],
    ) -> Result<(Arguments<'a, D::Path>, D::Path, D::V), <D::V as Record>::Error>
    where
        D::Path: Argument,
    {
        let options = match arguments(args) {
            Ok(a) => a,
            Err(e) => return Err(D::V::diagnose(e)),
        };
        let root = out.canonicalize(options.root)?;
        let context = out.context(&root, "pack")?;
        Ok((options, root, context))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn command<D:Checkout+Launcher>(out:D,args:&[D::Path])->(D,Result<(),<D::V as Record>::Error>)
        where D::Path:Argument,
              Pipes<<D::Child as Process>::Input,<D::Child as Process>::Output>:Channel<V=D::V>
    {
        match entered(out,args){
            (next,Err(e))=>(next,Err(e)),
            (next,Ok((options,root,context)))=>match started(next,&root,options.directory,options.anchor,options.previous){
                (launched,Err(e))=>(launched,Err(e)),
                (launched,Ok(writer))=>{
                    let sharded=options.anchor.is_some();
                    let (pipes,result)=exchanged(writer.pipes,context,sharded,valid_anchor(options.anchor),options.previous.is_some());
                    match concluded(writer.child,pipes,result).1{
                        Err(e)=>(launched,Err(e)),
                        Ok(material)=>reported(launched,context,*options.directory,sharded,material),
                    }
                }
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(out),r)==command(*old(out),args),
    ))]
    fn execute<D: Checkout + Launcher>(
        out: &mut D,
        args: &[D::Path],
    ) -> Result<(), <D::V as Record>::Error>
    where
        D::Path: Argument,
        Pipes<<D::Child as Process>::Input, <D::Child as Process>::Output>: Channel<V = D::V>,
    {
        let (
            Arguments {
                directory,
                anchor,
                previous,
                ..
            },
            root,
            context,
        ) = enter(out, args)?;
        let fixed = fixed(anchor);
        let Writer {
            mut child,
            mut pipes,
        } = start(out, &root, directory, anchor, previous)?;
        let exchange = exchange(
            &mut pipes,
            &context,
            anchor.is_some(),
            fixed,
            previous.is_some(),
        );
        let material = conclude(&mut child, pipes, exchange)?;
        report(out, &context, directory, anchor.is_some(), material)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 460a383bf5a4a1600367c82d346f4663a089678e46a42cb75cfaff47912b6e32 Forward the original native arguments and process adapters unchanged to the verified execute routine.
    pub fn run(args: &[OsString]) -> Outcome<()> {
        execute(&mut Native, args)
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
        const FACTS: &str = "{\"current_work\":true,\"build\":true,\"packages\":true}\n";
        const LAYOUT: &str = "{\"owner_ref\":\"dev\"}\n";
        const CONTEXT: &str = "{\"context\":{\"source\":{\"target_ref\":\"dev\"}}}\n";
        const PACK: &str = "{\"pack\":true}\n";
        fn context() -> Value {
            json!({"source":{"target_ref":"dev"}})
        }
        #[test]
        fn exchange_sends_context_then_pack_and_leaves_the_next_reply_unread() {
            let input = format!("{FACTS}{LAYOUT}{{\"material\":{{\"size\":17}}}}\nnext\n");
            let mut pipes = Pipes {
                output: input.as_bytes(),
                input: Vec::new(),
            };
            assert_eq!(
                exchange(&mut pipes, &context(), true, true, true).unwrap(),
                json!({"size":17})
            );
            assert_eq!(pipes.input, format!("{CONTEXT}{PACK}").as_bytes());
            assert_eq!(pipes.output, b"next\n");
        }
        #[test]
        fn exchange_cannot_send_pack_on_a_wrong_target_or_context_before_admission() {
            for (prefix, expected, diagnosis) in [
                ("{}\n".to_owned(), "", NO_WORK),
                (format!("{FACTS}{{}}\n"), CONTEXT, WRONG_TARGET),
                (
                    format!("{FACTS}{{\"error\":\"invalid\"}}\n"),
                    CONTEXT,
                    "invalid",
                ),
            ] {
                let input = format!("{prefix}{{\"material\":{{}}}}\n");
                let mut pipes = Pipes {
                    output: input.as_bytes(),
                    input: Vec::new(),
                };
                assert_eq!(
                    exchange(&mut pipes, &context(), true, true, true)
                        .unwrap_err()
                        .to_string(),
                    diagnosis
                );
                assert_eq!(pipes.input, expected.as_bytes());
                assert_eq!(pipes.output, b"{\"material\":{}}\n");
            }
        }
        struct FailFlush {
            remaining: u8,
            bytes: Vec<u8>,
        }
        impl Write for FailFlush {
            fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
                self.bytes.extend_from_slice(b);
                Ok(b.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                self.remaining -= 1;
                if self.remaining == 0 {
                    Err(std::io::Error::other("flush failed"))
                } else {
                    Ok(())
                }
            }
        }
        #[test]
        fn exchange_preserves_flush_failure_before_reading_either_next_reply() {
            let input = format!("{FACTS}{LAYOUT}{{\"error\":\"later\"}}\n");
            for fail in [1, 2] {
                let mut pipes = Pipes {
                    output: input.as_bytes(),
                    input: FailFlush {
                        remaining: fail,
                        bytes: Vec::new(),
                    },
                };
                assert_eq!(
                    exchange(&mut pipes, &context(), false, false, false)
                        .unwrap_err()
                        .to_string(),
                    "flush failed"
                );
                let offset = FACTS.len() + if fail == 1 { 0 } else { LAYOUT.len() };
                assert_eq!(pipes.output, &input.as_bytes()[offset..]);
                assert_eq!(
                    pipes.input.bytes,
                    format!("{CONTEXT}{}", if fail == 1 { "" } else { PACK }).as_bytes()
                );
            }
        }
        struct Child {
            events: Vec<&'static str>,
            status: Option<bool>,
        }
        impl Process for Child {
            type Input = &'static str;
            type Output = &'static str;
            type Error = Box<dyn Error>;
            fn close_input(&mut self, input: Self::Input) {
                self.events.push(input);
            }
            fn close_output(&mut self, output: Self::Output) {
                self.events.push(output);
            }
            fn wait_for_writer(&mut self) -> Outcome<bool> {
                self.events.push("wait");
                self.status.ok_or_else(|| "wait failed".into())
            }
        }
        fn close(status: Option<bool>, exchange: Outcome<Value>) -> Result<Value, String> {
            let mut child = Child {
                events: vec![],
                status,
            };
            let result = conclude(
                &mut child,
                Pipes {
                    input: "in",
                    output: "out",
                },
                exchange,
            );
            assert_eq!(child.events, ["in", "out", "wait"]);
            result.map_err(|e| e.to_string())
        }
        #[test]
        fn close_both_streams_before_wait_even_on_failure_and_prefer_wait_errors() {
            for result in [Ok(json!({})), Err("exchange failed".into())] {
                assert_eq!(close(None, result).unwrap_err(), "wait failed");
            }
            for success in [true, false] {
                assert_eq!(
                    close(Some(success), Err("exchange failed".into())).unwrap_err(),
                    "exchange failed"
                );
            }
        }
        #[test]
        fn successful_exchange_requires_zero_exit_and_keeps_the_receipt() {
            let material = json!({"metadata":{"a":123}});
            assert_eq!(
                close(Some(false), Ok(material.clone())).unwrap_err(),
                "preparation archive writer failed"
            );
            assert_eq!(close(Some(true), Ok(material.clone())).unwrap(), material);
        }
        #[test]
        fn sharded_and_plain_artifacts_use_distinct_original_namespaces() {
            assert_eq!(namespace(true), "lean-pr-preparation-shards-v1");
            assert_eq!(namespace(false), "lean-pr-preparation");
        }
        #[test]
        fn completion_overwrites_only_source_runtime_and_status() {
            let context = json!({"source":{"pr":"3"},"runtime":{"ref":"dev"},"other":42});
            let material = json!({"source":true,"runtime":[],"status":"partial","bytes":5,"details":{"status":"original"}});
            assert_eq!(
                completed(material, &context),
                json!({"source":{"pr":"3"},"runtime":{"ref":"dev"},"status":"packed","bytes":5,"details":{"status":"original"}})
            );
            assert_eq!(
                completed(json!({}), &json!({})),
                json!({"source":null,"runtime":null,"status":"packed"})
            );
        }
        #[derive(Default)]
        struct Transcript {
            path: Option<OsString>,
            fail: bool,
            replies: String,
            nonzero: bool,
            events: Vec<String>,
        }
        impl Destination for Transcript {
            type V = Value;
            type Path = OsString;
            fn lines(namespace: &str, source: &Value, directory: &OsString) -> String {
                Native::lines(namespace, source, directory)
            }
            fn location(&mut self, key: &str) -> Option<OsString> {
                self.events.push(key.to_owned());
                self.path.clone()
            }
            fn is_empty(file: &OsString) -> bool {
                Native::is_empty(file)
            }
            fn append(&mut self, path: &OsString, lines: &str) -> Outcome<()> {
                self.events.push(format!("append {path:?} {lines}"));
                if self.fail {
                    Err("partial append".into())
                } else {
                    Ok(())
                }
            }
            fn print(&mut self, lines: &str, prefix: &str, receipt: &Value) {
                self.events.push(format!("{lines}{prefix} {receipt}\n"));
            }
        }
        fn sample() -> Value {
            json!({"source":{"pr":"12","head":"xyz","target_ref":"dev"},"runtime":{"attempt":"07"}})
        }
        #[test]
        fn report_appends_two_lines_before_the_receipt_and_only_to_a_nonempty_path() {
            for (path, shards, ns) in [
                (None, false, "lean-pr-preparation"),
                (Some(""), true, "lean-pr-preparation-shards-v1"),
                (Some("file"), false, "lean-pr-preparation"),
                (Some(" "), true, "lean-pr-preparation-shards-v1"),
            ] {
                let mut out = Transcript {
                    path: path.map(OsString::from),
                    ..Transcript::default()
                };
                report(
                    &mut out,
                    &sample(),
                    &"dir x".into(),
                    shards,
                    json!({"bytes":12}),
                )
                .unwrap();
                let lines = format!("artifact_name={ns}-12-xyz\nartifact_path=dir x\n");
                let mut expected = vec![String::from("GITHUB_OUTPUT")];
                if let Some(name) = path.filter(|p| !p.is_empty()) {
                    expected.push(format!("append {name:?} {lines}"));
                }
                let receipt = json!({"bytes":12,"source":{"pr":"12","head":"xyz","target_ref":"dev"},"runtime":{"attempt":"07"},"status":"packed"});
                expected.push(format!("{lines}LEAN_PR_CACHE {receipt}\n"));
                assert_eq!(out.events, expected);
            }
        }
        #[test]
        fn report_preserves_append_error_and_prints_nothing_on_failure() {
            let mut out = Transcript {
                path: Some("file".into()),
                fail: true,
                ..Transcript::default()
            };
            assert_eq!(
                report(&mut out, &sample(), &"d".into(), true, json!({}))
                    .unwrap_err()
                    .to_string(),
                "partial append"
            );
            assert_eq!(
                out.events,
                [
                    "GITHUB_OUTPUT",
                    "append \"file\" artifact_name=lean-pr-preparation-shards-v1-12-xyz\nartifact_path=d\n"
                ]
            );
        }
        struct MemoryChild(bool);
        impl Process for MemoryChild {
            type Input = Vec<u8>;
            type Output = std::io::Cursor<Vec<u8>>;
            type Error = Box<dyn Error>;
            fn close_input(&mut self, _: Self::Input) {}
            fn close_output(&mut self, _: Self::Output) {}
            fn wait_for_writer(&mut self) -> Outcome<bool> {
                Ok(self.0)
            }
        }
        impl Launcher for Transcript {
            type Child = MemoryChild;
            fn current_exe(&mut self) -> Outcome<OsString> {
                self.events.push("executable".into());
                if self.fail {
                    Err("missing executable".into())
                } else {
                    Ok("/bin/our tool".into())
                }
            }
            fn spawn(
                &mut self,
                program: &str,
                flags: [&str; 3],
                args: Vec<&OsString>,
            ) -> Outcome<Writer<MemoryChild>> {
                self.events.push(format!("{program} {flags:?} {args:?}"));
                if self.path.is_none() {
                    return Err("spawn failure".into());
                }
                Ok(Writer {
                    child: MemoryChild(!self.nonzero),
                    pipes: Pipes {
                        input: vec![],
                        output: std::io::Cursor::new(self.replies.as_bytes().to_vec()),
                    },
                })
            }
        }
        #[test]
        fn observer_receives_original_native_arguments_after_isolation_flags() {
            let root = "/mock".into();
            let dir = "output here".into();
            let id = "not a commit".into();
            let file = "previous".into();
            for (anchor, previous, tail) in [
                (None, None, ""),
                (Some(&id), None, ", \"not a commit\""),
                (Some(&id), Some(&file), ", \"not a commit\", \"previous\""),
            ] {
                let mut out = Transcript {
                    path: Some("file".into()),
                    ..Transcript::default()
                };
                start(&mut out, &root, &dir, anchor, previous).unwrap();
                assert_eq!(
                    out.events,
                    [
                        "executable".to_owned(),
                        format!(
                            "python3 [\"-I\", \"-B\", \"-c\"] [\"/bin/our tool\", \"/mock\", \"output here\"{tail}]"
                        )
                    ]
                );
            }
        }
        #[test]
        fn missing_executable_prevents_spawn_and_spawn_failure_is_preserved() {
            for fail in [true, false] {
                let mut out = Transcript {
                    fail,
                    ..Transcript::default()
                };
                let error = start(&mut out, &"root".into(), &"dir".into(), None, None)
                    .err()
                    .unwrap();
                assert_eq!(
                    error.to_string(),
                    if fail {
                        "missing executable"
                    } else {
                        "spawn failure"
                    }
                );
                assert_eq!(out.events.len(), if fail { 1 } else { 2 });
            }
        }
        impl Checkout for Transcript {
            fn canonicalize(&mut self, root: &OsString) -> Outcome<OsString> {
                self.events.push(format!("canonical {root:?}"));
                if root == "bad" {
                    Err("canonical failed".into())
                } else {
                    Ok("/resolved".into())
                }
            }
            fn context(&mut self, path: &OsString, mode: &str) -> Outcome<Value> {
                self.events.push(format!("context {path:?} {mode}"));
                if self.fail {
                    Err("context failed".into())
                } else {
                    Ok(sample())
                }
            }
        }
        #[test]
        fn entry_parses_before_canonicalizing_and_passes_pack_the_resolved_root() {
            let mut out = Transcript::default();
            let args = ["root", "d", "--anchor", "bad"].map(OsString::from);
            assert_eq!(
                enter(&mut out, &args[..3]).err().unwrap().to_string(),
                USAGE
            );
            assert!(out.events.is_empty());
            let (options, path, context) = enter(&mut out, &args).unwrap();
            assert_eq!(path, "/resolved");
            assert_eq!(options.directory, "d");
            assert_eq!(options.anchor, Some(&args[3]));
            assert_eq!(context, sample());
            assert_eq!(
                out.events,
                ["canonical \"root\"", "context \"/resolved\" pack"]
            );
        }
        #[test]
        fn canonical_or_context_error_prevents_observer_startup() {
            let mut out = Transcript {
                fail: true,
                ..Transcript::default()
            };
            for (root, msg, count) in [
                ("bad", "canonical failed", 1),
                ("root", "context failed", 2),
            ] {
                out.events.clear();
                assert_eq!(
                    enter(&mut out, &[root, "dir"].map(OsString::from))
                        .err()
                        .unwrap()
                        .to_string(),
                    msg
                );
                assert_eq!(out.events.len(), count);
            }
        }
        fn memory() -> Transcript {
            Transcript {
                path: Some("file".into()),
                replies: format!("{FACTS}{LAYOUT}{{\"material\":{{\"n\":9}}}}\n"),
                ..Transcript::default()
            }
        }
        #[test]
        fn command_reports_the_admitted_material_only_after_the_observer_succeeds() {
            let anchor = "f".repeat(40);
            let args = [
                "root",
                "directory",
                "--anchor",
                &anchor,
                "--previous-index",
                "prior",
            ]
            .map(OsString::from);
            for n in [2, 4, 6] {
                let mut out = memory();
                execute(&mut out, &args[..n]).unwrap();
                assert_eq!(
                    &out.events[..3],
                    [
                        "canonical \"root\"",
                        "context \"/resolved\" pack",
                        "executable"
                    ]
                );
                assert!(out.events[3].contains("\"/resolved\", \"directory\""));
                assert_eq!(out.events[4], "GITHUB_OUTPUT");
                assert!(out.events[5].starts_with("append \"file\" artifact_name="));
                let ns = if n == 2 {
                    "lean-pr-preparation"
                } else {
                    "lean-pr-preparation-shards-v1"
                };
                let value = json!({"n":9,"source":{"pr":"12","head":"xyz","target_ref":"dev"},"runtime":{"attempt":"07"},"status":"packed"});
                assert_eq!(
                    out.events[6],
                    format!(
                        "artifact_name={ns}-12-xyz\nartifact_path=directory\nLEAN_PR_CACHE {value}\n"
                    )
                );
            }
        }
        #[test]
        fn command_stops_before_output_on_bad_anchor_wrong_layout_or_nonzero_status() {
            for (id, layout, expected) in [
                ("bad".into(), "{}", BAD_ANCHOR),
                ("f".repeat(40), "{\"owner_ref\":\"other\"}", WRONG_TARGET),
                ("f".repeat(40), LAYOUT.trim_end(), WRITER_FAILED),
            ] {
                let mut out = memory();
                out.nonzero = true;
                out.replies = format!("{FACTS}{layout}\n{{\"material\":{{}}}}\n");
                let args = ["root", "dir", "--anchor", &id, "--previous-index", "file"]
                    .map(OsString::from);
                assert_eq!(execute(&mut out, &args).unwrap_err().to_string(), expected);
                assert_eq!(out.events.len(), 4);
            }
        }
        #[test]
        fn command_keeps_context_failure_before_executable_lookup() {
            let mut out = Transcript {
                fail: true,
                ..memory()
            };
            assert_eq!(
                execute(&mut out, &["root", "d"].map(OsString::from))
                    .unwrap_err()
                    .to_string(),
                "context failed"
            );
            assert_eq!(
                out.events,
                ["canonical \"root\"", "context \"/resolved\" pack"]
            );
        }
    }
}
