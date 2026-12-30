//! Select the first compatible verification Release in GitHub's publication order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a0000e95cc9608ce5a7d61a8869d97466af1f58ec79da3255f1e1790803a40fc Embed the original observer input using the Rust include_str! macro.
fn observer_script() -> &'static str {
    include_str!("../sparse_observer.py")
}

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (expected_path && schema_v1 && target_matches),
))]
fn accepts_marker(expected_path: bool, schema_v1: bool, target_matches: bool) -> bool {
    expected_path && schema_v1 && target_matches
}

enum PrepareRoute {
    Sparse,
    Verified,
    Publisher,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route is Sparse) == marked,
    (route is Verified) == (!marked && verification && indexed && same_checkout && pinned),
    (route is Publisher) == (!marked && !(verification && indexed && same_checkout && pinned)),
))]
fn prepare_route(
    marked: bool,
    verification: bool,
    indexed: bool,
    same_checkout: bool,
    pinned: bool,
) -> PrepareRoute {
    if marked {
        PrepareRoute::Sparse
    } else if verification && indexed && same_checkout && pinned {
        PrepareRoute::Verified
    } else {
        PrepareRoute::Publisher
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", rename_all = "snake_case"))]
enum Observation {
    Source {
        scope: String,
        commit: String,
    },
    Candidate {
        schema: String,
        scope: String,
        producer: String,
    },
    Observed {
        verified: bool,
        expected: String,
        actual: String,
    },
    Manifest {
        producer: String,
        digest: String,
    },
    InstallInputs {
        schema: String,
        verified: bool,
        expected: String,
        actual: String,
        native: bool,
        sparse: bool,
    },
    Sparse {
        installed: bool,
    },
    End,
    Result {
        code: u8,
        receipt: String,
    },
}

const STOPPED: &str = "verification observer stopped before completing its request";
#[cfg(verus_keep_ghost)]
verus! {
// Reading a non-empty sequence models one finite observer exchange. Blocking
// and the lifetime of the external process are outside the protocol proof.
type Lines<E>=Seq<Result<String,E>>;
trait Input {
    type Error;
    spec fn remaining(&self)->Lines<Self::Error>;
    spec fn message(s:Seq<char>)->Self::Error;
    spec fn decoded(s:Seq<char>)->Result<Observation,Self::Error>;
    fn error(message:&'static str)->(e:Self::Error) ensures e==Self::message(message@);
    fn line(&mut self,buf:&mut String)->(r:Result<usize,Self::Error>)
        requires old(buf)@.len()==0,
        ensures final(self).remaining()==tail(old(self).remaining()),
            if old(self).remaining().len()==0{r==Ok(0usize)}
            else{match old(self).remaining()[0]{
                Err(e)=>r==Err(e),
                Ok(s)=>r matches Ok(n) && n>0 && *final(buf)==s,
            }};
    fn parse(s:&str)->(r:Result<Observation,Self::Error>) ensures r==Self::decoded(s@);
}
spec fn tail<E>(xs:Lines<E>)->Lines<E>{
    if xs.len()==0{xs}else{xs.drop_first()}
}
spec fn incoming<I:Input>(xs:Lines<I::Error>)->Result<Observation,I::Error>{
    if xs.len()==0 {Err(I::message(STOPPED@))}
    else{match xs[0]{Err(e)=>Err(e),Ok(s)=>I::decoded(s@)}}
}
trait Output<E> {
    type State;
    spec fn state(&self)->Self::State;
    spec fn written(s:Self::State,command:Seq<char>)->(Self::State,Result<(),E>);
    spec fn flushed(s:Self::State)->(Self::State,Result<(),E>);
    fn send(&mut self,command:&str)->(r:Result<(),E>)
        ensures (final(self).state(),r)==Self::written(old(self).state(),command@);
    fn sync(&mut self)->(r:Result<(),E>)
        ensures (final(self).state(),r)==Self::flushed(old(self).state());
}
spec fn response<E,O:Output<E>>(s:O::State,command:Seq<char>)->(O::State,Result<(),E>){
    let (after,r)=O::written(s,command);
    match r{Err(e)=>(after,Err(e)),Ok(())=>O::flushed(after)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Input {
    type Error;
    fn error(message: &'static str) -> Self::Error;
    fn line(&mut self, buf: &mut String) -> Result<usize, Self::Error>;
    fn parse(s: &str) -> Result<Observation, Self::Error>;
}
#[cfg(not(verus_keep_ghost))]
trait Output<E> {
    fn send(&mut self, command: &str) -> Result<(), E>;
    fn sync(&mut self) -> Result<(), E>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==incoming::<I>(old(input).remaining()),
    final(input).remaining()==tail(old(input).remaining()),
    out.is_ok() ==> final(input).remaining().len()<old(input).remaining().len(),
))]
fn read<I: Input>(input: &mut I) -> Result<Observation, I::Error> {
    let mut line = String::new();
    if input.line(&mut line)? == 0 {
        return Err(I::error(STOPPED));
    }
    I::parse(line.as_str())
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(output).state(),out)==response::<E,O>(old(output).state(),command@),
))]
fn respond<E, O: Output<E>>(output: &mut O, command: &str) -> Result<(), E> {
    output.send(command)?;
    output.sync()?;
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(input).remaining()==tail(old(input).remaining()),
    out==match incoming::<I>(old(input).remaining()){
        Err(e)=>Err(e),
        Ok(Observation::Result{code,receipt})=>Ok((code,receipt)),
        _=>Err(I::message("expected the verification operation receipt"@)),
    },
))]
fn result<I: Input>(input: &mut I) -> Result<(u8, String), I::Error> {
    match read(input)? {
        Observation::Result { code, receipt } => Ok((code, receipt)),
        _ => Err(I::error("expected the verification operation receipt")),
    }
}

use crate::publication_policy::{
    accept_verification_base, inspect_compatible_base, inspect_sparse_base,
};
const BAD_STEP: &str = "verification observer returned an unexpected operation";
#[cfg(verus_keep_ghost)]
verus! {
type Exchange<E,S> = (Lines<E>, S, Result<(u8,String),E>);

spec fn octets(value:String)->Seq<u8>{vstd::utf8::encode_utf8(value@)}

// At most one command is sent per input line. A failed write or flush
// leaves the rest of the input for the caller, even after finish or miss.
spec fn selection<I:Input,O:Output<I::Error>>(
    xs:Lines<I::Error>, sink:O::State, strict:bool, named:bool,
    source:Option<(String,String)>, inspecting:Option<bool>, finished:bool
)->Exchange<I::Error,O::State>
    decreases xs.len()
{
    let rest=tail(xs);
    match incoming::<I>(xs){
        Err(e)=>(rest,sink,Err(e)),
        Ok(Observation::Result{code,receipt}) if code==2 || (code==0 && finished)=>
            (rest,sink,Ok((code,receipt))),
        Ok(Observation::Source{scope,commit}) if source.is_none()=>
            selection::<I,O>(rest,sink,strict,named,Some((scope,commit)),inspecting,finished),
        Ok(Observation::Candidate{schema,scope,producer}) if source.is_some() && inspecting.is_none() && !finished=>{
            let (requested,head)=source.unwrap();
            let physical=schema@=="lean-release-seed-v6"@;
            let indexed=physical || schema@=="lean-release-seed-v5"@;
            let eligible=(!strict || octets(head)!=octets(producer))
                && (if named{physical && octets(requested)==octets(scope)}else{indexed || schema@=="lean-release-seed-v4"@});
            let (after,r)=response::<I::Error,O>(sink,if eligible{"inspect"@}else{"next"@});
            match r{
                Err(e)=>(rest,after,Err(e)),
                Ok(())=>selection::<I,O>(rest,after,strict,named,source,if eligible{Some(indexed)}else{None},false),
            }
        },
        Ok(Observation::Observed{verified,expected,actual}) if inspecting.is_some() && !finished=>{
            let accepted=verified && (!inspecting.unwrap() || octets(expected)==octets(actual));
            let (after,r)=response::<I::Error,O>(sink,if accepted{"finish"@}else{"next"@});
            match r{
                Err(e)=>(rest,after,Err(e)),
                Ok(())=>selection::<I,O>(rest,after,strict,named,source,None,accepted),
            }
        },
        Ok(Observation::End) if source.is_some() && inspecting.is_none() && !finished=>{
            let (after,r)=response::<I::Error,O>(sink,"miss"@);
            match r{
                Err(e)=>(rest,after,Err(e)),
                Ok(())=>selection::<I,O>(rest,after,strict,named,source,None,true),
            }
        },
        _=>(rest,sink,Err(I::message(BAD_STEP@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(input).remaining(),final(output).state(),out)==
        selection::<I,O>(old(input).remaining(),old(output).state(),strict,named,None,None,false),
))]
fn select<I: Input, O: Output<I::Error>>(
    input: &mut I,
    output: &mut O,
    strict: bool,
    named: bool,
) -> Result<(u8, String), I::Error> {
    let mut requested_source = None;
    let mut inspecting = None;
    let mut finished = false;
    #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant selection::<I,O>(input.remaining(),output.state(),strict,named,requested_source,inspecting,finished)
                ==selection::<I,O>(old(input).remaining(),old(output).state(),strict,named,None,None,false),
            decreases input.remaining().len(),
        ))]
    loop {
        match read(input)? {
            Observation::Result { code: 2, receipt } => return Ok((2, receipt)),
            Observation::Result { code: 0, receipt } if finished => return Ok((0, receipt)),
            Observation::Source { scope, commit } if requested_source.is_none() => {
                requested_source = Some((scope, commit));
            }
            Observation::Candidate {
                schema,
                scope,
                producer,
            } if inspecting.is_none() && !finished && requested_source.is_some() => {
                let (requested, commit) = requested_source.as_ref().expect("protected source");
                let physical = schema.as_str() == "lean-release-seed-v6";
                let indexed = physical || schema.as_str() == "lean-release-seed-v5";
                let inspect = if named {
                    inspect_sparse_base(
                        physical,
                        requested.as_str().as_bytes(),
                        scope.as_str().as_bytes(),
                        strict,
                        commit.as_str().as_bytes(),
                        producer.as_str().as_bytes(),
                    )
                } else {
                    inspect_compatible_base(
                        indexed || schema.as_str() == "lean-release-seed-v4",
                        strict,
                        commit.as_str().as_bytes(),
                        producer.as_str().as_bytes(),
                    )
                };
                inspecting = if inspect { Some(indexed) } else { None };
                respond(output, if inspect { "inspect" } else { "next" })?;
            }
            Observation::Observed {
                verified,
                expected,
                actual,
            } if inspecting.is_some() && !finished => {
                let indexed = inspecting.take().expect("observed a requested candidate");
                finished = accept_verification_base(
                    verified,
                    indexed,
                    expected.as_str().as_bytes(),
                    actual.as_str().as_bytes(),
                );
                respond(output, if finished { "finish" } else { "next" })?;
            }
            Observation::End if requested_source.is_some() && inspecting.is_none() && !finished => {
                finished = true;
                respond(output, "miss")?;
            }
            _ => return Err(I::error(BAD_STEP)),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn final_reply<I:Input,O:Output<I::Error>>(xs:Lines<I::Error>,sink:O::State,cmd:Seq<char>)->Exchange<I::Error,O::State>{
    let (sent,r)=response::<I::Error,O>(sink,cmd);
    match r{
        Err(e)=>(xs,sent,Err(e)),
        Ok(())=>(tail(xs),sent,match incoming::<I>(xs){
            Err(e)=>Err(e),
            Ok(Observation::Result{code,receipt})=>Ok((code,receipt)),
            _=>Err(I::message("expected the verification operation receipt"@)),
        }),
    }
}
spec fn sparse_reply<I:Input,O:Output<I::Error>>(xs:Lines<I::Error>,sink:O::State)->Exchange<I::Error,O::State>{
    let (sent,r)=response::<I::Error,O>(sink,"sparse"@);
    let rest=tail(xs);
    match r{
        Err(e)=>(xs,sent,Err(e)),
        Ok(())=>match incoming::<I>(xs){
            Err(e)=>(rest,sent,Err(e)),
            Ok(Observation::Result{code:2,receipt})=>(rest,sent,Ok((2u8,receipt))),
            Ok(Observation::Sparse{installed})=>final_reply::<I,O>(rest,sent,if installed{"finish"@}else{"full"@}),
            _=>(rest,sent,Err(I::message("expected the result of sparse installation"@))),
        },
    }
}
spec fn inspect_install<I:Input,O:Output<I::Error>>(xs:Lines<I::Error>,sink:O::State)->Exchange<I::Error,O::State>{
    let (sent,r)=response::<I::Error,O>(sink,"inspect"@);
    let rest=tail(xs);
    match r{
        Err(e)=>(xs,sent,Err(e)),
        Ok(())=>match incoming::<I>(xs){
            Err(e)=>(rest,sent,Err(e)),
            Ok(Observation::Result{code:2,receipt})=>(rest,sent,Ok((2u8,receipt))),
            Ok(Observation::InstallInputs{schema,verified,expected,actual,native,sparse})=>{
                let physical=schema@=="lean-release-seed-v6"@;
                let indexed=physical || schema@=="lean-release-seed-v5"@;
                if !verified || (indexed && octets(expected)!=octets(actual)){
                    final_reply::<I,O>(rest,sent,"miss"@)
                }else if physical && native && sparse {
                    sparse_reply::<I,O>(rest,sent)
                }else{
                    final_reply::<I,O>(rest,sent,"full"@)
                }
            },
            _=>(rest,sent,Err(I::message("expected protected publisher and Lake inputs"@))),
        },
    }
}
spec fn install_dialog<I:Input,O:Output<I::Error>>(xs:Lines<I::Error>,sink:O::State,producer:&str,digest:&str)->Exchange<I::Error,O::State>{
    let rest=tail(xs);
    match incoming::<I>(xs){
        Err(e)=>(rest,sink,Err(e)),
        Ok(Observation::Result{code,receipt})=>(rest,sink,Ok((code,receipt))),
        Ok(Observation::Manifest{producer:actual,digest:downloaded})=>{
            if producer.spec_bytes()==octets(actual) && digest.spec_bytes()==octets(downloaded){
                inspect_install::<I,O>(rest,sink)
            }else{
                final_reply::<I,O>(rest,sink,"reject"@)
            }
        },
        _=>(rest,sink,Err(I::message("expected a selected verification manifest"@))),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(input).remaining(),final(output).state(),out)==
        install_dialog::<I,O>(old(input).remaining(),old(output).state(),producer,digest),
))]
fn installation<I: Input, O: Output<I::Error>>(
    input: &mut I,
    output: &mut O,
    producer: &str,
    digest: &str,
) -> Result<(u8, String), I::Error> {
    use crate::publication_policy::{selected_verification_base, sparse_verification_install};
    let manifest = read(input)?;
    match manifest {
        Observation::Result { code, receipt } => return Ok((code, receipt)),
        Observation::Manifest {
            producer: actual,
            digest: downloaded,
        } => {
            let matches = selected_verification_base(
                producer.as_bytes(),
                actual.as_str().as_bytes(),
                digest.as_bytes(),
                downloaded.as_str().as_bytes(),
            );
            respond(output, if matches { "inspect" } else { "reject" })?;
            if !matches {
                return result(input);
            }
        }
        _ => return Err(I::error("expected a selected verification manifest")),
    }
    let (physical, native, sparse) = match read(input)? {
        Observation::Result { code: 2, receipt } => return Ok((2, receipt)),
        Observation::InstallInputs {
            schema,
            verified,
            expected,
            actual,
            native,
            sparse,
        } => {
            let physical = schema.as_str() == "lean-release-seed-v6";
            let indexed = physical || schema.as_str() == "lean-release-seed-v5";
            if !accept_verification_base(
                verified,
                indexed,
                expected.as_str().as_bytes(),
                actual.as_str().as_bytes(),
            ) {
                respond(output, "miss")?;
                return result(input);
            }
            (physical, native, sparse)
        }
        _ => return Err(I::error("expected protected publisher and Lake inputs")),
    };
    if sparse_verification_install(physical, native, sparse) {
        respond(output, "sparse")?;
        match read(input)? {
            Observation::Sparse { installed } => {
                respond(output, if installed { "finish" } else { "full" })?;
            }
            Observation::Result { code: 2, receipt } => return Ok((2, receipt)),
            _ => return Err(I::error("expected the result of sparse installation")),
        }
    } else {
        respond(output, "full")?;
    }
    result(input)
}

enum Operation<'a> {
    Select { strict: bool, named: bool },
    Install { producer: &'a str, digest: &'a str },
}

#[cfg(verus_keep_ghost)]
verus! {
trait Observer: Sized {
    type Error;
    type Reader:Input<Error=Self::Error>;
    type Writer:Output<Self::Error>;
    type Child;
    type Status;
    type Code;
    spec fn source()->&'static str;
    fn script()->(r:&'static str) ensures r==Self::source();
    spec fn started(self,program:&str,prefix:Seq<&str>,mode:Seq<&str>)->(Self,Result<(Self::Child,Self::Reader,Self::Writer),Self::Error>);
    spec fn sent(self,state:<Self::Writer as Output<Self::Error>>::State)->Self;
    spec fn ended(self,rest:Lines<Self::Error>)->Self;
    spec fn waited(self,child:Self::Child)->(Self,Result<Self::Status,Self::Error>);
    spec fn passed(status:Self::Status)->bool;
    spec fn failure(status:Self::Status)->Self::Error;
    spec fn printed(self,code:u8,receipt:String)->(Self,Self::Code);
    fn spawn(&mut self,program:&str,prefix:&[&str],mode:&[&str])->(out:Result<(Self::Child,Self::Reader,Self::Writer),Self::Error>)
        ensures (*final(self),out)==old(self).started(program,prefix@,mode@);
    fn close_writer(&mut self,w:Self::Writer)
        ensures *final(self)==old(self).sent(w.state());
    fn close_reader(&mut self,r:Self::Reader)
        ensures *final(self)==old(self).ended(r.remaining());
    fn wait(&mut self,child:Self::Child)->(out:Result<Self::Status,Self::Error>)
        ensures (*final(self),out)==old(self).waited(child);
    fn success(status:&Self::Status)->(ok:bool) ensures ok==Self::passed(*status);
    fn failed(status:Self::Status)->(err:Self::Error) ensures err==Self::failure(status);
    fn print(&mut self,code:u8,receipt:String)->(out:Self::Code)
        ensures (*final(self),out)==old(self).printed(code,receipt);
}

// Even a failed exchange closes stdin, then stdout, and waits for the
// child. Its wait error or failing status takes precedence over the dialogue.
spec fn observed<C:Observer>(c:C,mode:Seq<&str>,action:Operation)->(C,Result<C::Code,C::Error>){
    let (child_state,pipes)=c.started("python3",seq!["-I","-B","-c",C::source()],mode);
    match pipes{
        Err(e)=>(child_state,Err(e)),
        Ok((child,r,w))=>{
            let (rest,sent,result)=match action{
                Operation::Select{strict,named}=>selection::<C::Reader,C::Writer>(r.remaining(),w.state(),strict,named,None,None,false),
                Operation::Install{producer,digest}=>install_dialog::<C::Reader,C::Writer>(r.remaining(),w.state(),producer,digest),
            };
            let (end,status)=child_state.sent(sent).ended(rest).waited(child);
            match status{
                Err(e)=>(end,Err(e)),
                Ok(s)=>if !C::passed(s){(end,Err(C::failure(s)))}else{
                    match result{
                        Err(e)=>(end,Err(e)),
                        Ok((code,receipt))=>{let (done,exit)=end.printed(code,receipt);(done,Ok(exit))}
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Observer: Sized {
    type Error;
    type Reader: Input<Error = Self::Error>;
    type Writer: Output<Self::Error>;
    type Child;
    type Status;
    type Code;
    fn script() -> &'static str;
    fn spawn(
        &mut self,
        program: &str,
        prefix: &[&str],
        mode: &[&str],
    ) -> Result<(Self::Child, Self::Reader, Self::Writer), Self::Error>;
    fn close_writer(&mut self, w: Self::Writer);
    fn close_reader(&mut self, r: Self::Reader);
    fn wait(&mut self, child: Self::Child) -> Result<Self::Status, Self::Error>;
    fn success(status: &Self::Status) -> bool;
    fn failed(status: Self::Status) -> Self::Error;
    fn print(&mut self, code: u8, receipt: String) -> Self::Code;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(observer),out)==observed(*old(observer),mode@,action),
))]
fn observe<C: Observer>(
    observer: &mut C,
    mode: &[&str],
    action: Operation,
) -> Result<C::Code, C::Error> {
    let (child, mut input, mut output) =
        observer.spawn("python3", &["-I", "-B", "-c", C::script()], mode)?;
    let selection = match action {
        Operation::Select { strict, named } => select(&mut input, &mut output, strict, named),
        Operation::Install { producer, digest } => {
            installation(&mut input, &mut output, producer, digest)
        }
    };
    observer.close_writer(output);
    observer.close_reader(input);
    let status = observer.wait(child)?;
    if !C::success(&status) {
        return Err(C::failed(status));
    }
    let (code, receipt) = selection?;
    Ok(observer.print(code, receipt))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Argument:Sized{
    spec fn text(&self)->Option<&str>;
    fn as_text(&self)->(r:Option<&str>) ensures r==self.text();
    spec fn encoded(&self)->Seq<u8>;
    fn bytes(&self)->(v:&[u8]) ensures v@==self.encoded();
}
}
#[cfg(not(verus_keep_ghost))]
trait Argument: Sized {
    fn as_text(&self) -> Option<&str>;
    fn bytes(&self) -> &[u8];
}
const WRONG_WORKSPACE: &str = "sparse Release plan does not belong to this workspace";
const WRONG_TARGET: &str = "sparse Release plan does not match the target checkout";
#[cfg(verus_keep_ghost)]
verus! {
spec fn marker_outcome_spec<A:Argument>(args:Seq<A>)->(u8,Option<&'static str>){
    if args.len()!=5{(2u8,None)}
    else if args[1].encoded().len()!=0 && args[0].encoded()!=args[1].encoded(){(2u8,Some(WRONG_WORKSPACE))}
    else if args[2].encoded()!="lean-release-sparse-plan-v1".spec_bytes() || args[3].encoded()!=args[4].encoded(){(2u8,Some(WRONG_TARGET))}
    else{(0u8,None)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>
    requires forall|s:&'static str| #[trigger] emit.requires((s,)),
    ensures code==marker_outcome_spec(args@).0,
        marker_outcome_spec(args@).1 matches Some(reason) ==> emit.ensures((reason,),()),
))]
fn marker_status<A: Argument, F: FnOnce(&'static str)>(args: &[A], emit: F) -> u8 {
    use crate::publication_policy::equal_bytes;
    if args.len() != 5 {
        return 2;
    }
    let configured = args[1].bytes();
    let path_matches = configured.is_empty() || equal_bytes(args[0].bytes(), configured);
    let schema_matches = equal_bytes(args[2].bytes(), "lean-release-sparse-plan-v1".as_bytes());
    let target_matches = equal_bytes(args[3].bytes(), args[4].bytes());
    if accepts_marker(path_matches, schema_matches, target_matches) {
        return 0;
    }
    if !path_matches {
        emit(WRONG_WORKSPACE)
    } else {
        emit(WRONG_TARGET)
    }
    2
}
const NO_PARENT: &str = "missing compiler publication binary directory";
const INVALID_PATH: &str = "invalid installed publication path";
const INPUT_DIR: &str = "../lib/publication/tools/scripts/worktree";
const SELECT_FLAGS: &str = "Release selectors accept only [--previous-commit-only]";
#[cfg(verus_keep_ghost)]
verus! {
trait Installed:Observer{
    type Path;
    type Dir:?Sized;
    spec fn binary(&self)->Result<Self::Path,Self::Error>;
    spec fn parent_of(path:&Self::Path)->Option<&Self::Dir>;
    spec fn joined(dir:&Self::Dir,sub:Seq<char>)->Self::Path;
    spec fn text(path:&Self::Path)->Option<&str>;
    fn executable(&self)->(r:Result<Self::Path,Self::Error>) ensures r==self.binary();
    fn parent(path:&Self::Path)->(r:Option<&Self::Dir>) ensures r==Self::parent_of(path);
    fn join(dir:&Self::Dir,sub:&str)->(r:Self::Path) ensures r==Self::joined(dir,sub@);
    fn path_text(path:&Self::Path)->(r:Option<&str>) ensures r==Self::text(path);
}
spec fn packaged<C:Installed>(env:&C)->Result<C::Path,C::Error>{
    match env.binary(){
        Err(e)=>Err(e),
        Ok(path)=>match C::parent_of(&path){
            None=>Err(C::Reader::message(NO_PARENT@)),
            Some(dir)=>Ok(C::joined(dir,INPUT_DIR@)),
        }
    }
}
spec fn request<C:Installed>(env:C,mode:Option<&str>,args:Seq<&str>,action:Operation)->(C,Result<C::Code,C::Error>){
    match mode{
        None=>observed(env,args,action),
        Some(m)=>match packaged(&env){
            Err(e)=>(env,Err(e)),
            Ok(path)=>match C::text(&path){
                None=>(env,Err(C::Reader::message(INVALID_PATH@))),
                Some(s)=>observed(env,args.push(m).push(s),action),
            }
        }
    }
}
spec fn selected<C:Installed,A:Argument>(env:C,args:Seq<A>,named:bool,mode:Option<&str>)->(C,Result<C::Code,C::Error>){
    if args.len()==0 || (args.len()==1 && args[0].encoded()=="--previous-commit-only".spec_bytes()){
        request(env,mode,seq![if named{"named"}else{"compatible"}],Operation::Select{strict:args.len()==1,named})
    }else{(env,Err(C::Reader::message(SELECT_FLAGS@)))}
}
}
#[cfg(not(verus_keep_ghost))]
trait Installed: Observer {
    type Path;
    type Dir: ?Sized;
    fn executable(&self) -> Result<Self::Path, Self::Error>;
    fn parent(path: &Self::Path) -> Option<&Self::Dir>;
    fn join(dir: &Self::Dir, sub: &str) -> Self::Path;
    fn path_text(path: &Self::Path) -> Option<&str>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==packaged(env),))]
fn packaged_inputs<C: Installed>(env: &C) -> Result<C::Path, C::Error> {
    let exe = env.executable()?;
    let Some(bin) = C::parent(&exe) else {
        return Err(C::Reader::error(NO_PARENT));
    };
    Ok(C::join(bin, INPUT_DIR))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(env),out)==request(*old(env),mode,args@,action),
))]
fn invoke<C: Installed>(
    env: &mut C,
    mode: Option<&str>,
    args: Vec<&str>,
    action: Operation,
) -> Result<C::Code, C::Error> {
    let inputs;
    let mut command = args;
    if let Some(mode) = mode {
        inputs = packaged_inputs(env)?;
        let Some(path) = C::path_text(&inputs) else {
            return Err(C::Reader::error(INVALID_PATH));
        };
        command.push(mode);
        command.push(path);
    }
    observe(env, &command, action)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(env),out)==selected(*old(env),args@,named,mode),
))]
fn run<C: Installed, A: Argument>(
    env: &mut C,
    args: &[A],
    named: bool,
    mode: Option<&str>,
) -> Result<C::Code, C::Error> {
    let strict = if args.is_empty() {
        false
    } else if args.len() == 1
        && crate::publication_policy::equal_bytes(
            args[0].bytes(),
            "--previous-commit-only".as_bytes(),
        )
    {
        true
    } else {
        return Err(C::Reader::error(SELECT_FLAGS));
    };
    let kind = if named { "named" } else { "compatible" };
    let mut command = Vec::new();
    command.push(kind);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(command@==seq![if named{"named"}else{"compatible"}]);
        assert(strict==(args.len()==1));
        assert(!strict || args[0].encoded()=="--previous-commit-only".spec_bytes());
    }
    invoke(env, mode, command, Operation::Select { strict, named })
}

const SELECT_USAGE: &str = "usage: select-release-base MODE [--previous-commit-only]";
const SPARSE_ONLY: &str = "LEAN_CACHE_RELEASE_SPARSE_ONLY";
#[cfg(verus_keep_ghost)]
verus! {
trait Console:Installed{
    type Arg:Argument;
    spec fn variable(&self,key:Seq<char>)->Option<Self::Arg>;
    spec fn printed_usage(self,msg:Seq<char>)->Self;
    spec fn selection_error(self,mode:Seq<char>,e:Self::Error)->Self;
    spec fn install_error(self,prefix:Seq<char>,e:Self::Error)->Self;
    fn failed_install(&mut self,prefix:&str,e:Self::Error) ensures *final(self)==old(self).install_error(prefix@,e);
    spec fn exit_code(n:u8)->Self::Code;
    fn value(&self,key:&str)->(r:Option<Self::Arg>) ensures r==self.variable(key@);
    fn usage(&mut self,msg:&str) ensures *final(self)==old(self).printed_usage(msg@);
    fn failed_selection(&mut self,mode:&str,e:Self::Error)
        ensures *final(self)==old(self).selection_error(mode@,e);
    fn exit(n:u8)->(r:Self::Code) ensures r==Self::exit_code(n);
}
spec fn mode_of<A:Argument>(a:A)->Option<&'static str>{
    if a.encoded()=="production".spec_bytes(){Some("production")}
    else if a.encoded()=="verification".spec_bytes(){Some("verification")}
    else{None}
}
spec fn reported<C:Console>(r:(C,Result<C::Code,C::Error>),mode:&str)->(C,C::Code){
    match r.1{
        Ok(code)=>(r.0,code),
        Err(e)=>(r.0.selection_error(mode@,e),C::exit_code(2u8)),
    }
}
spec fn packaged_selection<C:Console>(c:C,args:Seq<C::Arg>)->(C,C::Code){
    match (if args.len()==0{None}else{mode_of(args[0])}){
        None=>(c.printed_usage(SELECT_USAGE@),C::exit_code(2u8)),
        Some(mode)=>{
            let named=match c.variable(SPARSE_ONLY@){Some(v)=>v.encoded()=="1".spec_bytes(),None=>false};
            reported(selected(c,args.drop_first(),named,Some(mode)),mode)
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Console: Installed {
    type Arg: Argument;
    fn value(&self, key: &str) -> Option<Self::Arg>;
    fn usage(&mut self, msg: &str);
    fn failed_selection(&mut self, mode: &str, e: Self::Error);
    fn failed_install(&mut self, prefix: &str, e: Self::Error);
    fn exit(n: u8) -> Self::Code;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==mode_of(*arg),))]
fn mode<A: Argument>(arg: &A) -> Option<&'static str> {
    use crate::publication_policy::equal_bytes;
    if equal_bytes(arg.bytes(), "production".as_bytes()) {
        Some("production")
    } else if equal_bytes(arg.bytes(), "verification".as_bytes()) {
        Some("verification")
    } else {
        None
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(c),out)==reported((*old(c),r),mode),
))]
fn report_selection<C: Console>(c: &mut C, r: Result<C::Code, C::Error>, mode: &str) -> C::Code {
    match r {
        Ok(code) => code,
        Err(e) => {
            c.failed_selection(mode, e);
            C::exit(2)
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(c),out)==packaged_selection(*old(c),args@),
))]
fn packaged_selector<C: Console>(c: &mut C, args: &[C::Arg]) -> C::Code {
    let Some(m) = (if args.is_empty() {
        None
    } else {
        mode(&args[0])
    }) else {
        c.usage(SELECT_USAGE);
        return C::exit(2);
    };
    let named = match c.value(SPARSE_ONLY) {
        Some(s) => crate::publication_policy::equal_bytes(s.bytes(), "1".as_bytes()),
        None => false,
    };
    let rest = &args[1..args.len()];
    #[cfg(verus_keep_ghost)]
    proof! {assert(rest@==args@.drop_first());}
    let r = run(c, rest, named, Some(m));
    report_selection(c, r, m)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(c),out)==reported(selected(*old(c),args@,named,None),"verification"),
))]
fn select_unpacked<C: Console>(c: &mut C, args: &[C::Arg], named: bool) -> C::Code {
    let r = run(c, args, named, None);
    report_selection(c, r, "verification")
}

const INSTALL_USAGE: &str = "usage: install-sparse-base MODE TAG PRODUCER MANIFEST_SHA256";
const INSTALL_ARGS: &str = "install-verification-base requires TAG PRODUCER MANIFEST_SHA256";
const BAD_TAG: &str = "invalid verification tag";
const BAD_PRODUCER: &str = "invalid verification producer";
const BAD_DIGEST: &str = "invalid verification manifest digest";
const BAD_IDENTITY: &str = "install-base requires an exact Release tag and producer commit";
#[cfg(verus_keep_ghost)]
verus! {
spec fn lower(s:Seq<u8>,width:int)->bool{
    s.len()==width && forall|i:int|0<=i<s.len()==>
        (48<=#[trigger] s[i]<=57 || 97<=s[i]<=102)
}
spec fn install_args<'a,A:Argument>(args:Seq<A>)->Result<(&'a str,&'a str,&'a str),&'static str>{
    if args.len()!=3{Err(INSTALL_ARGS)}
    else if args[0].text().is_none(){Err(BAD_TAG)}
    else if args[1].text().is_none(){Err(BAD_PRODUCER)}
    else if args[2].text().is_none(){Err(BAD_DIGEST)}
    else{
        let tag=args[0].text().unwrap();
        let producer=args[1].text().unwrap();
        let digest=args[2].text().unwrap();
        if tag@.len()>0 && lower(producer.spec_bytes(),40) && lower(digest.spec_bytes(),64){
            Ok((tag,producer,digest))
        }else{Err(BAD_IDENTITY)}
    }
}
spec fn installation_result<C:Console>(c:C,args:Seq<C::Arg>,m:Option<&str>)->(C,C::Code){
    let (after,r)=match install_args(args){
        Err(msg)=>(c,Err(C::Reader::message(msg@))),
        Ok((tag,producer,digest))=>request(c,m,seq!["install",tag],Operation::Install{producer,digest}),
    };
    match r{
        Ok(code)=>(after,code),
        Err(e)=>(after.install_error(match m{Some(v) if v@=="production"@=>""@,_=>"verification: "@},e),C::exit_code(2u8)),
    }
}
spec fn sparse_result<C:Console>(c:C,args:Seq<C::Arg>)->(C,C::Code){
    match (if args.len()==0{None}else{mode_of(args[0])}){
        None=>(c.printed_usage(INSTALL_USAGE@),C::exit_code(2u8)),
        Some(m)=>installation_result(c,args.drop_first(),Some(m)),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==install_args(args@),))]
fn install_identity<A: Argument>(args: &[A]) -> Result<(&str, &str, &str), &'static str> {
    if args.len() != 3 {
        return Err(INSTALL_ARGS);
    }
    let Some(tag) = args[0].as_text() else {
        return Err(BAD_TAG);
    };
    let Some(producer) = args[1].as_text() else {
        return Err(BAD_PRODUCER);
    };
    let Some(digest) = args[2].as_text() else {
        return Err(BAD_DIGEST);
    };
    if tag.is_empty()
        || !crate::publication_policy::commit_id(producer.as_bytes())
        || !crate::publication_policy::lowercase_hex(digest.as_bytes(), 64)
    {
        return Err(BAD_IDENTITY);
    }
    Ok((tag, producer, digest))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(c),out)==installation_result(*old(c),args@,m),
))]
fn install_base<C: Console>(c: &mut C, args: &[C::Arg], m: Option<&str>) -> C::Code {
    let r = match install_identity(args) {
        Err(msg) => Err(C::Reader::error(msg)),
        Ok((tag, producer, digest)) => {
            let mut command = Vec::new();
            command.push("install");
            command.push(tag);
            #[cfg(verus_keep_ghost)]
            proof! {assert(command@==seq!["install",tag]);}
            invoke(c, m, command, Operation::Install { producer, digest })
        }
    };
    match r {
        Ok(code) => code,
        Err(e) => {
            let prefix = match m {
                Some(x) if x == "production" => "",
                _ => "verification: ",
            };
            c.failed_install(prefix, e);
            C::exit(2)
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(c),out)==sparse_result(*old(c),args@),
))]
fn packaged_install<C: Console>(c: &mut C, args: &[C::Arg]) -> C::Code {
    let Some(m) = (if args.is_empty() {
        None
    } else {
        mode(&args[0])
    }) else {
        c.usage(INSTALL_USAGE);
        return C::exit(2);
    };
    let rest = &args[1..args.len()];
    #[cfg(verus_keep_ghost)]
    proof! {assert(rest@==args@.drop_first());}
    install_base(c, rest, Some(m))
}

const PREPARE_USAGE: &str = "usage: prepare-sparse-base MODE";
#[cfg(verus_keep_ghost)]
verus! {
trait Prepare:Console{
    type Cmd;
    type Term;
    spec fn created(name:&str)->Self::Cmd;
    spec fn extended(cmd:Self::Cmd,args:Seq<&str>)->Self::Cmd;
    spec fn added(cmd:Self::Cmd,path:&Self::Path)->Self::Cmd;
    spec fn current(&self)->Result<Self::Path,Self::Error>;
    spec fn terminated(self,cmd:Self::Cmd)->(Self,Result<Self::Term,Self::Error>);
    spec fn number(status:&Self::Term)->Option<i32>;
    spec fn signal_of(status:&Self::Term)->Option<i32>;
    spec fn error_line(self,name:Seq<char>,err:Self::Error)->Self;
    fn command(name:&str)->(c:Self::Cmd) ensures c==Self::created(name);
    fn args(c:&mut Self::Cmd,args:&[&str]) ensures *final(c)==Self::extended(*old(c),args@);
    fn path(c:&mut Self::Cmd,p:&Self::Path) ensures *final(c)==Self::added(*old(c),p);
    fn current_exe(&self)->(r:Result<Self::Path,Self::Error>) ensures r==self.current();
    fn status(&mut self,cmd:Self::Cmd)->(r:Result<Self::Term,Self::Error>)
        ensures (*final(self),r)==old(self).terminated(cmd);
    fn code(s:&Self::Term)->(n:Option<i32>) ensures n==Self::number(s);
    // Unix wait status has a bounded signal number. Only representability
    // of the original 128 + signal expression is needed.
    fn signal(s:&Self::Term)->(n:Option<i32>)
        ensures n==Self::signal_of(s), n matches Some(k) ==> k<=i32::MAX-128;
    fn prepare_error(&mut self,name:&str,e:Self::Error)
        ensures *final(self)==old(self).error_line(name@,e);
}
spec fn sparse_cmd<C:Prepare>(env:&C,mode:&str)->Result<C::Cmd,C::Error>{
    let cmd=C::extended(C::created("python3"),seq!["-I","-B","-c",C::source(),"prepare",mode]);
    match packaged(env){
        Err(e)=>Err(e),
        Ok(dir)=>match env.current(){
            Err(e)=>Err(e),
            Ok(path)=>Ok(C::added(C::added(cmd,&dir),&path))
        }
    }
}
spec fn sparse_status<C:Prepare>(s:&C::Term)->u8{
    match C::number(s){
        Some(code)=>code as u8,
        None=>match C::signal_of(s){None=>128u8,Some(k)=>(128+k) as u8},
    }
}
spec fn prepared_sparse<C:Prepare>(c:C,args:Seq<C::Arg>)->(C,C::Code){
    match (if args.len()==1{mode_of(args[0])}else{None}){
        None=>(c.printed_usage(PREPARE_USAGE@),C::exit_code(2u8)),
        Some(m)=>{
            let (after,r)=match sparse_cmd(&c,m){
                Err(e)=>(c,Err(e)),
                Ok(cmd)=>c.terminated(cmd),
            };
            match r{
                Err(e)=>(after.error_line("prepare-sparse-base"@,e),C::exit_code(2u8)),
                Ok(s)=>(after,C::exit_code(sparse_status::<C>(&s))),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Prepare: Console {
    type Cmd;
    type Term;
    fn command(name: &str) -> Self::Cmd;
    fn args(c: &mut Self::Cmd, args: &[&str]);
    fn path(c: &mut Self::Cmd, p: &Self::Path);
    fn current_exe(&self) -> Result<Self::Path, Self::Error>;
    fn status(&mut self, cmd: Self::Cmd) -> Result<Self::Term, Self::Error>;
    fn code(s: &Self::Term) -> Option<i32>;
    fn signal(s: &Self::Term) -> Option<i32>;
    fn prepare_error(&mut self, name: &str, e: Self::Error);
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==sparse_cmd(c,mode),))]
fn sparse_command<C: Prepare>(c: &C, mode: &str) -> Result<C::Cmd, C::Error> {
    let mut command = C::command("python3");
    C::args(
        &mut command,
        &["-I", "-B", "-c", C::script(), "prepare", mode],
    );
    C::path(&mut command, &packaged_inputs(c)?);
    C::path(&mut command, &c.current_exe()?);
    Ok(command)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==sparse_status::<C>(s),))]
fn status_code<C: Prepare>(s: &C::Term) -> u8 {
    if let Some(code) = C::code(s) {
        return code as u8;
    }
    let signal = match C::signal(s) {
        Some(n) => n,
        None => 0,
    };
    (128 + signal) as u8
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(c),out)==prepared_sparse(*old(c),args@),
))]
fn prepare_sparse_entry<C: Prepare>(c: &mut C, args: &[C::Arg]) -> C::Code {
    let Some(m) = (if args.len() == 1 {
        mode(&args[0])
    } else {
        None
    }) else {
        c.usage(PREPARE_USAGE);
        return C::exit(2);
    };
    let result = match sparse_command(c, m) {
        Ok(cmd) => c.status(cmd),
        Err(e) => Err(e),
    };
    match result {
        Ok(s) => C::exit(status_code::<C>(&s)),
        Err(e) => {
            c.prepare_error("prepare-sparse-base", e);
            C::exit(2)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{
    check_marker, install, install_sparse, main, prepare_release, prepare_sparse, select_packaged,
};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::Observer;
    #[cfg(test)]
    use super::{Operation, observe};
    #[cfg(test)]
    use super::{installation, select};

    use serde_json::json;
    use std::error::Error;
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::path::PathBuf;
    use std::process::{Command, ExitCode, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    use super::{Input, Observation, Output};
    #[cfg(test)]
    use super::{respond, result};
    impl<I: BufRead> Input for I {
        type Error = Box<dyn Error>;
        // verus-boundary 1bc6a257f94b6d766ac17cc6dfd00d3adf49749a30cbdf56ac6dc73fdf1499e5 Convert a static message to the native boxed error.
        fn error(message: &'static str) -> Self::Error {
            message.into()
        }
        // verus-boundary 37c936a7db0fb68e4363654ad773dd1df700e4ae38119fbcf71f3a33f481d006 Observe BufRead::read_line and propagate its native IO error.
        fn line(&mut self, buf: &mut String) -> Result<usize> {
            Ok(self.read_line(buf)?)
        }
        // verus-boundary ff9429a2da3c98d3d43bd4b011ac9854c86dd33229c9c414075d4ca1967e86ce Observe serde_json's tagged observation decoding and original error.
        fn parse(s: &str) -> Result<Observation> {
            Ok(serde_json::from_str(s)?)
        }
    }
    impl<O: Write> Output<Box<dyn Error>> for O {
        // verus-boundary b5db888de45adc4c4bc5f112d21214cb9053c7af8fc8fb502ed5c996a712f795 Write the command and LF using the standard writer and return its IO result.
        fn send(&mut self, command: &str) -> Result<()> {
            Ok(writeln!(self, "{command}")?)
        }
        // verus-boundary 5c97eb711a72d397849e83b06f334e022a621bffe173a91b3410629523fb6894 Observe the writer's flush result.
        fn sync(&mut self) -> Result<()> {
            Ok(self.flush()?)
        }
    }

    struct Native;
    impl Observer for Native {
        type Error = Box<dyn Error>;
        type Reader = BufReader<std::process::ChildStdout>;
        type Writer = std::process::ChildStdin;
        type Child = std::process::Child;
        type Status = std::process::ExitStatus;
        type Code = ExitCode;
        // verus-boundary f5bb0174a614959e71b5549dc52b83c1bb17e58640191497397322a886c4d249 Forward the embedded observer source unchanged.
        fn script() -> &'static str {
            super::observer_script()
        }
        // verus-boundary b01b8b0086e2d320b36617b3e5ada7b7f6cb96e0e71d9d8f794d2bac8aa3cb70 Use the native process API with piped stdin and stdout, both present on a successful piped spawn.
        fn spawn(
            &mut self,
            program: &str,
            prefix: &[&str],
            mode: &[&str],
        ) -> Result<(Self::Child, Self::Reader, Self::Writer)> {
            let mut process = Command::new(program)
                .args(prefix)
                .args(mode)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let input = BufReader::new(process.stdout.take().expect("piped stdout"));
            let output = process.stdin.take().expect("piped stdin");
            Ok((process, input, output))
        }
        // verus-boundary 9dc0297ce4d2f817a1614f3f12a7d8b23ca9fe0602f3ea8e22c3cfebd767f550 Drop the native child stdin handle.
        fn close_writer(&mut self, w: Self::Writer) {
            drop(w);
        }
        // verus-boundary 90afd076187fe6645d28fed3c187c2a7e23ded635d9f5c482e9fb131a90c7f47 Drop the buffered native child stdout handle.
        fn close_reader(&mut self, r: Self::Reader) {
            drop(r);
        }
        // verus-boundary 5d0c2f443565b0aa3d394dc5730b81e2dd3440a6f584eeda2f56de03a8db6593 Observe Child::wait and return its OS error unchanged.
        fn wait(&mut self, mut child: Self::Child) -> Result<Self::Status> {
            Ok(child.wait()?)
        }
        // verus-boundary 64fef21b7be616e7bd2e4d5325966c6d5d903b2029a80b22a5951348191a41f3 Forward the native exit status observation.
        fn success(status: &Self::Status) -> bool {
            status.success()
        }
        // verus-boundary a8234fc86867ca353916296410d97cc9986a1053256ea053fefcbc4dd313e062 Format the process status with the original error text.
        fn failed(status: Self::Status) -> Self::Error {
            format!(
                "could not observe the protected verification source and its releases ({status})"
            )
            .into()
        }
        // verus-boundary d7dde1d99fabd0d641770dbb719d4392aeedd1d4c904c9f6349f8f9c091508f5 Print the receipt verbatim and convert the byte to the native exit code.
        fn print(&mut self, code: u8, receipt: String) -> Self::Code {
            print!("{receipt}");
            ExitCode::from(code)
        }
    }

    impl super::Installed for Native {
        type Path = PathBuf;
        type Dir = std::path::Path;
        // verus-boundary 03ec6d666e1e9c018f3ab01e27bcc35666d119d9659d2461ad058324479c0d50 Read the current executable path and native OS error.
        fn executable(&self) -> Result<PathBuf> {
            Ok(std::env::current_exe()?)
        }
        // verus-boundary 27758082bb3be9c054234b88429b9dac684eb39c177171649866979a7d6d6dd3 Borrow the parent returned by Path::parent.
        fn parent(path: &PathBuf) -> Option<&Self::Dir> {
            path.parent()
        }
        // verus-boundary 22774b8727d38d932f25d3877fbafdfe0ea38ae03bdb18ec8bc37c4883d59e56 Forward the supplied path suffix to Path::join.
        fn join(bin: &Self::Dir, sub: &str) -> PathBuf {
            bin.join(sub)
        }
        // verus-boundary 86b03d0b939e9efacbcd2482bd08651c76f17b101b8e6222cf1e9b4843b3a14e Borrow the result of Path::to_str without a lossy conversion.
        fn path_text(path: &PathBuf) -> Option<&str> {
            path.to_str()
        }
    }

    impl super::Console for Native {
        // verus-boundary cc8337ed365ff5ed9581218ee5d1cf83fc1524499d772d1a974478e5d88a6f49 Render the supplied prefix and failure as the original JSON line on stdout.
        fn failed_install(&mut self, prefix: &str, e: Self::Error) {
            println!(
                "LEAN_CACHE_INSTALL-BASE {}",
                json!({"status":"failed","reason":format!("{prefix}{e}")})
            );
        }
        type Arg = OsString;
        // verus-boundary 9222a407a3a7412e9d10abe93d3b256d8c24dfaee789a8dcbd8497a20b63309f Read the named native environment value.
        fn value(&self, key: &str) -> Option<Self::Arg> {
            std::env::var_os(key)
        }
        // verus-boundary 5cfba1b042b1de64e555bb09842dadcd856cf98728bfb2878db15ce3f3fc938f Print the supplied usage message to native stderr.
        fn usage(&mut self, msg: &str) {
            eprintln!("{msg}");
        }
        // verus-boundary b9f85f605e2ad37a755ca22fc5dda98d815d3786adfc2db6674676188fcce539 Format the mode and error as the original JSON failure line on stdout.
        fn failed_selection(&mut self, mode: &str, e: Self::Error) {
            println!(
                "LEAN_CACHE_SELECT-BASE {}",
                json!({"status":"failed","reason":format!("{mode}: {e}")})
            );
        }
        // verus-boundary eda16251265cccc9b8c1c579e7eb9e0353110e1fa82790be374c9896eba39390 Convert the supplied byte to a native exit code.
        fn exit(n: u8) -> Self::Code {
            ExitCode::from(n)
        }
    }
    // verus-boundary 249725e76c22ea4bb628d16ec6c251b65e63ef5f12881ea07052ed7acce4d068 Forward the original arguments to packaged_selector with the native environment.
    pub fn select_packaged(args: &[OsString]) -> ExitCode {
        super::packaged_selector(&mut Native, args)
    }

    // verus-boundary 7174586196777c8b26a49781fd7c8394fb7d59ca723a7a3fb59313cc6d908f30 Forward the original arguments and implicit mode to install_base.
    pub fn install(args: &[OsString]) -> ExitCode {
        super::install_base(&mut Native, args, None)
    }
    // verus-boundary e2b3bcf4a909ea420eea47df54c1543fd52b66d2be62fa26a8b1debc0634ae42 Forward the original packaged installer arguments unchanged.
    pub fn install_sparse(args: &[OsString]) -> ExitCode {
        super::packaged_install(&mut Native, args)
    }
    impl super::Argument for OsString {
        // verus-boundary d2c75991f3c88979d025adce18f53d5080d6eb4332a43d8d82219952acaa11e6 Borrow the original OS argument as UTF-8 with OsStr::to_str.
        fn as_text(&self) -> Option<&str> {
            self.to_str()
        }
        // verus-boundary a9314ceec8a0a13b8395298f3053d4e0a4440da55f508a196c542afd9e232d20 Borrow OsString's native encoded bytes without a lossy UTF-8 conversion.
        fn bytes(&self) -> &[u8] {
            self.as_encoded_bytes()
        }
    }
    // verus-boundary 236c39086664ed4b73edf5cb79d461b5f612663e346b4697ee6d72efe816d7c1 Forward marker_status to native stdout and convert its return byte to ExitCode.
    pub fn check_marker(args: &[OsString]) -> ExitCode {
        ExitCode::from(super::marker_status(args, |message| println!("{message}")))
    }

    impl super::Prepare for Native {
        type Cmd = Command;
        type Term = std::process::ExitStatus;
        // verus-boundary 0741b0a6eb09b583b7ea33f1dcf87a53881bd8287312b6cf4b074dc000f12f76 Forward the program name to Command::new.
        fn command(name: &str) -> Command {
            Command::new(name)
        }
        // verus-boundary 3b20c117cdaf05f307a3030677415db71b994a06d6b3dcbbaf2a8f122e212132 Append the supplied arguments via Command::args.
        fn args(c: &mut Command, args: &[&str]) {
            c.args(args);
        }
        // verus-boundary 9abe9ecc01c1267bf7c63d413a9682dab9d6582129f971d668097900d7c101c6 Forward the supplied OS path to Command::arg.
        fn path(c: &mut Command, p: &PathBuf) {
            c.arg(p);
        }
        // verus-boundary 9ea103f63e8b90d1cbffb243a0fbac7c072419997b0be69f1250aebc86f9a09f Observe the separate current_exe lookup for the final argument.
        fn current_exe(&self) -> Result<PathBuf> {
            Ok(std::env::current_exe()?)
        }
        // verus-boundary 98e6474005291851164b1c3b83f23944ea5b30d5b809b33fee88a9cc728253c1 Run Command::status and return the OS result.
        fn status(&mut self, mut cmd: Command) -> Result<Self::Term> {
            Ok(cmd.status()?)
        }
        // verus-boundary c58f19460a7e21f24dc7556bcd29b365aa88ee6cf9de4f0ecf1a0a7adb68c71e Read the native ExitStatus::code.
        fn code(s: &Self::Term) -> Option<i32> {
            s.code()
        }
        // verus-boundary b11f979aba08c3bcf2540d1d193d3778f6aafc97aceca58633eface7fa6d01da Read the bounded Unix signal number, for which 128 plus the signal fits i32.
        fn signal(s: &Self::Term) -> Option<i32> {
            s.signal()
        }
        // verus-boundary c11a7d9a69e2e110829f5e1202af4c2041079ca4874076b7f52e2038e1ba554f Format the supplied command name and error on stderr.
        fn prepare_error(&mut self, name: &str, e: Self::Error) {
            eprintln!("{name}: {e}");
        }
    }

    // verus-boundary 611aa8b1327b697ca936cb31ad70305dd9ba902dc9f82001ed218c87d5f1f7a2 Forward unmodified arguments to prepare_sparse_entry with the native context.
    pub fn prepare_sparse(args: &[OsString]) -> ExitCode {
        super::prepare_sparse_entry(&mut Native, args)
    }

    pub fn prepare_release(args: &[OsString]) -> ExitCode {
        fn run(args: &[OsString]) -> Result<ExitCode> {
            use super::PrepareRoute;
            use std::{env, fs, io};

            let [driver] = args else {
                return Err("usage: prepare-release-compiler DRIVER".into());
            };
            let driver = fs::canonicalize(driver)?;
            let checkout = env::current_dir()?.canonicalize()?;
            let mode = env::var("LEAN_CACHE_MODE").unwrap_or_default();
            let mode = if mode.is_empty() { "production" } else { &mode };
            let verification = mode == "verification";
            let source = if verification {
                let reference = env::var("GITHUB_REF")?;
                let sha = env::var("GITHUB_SHA")?;
                if reference.is_empty() || sha.is_empty() {
                    return Err("verification requires GITHUB_REF and GITHUB_SHA".into());
                }
                Some((reference, sha))
            } else {
                None
            };
            let indexed = env::var_os("LEAN_CACHE_INDEXED").is_some_and(|v| v == "1");
            let configured = env::var_os("LEAN_CACHE_SPARSE_PLAN").is_some_and(|v| !v.is_empty());
            let marked = configured
                || match fs::symlink_metadata(checkout.join(".lake/lean-release-sparse-plan.json"))
                {
                    Ok(_) => true,
                    Err(error) if error.kind() == io::ErrorKind::NotFound => false,
                    Err(error) => return Err(error.into()),
                };
            let profile = driver.join("Meta/verified-release-compiler");
            let mut command = match super::prepare_route(
                marked,
                verification,
                indexed,
                checkout == driver,
                profile.join("mise.toml").is_file(),
            ) {
                PrepareRoute::Sparse => super::sparse_command(&Native, mode)?,
                PrepareRoute::Verified => {
                    let mut command = Command::new("mise");
                    command
                        .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                        .arg("-C")
                        .arg(profile)
                        .args([
                            "exec",
                            "http:trureturing-compiled-judge-runtime",
                            "--",
                            "/usr/bin/env",
                            "-C",
                        ])
                        .arg(&checkout)
                        .args(["trureturing-compiled-judge-runtime", "--host-root"])
                        .arg(&checkout)
                        .arg("prepare-verified-release");
                    command
                }
                PrepareRoute::Publisher => {
                    let mut command = Command::new("bash");
                    command
                        .arg(driver.join("tools/scripts/worktree/lean-cache-publish.sh"))
                        .args([
                            "publish",
                            "--repository",
                            ".",
                            "--mode",
                            mode,
                            "--prepare-only",
                        ]);
                    if let Some((reference, sha)) = source {
                        command
                            .arg("--source-ref")
                            .arg(reference)
                            .arg("--source-commit")
                            .arg(sha);
                    }
                    if indexed {
                        command.arg("--indexed");
                    }
                    command
                }
            };
            Err(command
                .env("FULL_BUILD", "1")
                .env("PYTHONUNBUFFERED", "1")
                .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
                .exec()
                .into())
        }
        run(args).unwrap_or_else(|error| {
            eprintln!("prepare-release-compiler: {error}");
            ExitCode::from(2)
        })
    }

    // verus-boundary 1abfe9f1ea789716af393aa04887317b0791737fac14221bea983b0216e73623 Forward the original selector arguments and scope to select_unpacked.
    pub fn main(args: &[OsString], named: bool) -> ExitCode {
        super::select_unpacked(&mut Native, args, named)
    }

    #[cfg(test)]
    mod tests {
        use super::{Result, select};
        use serde_json::{Value, json};

        #[test]
        fn observer_read_propagates_io_json_and_eof_before_receipt() {
            let mut empty = &b""[..];
            assert_eq!(
                super::result(&mut empty).unwrap_err().to_string(),
                crate::sparse_base::STOPPED
            );
            let mut invalid = &b"\xff\n"[..];
            let err = super::result(&mut invalid).unwrap_err();
            assert_eq!(
                err.downcast_ref::<std::io::Error>().unwrap().kind(),
                std::io::ErrorKind::InvalidData
            );
            let mut malformed = &b"{!\n{\"kind\":\"result\",\"code\":2,\"receipt\":\"later\"}"[..];
            assert!(
                super::result(&mut malformed)
                    .unwrap_err()
                    .is::<serde_json::Error>()
            );
            assert_eq!(
                super::result(&mut malformed).unwrap(),
                (2, "later".to_string())
            );
            let mut other = &b"{\"kind\":\"end\"}\n"[..];
            assert_eq!(
                super::result(&mut other).unwrap_err().to_string(),
                "expected the verification operation receipt"
            );
        }
        #[derive(Default)]
        struct Replies {
            bytes: Vec<u8>,
            flushes: usize,
            fail_write: bool,
            fail_flush: bool,
        }
        impl std::io::Write for Replies {
            fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
                if self.fail_write {
                    return Err(std::io::Error::other("write failed"));
                }
                self.bytes.extend_from_slice(data);
                Ok(data.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                self.flushes += 1;
                if self.fail_flush {
                    return Err(std::io::Error::other("flush failed"));
                }
                Ok(())
            }
        }
        #[test]
        fn observer_flushes_each_command_and_stops_before_reading_after_failure() {
            let next = b"{\"kind\":\"result\",\"code\":0,\"receipt\":\"done\"}\n";
            for fail_write in [true, false] {
                let mut stream=b"{\"kind\":\"source\",\"scope\":\"a\",\"commit\":\"head\"}\n{\"kind\":\"end\"}\n".to_vec();
                stream.extend_from_slice(next);
                let mut input = stream.as_slice();
                let mut replies = Replies {
                    fail_write,
                    fail_flush: true,
                    ..Replies::default()
                };
                let err = select(&mut input, &mut replies, false, false).unwrap_err();
                assert_eq!(input, next);
                assert_eq!(
                    err.to_string(),
                    if fail_write {
                        "write failed"
                    } else {
                        "flush failed"
                    }
                );
                assert_eq!(replies.flushes, usize::from(!fail_write));
                assert_eq!(
                    replies.bytes.as_slice(),
                    if fail_write { &b""[..] } else { &b"miss\n"[..] }
                );
            }
            let mut replies = Replies::default();
            for cmd in ["inspect", "next", "miss"] {
                super::respond(&mut replies, cmd).unwrap();
            }
            assert_eq!(replies.flushes, 3);
            assert_eq!(replies.bytes, b"inspect\nnext\nmiss\n");
        }
        struct Process {
            data: &'static [u8],
            trace: Vec<&'static str>,
            args: Vec<String>,
            output: Vec<u8>,
            failure: &'static str,
        }
        impl Process {
            fn new(data: &'static [u8], failure: &'static str) -> Self {
                Self {
                    data,
                    trace: Vec::new(),
                    args: Vec::new(),
                    output: Vec::new(),
                    failure,
                }
            }
        }
        #[derive(Default)]
        struct Launch {
            args: Vec<String>,
            env: Vec<(String, String)>,
        }
        impl crate::sparse_base::Prepare for Process {
            type Cmd = Launch;
            type Term = (Option<i32>, Option<i32>);
            fn command(name: &str) -> Launch {
                Launch {
                    args: vec![name.to_owned()],
                    ..Launch::default()
                }
            }
            fn args(cmd: &mut Launch, args: &[&str]) {
                cmd.args.extend(args.iter().map(|s| s.to_string()));
            }
            fn path(cmd: &mut Launch, p: &Self::Path) {
                cmd.args.push(p.to_str().unwrap().into());
            }
            fn current_exe(&self) -> Result<Self::Path> {
                if self.failure == "second" {
                    Err("second executable".into())
                } else {
                    Ok("/new/bin/publication".into())
                }
            }
            fn status(&mut self, cmd: Launch) -> Result<Self::Term> {
                self.args = cmd.args;
                self.trace.push("status");
                match self.failure {
                    "status" => Err("status failed".into()),
                    "signal" => Ok((None, Some(9))),
                    "missing" => Ok((None, None)),
                    _ => Ok((Some(7), None)),
                }
            }
            fn code(s: &Self::Term) -> Option<i32> {
                s.0
            }
            fn signal(s: &Self::Term) -> Option<i32> {
                assert!(s.0.is_none());
                s.1
            }
            fn prepare_error(&mut self, name: &str, e: Self::Error) {
                self.trace.push("prepare error");
                self.args.push(format!("{name}: {e}"));
            }
        }
        #[test]
        fn sparse_prepare_preserves_both_executable_reads_and_unix_status() {
            for (failure, code) in [("", 7), ("signal", 137), ("missing", 128), ("status", 2)] {
                let mut p = Process::new(b"", failure);
                assert_eq!(
                    crate::sparse_base::prepare_sparse_entry(&mut p, &["verification".into()]),
                    code
                );
                assert_eq!(
                    &p.args[..9],
                    [
                        "python3",
                        "-I",
                        "-B",
                        "-c",
                        "observer",
                        "prepare",
                        "verification",
                        "/prefix/bin/../lib/publication/tools/scripts/worktree",
                        "/new/bin/publication"
                    ]
                );
                if failure == "status" {
                    assert_eq!(p.args[9], "prepare-sparse-base: status failed");
                    assert_eq!(p.trace, ["status", "prepare error"]);
                } else {
                    assert_eq!(p.trace, ["status"]);
                    assert_eq!(p.args.len(), 9);
                }
            }
        }
        #[test]
        fn sparse_prepare_stops_before_status_on_invalid_mode_or_path() {
            for args in [
                vec![],
                vec!["dev".into()],
                vec!["production".into(), "extra".into()],
            ] {
                let mut p = Process::new(b"", "exe");
                assert_eq!(crate::sparse_base::prepare_sparse_entry(&mut p, &args), 2);
                assert_eq!(p.trace, ["usage"]);
                assert_eq!(p.args, ["usage: prepare-sparse-base MODE"]);
            }
            for (failure, msg) in [
                ("exe", "no executable"),
                ("parent", "missing compiler publication binary directory"),
                ("second", "second executable"),
            ] {
                let mut p = Process::new(b"", failure);
                assert_eq!(
                    crate::sparse_base::prepare_sparse_entry(&mut p, &["production".into()]),
                    2
                );
                assert_eq!(p.trace, ["prepare error"]);
                assert_eq!(p.args, [format!("prepare-sparse-base: {msg}")]);
            }
        }
        impl crate::sparse_base::Console for Process {
            fn failed_install(&mut self, prefix: &str, e: Self::Error) {
                self.trace.push("install error");
                self.args.push(format!("{prefix}{e}"));
            }
            type Arg = std::ffi::OsString;
            fn value(&self, key: &str) -> Option<Self::Arg> {
                assert_eq!(key, "LEAN_CACHE_RELEASE_SPARSE_ONLY");
                match self.failure {
                    "named" => Some("1".into()),
                    "other" => Some("01".into()),
                    _ => None,
                }
            }
            fn usage(&mut self, msg: &str) {
                self.trace.push("usage");
                self.args.push(msg.to_owned());
            }
            fn failed_selection(&mut self, mode: &str, e: Self::Error) {
                self.trace.push("selection error");
                self.args.push(format!("{mode}: {e}"));
            }
            fn exit(n: u8) -> Self::Code {
                n
            }
        }
        #[test]
        fn packaged_selection_rejects_wrong_mode_before_flags_and_preserves_error_prefixes() {
            use crate::sparse_base::{packaged_selector, select_unpacked};
            for args in [vec![], vec!["other".into(), "invalid".into()]] {
                let mut p = Process::new(b"", "exe");
                assert_eq!(packaged_selector(&mut p, &args), 2);
                assert_eq!(p.trace, ["usage"]);
                assert_eq!(
                    p.args,
                    ["usage: select-release-base MODE [--previous-commit-only]"]
                );
            }
            let mut p = Process::new(b"", "exe");
            assert_eq!(packaged_selector(&mut p, &["production".into()]), 2);
            assert_eq!(p.trace, ["selection error"]);
            assert_eq!(p.args, ["production: no executable"]);
            let mut p = Process::new(b"", "exe");
            assert_eq!(select_unpacked(&mut p, &["bad".into()], true), 2);
            assert_eq!(p.trace, ["selection error"]);
            assert_eq!(
                p.args,
                ["verification: Release selectors accept only [--previous-commit-only]"]
            );
        }
        #[test]
        fn packaged_selection_requires_the_exact_sparse_only_environment_value() {
            let bytes=b"{\"kind\":\"source\",\"scope\":\"s\",\"commit\":\"head\"}\n{\"kind\":\"end\"}\n{\"kind\":\"result\",\"code\":0,\"receipt\":\"raw\\n\"}";
            for (env, mode, kind) in [
                ("named", "production", "named"),
                ("other", "verification", "compatible"),
                ("", "production", "compatible"),
            ] {
                let mut p = Process::new(bytes, env);
                assert_eq!(
                    crate::sparse_base::packaged_selector(&mut p, &[mode.into()]),
                    0
                );
                assert_eq!(
                    p.args,
                    [
                        kind,
                        mode,
                        "/prefix/bin/../lib/publication/tools/scripts/worktree"
                    ]
                );
                assert_eq!(p.output, b"miss\n");
                assert_eq!(
                    p.trace,
                    ["spawn", "close stdin", "close stdout", "wait", "print"]
                );
            }
        }
        #[test]
        fn install_validates_text_in_order_before_exact_identity_and_path() {
            use std::ffi::OsString;
            use std::os::unix::ffi::OsStringExt;
            let bad = OsString::from_vec(vec![0xff]);
            let id = OsString::from("a".repeat(40));
            let digest = OsString::from("0".repeat(64));
            for (args, message) in [
                (
                    vec![],
                    "install-verification-base requires TAG PRODUCER MANIFEST_SHA256",
                ),
                (
                    vec![bad.clone(), bad.clone(), bad.clone()],
                    "invalid verification tag",
                ),
                (
                    vec!["".into(), bad.clone(), bad.clone()],
                    "invalid verification producer",
                ),
                (
                    vec!["tag".into(), "a".into(), bad],
                    "invalid verification manifest digest",
                ),
                (
                    vec!["".into(), id.clone(), digest.clone()],
                    "install-base requires an exact Release tag and producer commit",
                ),
                (
                    vec!["tag".into(), "a".repeat(39).into(), digest.clone()],
                    "install-base requires an exact Release tag and producer commit",
                ),
                (
                    vec!["tag".into(), id.clone(), "A".repeat(64).into()],
                    "install-base requires an exact Release tag and producer commit",
                ),
                (
                    vec!["tag".into(), id, "a".repeat(65).into()],
                    "install-base requires an exact Release tag and producer commit",
                ),
            ] {
                for mode in [None, Some("production"), Some("verification")] {
                    let mut p = Process::new(b"", "exe");
                    assert_eq!(crate::sparse_base::install_base(&mut p, &args, mode), 2);
                    let prefix = if mode == Some("production") {
                        ""
                    } else {
                        "verification: "
                    };
                    assert_eq!(p.trace, ["install error"]);
                    assert_eq!(p.args, [format!("{prefix}{message}")]);
                }
            }
        }
        #[test]
        fn packaged_install_sends_exact_tag_and_keeps_producer_and_digest_local() {
            use crate::sparse_base::packaged_install;
            for mode in ["production", "verification"] {
                let mut p = Process::new(
                    b"{\"kind\":\"result\",\"code\":5,\"receipt\":\"raw\\n\"}",
                    "",
                );
                let args = [
                    mode.into(),
                    "release".into(),
                    "1".repeat(40).into(),
                    "f".repeat(64).into(),
                ];
                assert_eq!(packaged_install(&mut p, &args), 5);
                assert_eq!(
                    p.args,
                    [
                        "install",
                        "release",
                        mode,
                        "/prefix/bin/../lib/publication/tools/scripts/worktree"
                    ]
                );
                assert_eq!(
                    p.trace,
                    ["spawn", "close stdin", "close stdout", "wait", "print"]
                );
            }
            let mut p = Process::new(b"", "exe");
            assert_eq!(packaged_install(&mut p, &["other".into()]), 2);
            assert_eq!(
                p.args,
                ["usage: install-sparse-base MODE TAG PRODUCER MANIFEST_SHA256"]
            );
        }
        impl crate::sparse_base::Installed for Process {
            type Path = std::path::PathBuf;
            type Dir = std::path::Path;
            fn executable(&self) -> Result<Self::Path> {
                use std::os::unix::ffi::OsStringExt;
                match self.failure {
                    "exe" => Err("no executable".into()),
                    "parent" => Ok("/".into()),
                    "path" => Ok(std::ffi::OsString::from_vec(b"/\xff/bin".to_vec()).into()),
                    _ => Ok("/prefix/bin/publication".into()),
                }
            }
            fn parent(path: &Self::Path) -> Option<&Self::Dir> {
                path.parent()
            }
            fn join(dir: &Self::Dir, sub: &str) -> Self::Path {
                dir.join(sub)
            }
            fn path_text(path: &Self::Path) -> Option<&str> {
                path.to_str()
            }
        }
        #[test]
        fn selector_validates_flags_before_packaged_path_and_observer_spawn() {
            let empty: &[std::ffi::OsString] = &[];
            for (failure, expected) in [
                ("exe", "no executable"),
                ("parent", "missing compiler publication binary directory"),
                ("path", "invalid installed publication path"),
            ] {
                let mut p = Process::new(b"", failure);
                for args in [
                    vec!["other".into()],
                    vec![
                        "--previous-commit-only".into(),
                        "--previous-commit-only".into(),
                    ],
                ] {
                    let args: Vec<std::ffi::OsString> = args;
                    assert_eq!(
                        crate::sparse_base::run(&mut p, &args, true, Some("production"))
                            .unwrap_err()
                            .to_string(),
                        "Release selectors accept only [--previous-commit-only]"
                    );
                }
                assert_eq!(
                    crate::sparse_base::run(&mut p, empty, true, Some("verification"))
                        .unwrap_err()
                        .to_string(),
                    expected
                );
                assert!(p.trace.is_empty());
            }
        }
        #[test]
        fn selector_forwards_exact_packaged_arguments_and_previous_commit_policy() {
            let bytes=b"{\"kind\":\"source\",\"scope\":\"s\",\"commit\":\"head\"}\n{\"kind\":\"candidate\",\"schema\":\"lean-release-seed-v6\",\"scope\":\"s\",\"producer\":\"head\"}\n{\"kind\":\"result\",\"code\":2,\"receipt\":\"raw\\n\"}";
            let flags = [std::ffi::OsString::from("--previous-commit-only")];
            let mut p = Process::new(bytes, "");
            assert_eq!(
                crate::sparse_base::run(&mut p, &flags, true, Some("verification")).unwrap(),
                2
            );
            assert_eq!(
                p.args,
                [
                    "named",
                    "verification",
                    "/prefix/bin/../lib/publication/tools/scripts/worktree"
                ]
            );
            assert_eq!(p.output, b"next\n");
            let mut p = Process::new(bytes, "exe");
            assert_eq!(
                crate::sparse_base::run(&mut p, &flags[..0], false, None).unwrap(),
                2
            );
            assert_eq!(p.args, ["compatible"]);
            assert_eq!(p.output, b"inspect\n");
        }
        impl super::Observer for Process {
            type Child = ();
            type Writer = Vec<u8>;
            type Reader = &'static [u8];
            type Error = Box<dyn std::error::Error>;
            type Status = bool;
            type Code = u8;
            fn script() -> &'static str {
                "observer"
            }
            fn spawn(
                &mut self,
                program: &str,
                prefix: &[&str],
                mode: &[&str],
            ) -> Result<((), Self::Reader, Self::Writer)> {
                assert_eq!(program, "python3");
                assert_eq!(prefix, ["-I", "-B", "-c", "observer"]);
                self.args = mode.iter().map(|s| s.to_string()).collect();
                self.trace.push("spawn");
                if self.failure == "spawn" {
                    return Err("spawn error".into());
                }
                Ok(((), self.data, Vec::new()))
            }
            fn close_writer(&mut self, w: Vec<u8>) {
                self.trace.push("close stdin");
                self.output = w;
            }
            fn close_reader(&mut self, r: Self::Reader) {
                self.trace.push("close stdout");
                self.data = r;
            }
            fn wait(&mut self, _: ()) -> Result<bool> {
                self.trace.push("wait");
                if self.failure == "wait" {
                    Err("wait error".into())
                } else {
                    Ok(self.failure != "status")
                }
            }
            fn success(status: &bool) -> bool {
                *status
            }
            fn failed(_: bool) -> Self::Error {
                "status error".into()
            }
            fn print(&mut self, code: u8, receipt: String) -> u8 {
                self.trace.push("print");
                assert_eq!(receipt, "raw\n");
                code
            }
        }

        #[test]
        fn observer_prioritizes_child_failure_and_closes_both_pipes_before_wait() {
            for (failure, expected) in [
                ("spawn", "spawn error"),
                ("wait", "wait error"),
                ("status", "status error"),
                ("", crate::sparse_base::STOPPED),
            ] {
                let mut p = Process::new(b"", failure);
                let r = super::observe(
                    &mut p,
                    &["named"],
                    super::Operation::Select {
                        named: true,
                        strict: true,
                    },
                );
                assert_eq!(r.unwrap_err().to_string(), expected);
                assert_eq!(p.args, ["named"]);
                if failure == "spawn" {
                    assert_eq!(p.trace, ["spawn"]);
                } else {
                    assert_eq!(p.trace, ["spawn", "close stdin", "close stdout", "wait"]);
                }
            }
        }
        #[test]
        fn observer_prints_the_original_receipt_only_after_successful_wait() {
            let data=b"{\"kind\":\"manifest\",\"producer\":\"prior\",\"digest\":\"B\"}\n{\"kind\":\"result\",\"code\":9,\"receipt\":\"raw\\n\"}\nremaining";
            for failure in ["status", ""] {
                let mut p = Process::new(data, failure);
                let r = super::observe(
                    &mut p,
                    &["install", "tag"],
                    super::Operation::Install {
                        producer: "prior",
                        digest: "A",
                    },
                );
                assert_eq!(p.args, ["install", "tag"]);
                assert_eq!(p.output, b"reject\n");
                assert_eq!(p.data, b"remaining");
                if failure.is_empty() {
                    assert_eq!(r.unwrap(), 9);
                    assert_eq!(
                        p.trace,
                        ["spawn", "close stdin", "close stdout", "wait", "print"]
                    );
                } else {
                    assert_eq!(r.unwrap_err().to_string(), "status error");
                    assert_eq!(p.trace, ["spawn", "close stdin", "close stdout", "wait"]);
                }
            }
        }
        #[test]
        fn marker_preserves_raw_paths_and_reports_the_workspace_error_first() {
            use std::os::unix::ffi::OsStringExt;
            let path = std::ffi::OsString::from_vec(vec![0xff]);
            let mut args = [
                path.clone(),
                path.clone(),
                "wrong".into(),
                "one".into(),
                "two".into(),
            ];
            let mut message = None;
            assert_eq!(
                crate::sparse_base::marker_status(&args, |s| message = Some(s)),
                2
            );
            assert_eq!(
                message,
                Some("sparse Release plan does not match the target checkout")
            );
            args[1] = std::ffi::OsString::from_vec(vec![0xfe]);
            assert_eq!(
                crate::sparse_base::marker_status(&args, |s| message = Some(s)),
                2
            );
            assert_eq!(
                message,
                Some("sparse Release plan does not belong to this workspace")
            );
            args[1] = path;
            args[2] = "lean-release-sparse-plan-v1".into();
            args[4] = "one".into();
            assert_eq!(crate::sparse_base::marker_status(&args, |_| panic!()), 0);
            assert_eq!(
                crate::sparse_base::marker_status(&args[..4], |_| panic!()),
                2
            );
        }
        #[test]
        fn marker_must_match_the_workspace_schema_and_checkout() {
            for (configured, schema, target, code) in [
                ("", "lean-release-sparse-plan-v1", "head", 0),
                ("marker", "lean-release-sparse-plan-v1", "head", 0),
                ("other", "lean-release-sparse-plan-v1", "head", 2),
                ("marker", "lean-release-sparse-plan-v2", "head", 2),
                ("marker", "lean-release-sparse-plan-v1", "other", 2),
            ] {
                let args = ["marker", configured, schema, "head", target].map(Into::into);
                assert_eq!(
                    super::check_marker(&args),
                    std::process::ExitCode::from(code)
                );
            }
            assert_eq!(super::check_marker(&[]), std::process::ExitCode::from(2));
        }

        fn run(events: &[Value], strict: bool) -> Result<(u8, String, String)> {
            run_with_scope(events, strict, true)
        }

        fn run_with_scope(
            events: &[Value],
            strict: bool,
            named: bool,
        ) -> Result<(u8, String, String)> {
            let mut stream = Vec::new();
            for event in events {
                serde_json::to_writer(&mut stream, event)?;
                stream.push(b'\n');
            }
            let mut commands = Vec::new();
            let (code, result) = select(&mut stream.as_slice(), &mut commands, strict, named)?;
            Ok((code, result, String::from_utf8(commands)?))
        }

        #[test]
        fn installation_limits_early_receipts_to_the_original_stages() {
            let first = json!({"kind":"manifest","producer":"base","digest":"manifest"});
            let inputs = json!({"kind":"install_inputs","schema":"lean-release-seed-v6",
                "native":true,"sparse":true,"verified":true,"expected":"s","actual":"s"});
            let installed = json!({"kind":"sparse","installed":true});
            for (events, expected, err) in [
                (vec![], "", None),
                (
                    vec![first.clone()],
                    "inspect\n",
                    Some("expected protected publisher and Lake inputs"),
                ),
                (
                    vec![first.clone(), inputs.clone()],
                    "inspect\nsparse\n",
                    Some("expected the result of sparse installation"),
                ),
                (
                    vec![first, inputs, installed],
                    "inspect\nsparse\nfinish\n",
                    None,
                ),
            ] {
                for code in [0u8, 2, 9] {
                    let mut bytes = Vec::new();
                    for e in events
                        .iter()
                        .chain([&json!({"kind":"result","code":code,"receipt":"receipt"})])
                    {
                        serde_json::to_writer(&mut bytes, e).unwrap();
                        bytes.push(b'\n');
                    }
                    bytes.extend_from_slice(b"not read\n");
                    let mut input = bytes.as_slice();
                    let mut output = Vec::new();
                    let r = super::installation(&mut input, &mut output, "base", "manifest");
                    if let Some(reason) = err.filter(|_| code != 2) {
                        assert_eq!(r.unwrap_err().to_string(), reason);
                    } else {
                        assert_eq!(r.unwrap(), (code, "receipt".into()));
                    }
                    assert_eq!(input, b"not read\n");
                    assert_eq!(output, expected.as_bytes());
                }
            }
        }
        #[test]
        fn rejected_manifest_stops_on_flush_failure_before_result() {
            let mut input=&b"{\"kind\":\"manifest\",\"producer\":\"other\",\"digest\":\"manifest\"}\n{\"kind\":\"result\",\"code\":0,\"receipt\":\"unread\"}"[..];
            let mut replies = Replies {
                fail_flush: true,
                ..Replies::default()
            };
            assert_eq!(
                super::installation(&mut input, &mut replies, "base", "manifest")
                    .unwrap_err()
                    .to_string(),
                "flush failed"
            );
            assert_eq!(replies.flushes, 1);
            assert_eq!(replies.bytes, b"reject\n");
            assert_eq!(super::result(&mut input).unwrap(), (0, "unread".to_owned()));
        }
        #[test]
        fn install_requires_selected_identity_and_routes_only_compatible_snapshots() {
            let manifest = json!({"kind":"manifest","producer":"base","digest":"manifest"});
            let result = json!({"kind":"result","code":0,"receipt":"final"});
            let failed = json!({"kind":"result","code":2,"receipt":"failure"});
            for (schema, native, requested, verified, actual, sparse_result, commands) in [
                (
                    "lean-release-seed-v6",
                    true,
                    true,
                    true,
                    "lake",
                    Some(true),
                    "inspect\nsparse\nfinish\n",
                ),
                (
                    "lean-release-seed-v6",
                    true,
                    true,
                    true,
                    "lake",
                    Some(false),
                    "inspect\nsparse\nfull\n",
                ),
                (
                    "lean-release-seed-v6",
                    false,
                    true,
                    true,
                    "lake",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v6",
                    true,
                    false,
                    true,
                    "lake",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v5",
                    true,
                    true,
                    true,
                    "lake",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v4",
                    true,
                    true,
                    true,
                    "other",
                    None,
                    "inspect\nfull\n",
                ),
                (
                    "lean-release-seed-v6",
                    true,
                    true,
                    false,
                    "lake",
                    None,
                    "inspect\nmiss\n",
                ),
                (
                    "lean-release-seed-v5",
                    true,
                    true,
                    true,
                    "other",
                    None,
                    "inspect\nmiss\n",
                ),
            ] {
                let mut events = vec![
                    manifest.clone(),
                    json!({"kind":"install_inputs","schema":schema,
                    "verified":verified,"expected":"lake","actual":actual,"native":native,"sparse":requested}),
                ];
                if let Some(installed) = sparse_result {
                    events.push(json!({"kind":"sparse","installed":installed}));
                }
                events.push(result.clone());
                let bytes = events
                    .iter()
                    .map(Value::to_string)
                    .collect::<Vec<_>>()
                    .join("\n");
                let mut output = Vec::new();
                assert_eq!(
                    super::installation(&mut bytes.as_bytes(), &mut output, "base", "manifest")
                        .unwrap()
                        .0,
                    0
                );
                assert_eq!(String::from_utf8(output).unwrap(), commands);
            }
            for (producer, digest) in [("different", "manifest"), ("base", "different")] {
                let bytes = format!("{manifest}\n{failed}\n");
                let mut output = Vec::new();
                assert_eq!(
                    super::installation(&mut bytes.as_bytes(), &mut output, producer, digest)
                        .unwrap()
                        .0,
                    2
                );
                assert_eq!(output, b"reject\n");
            }
        }

        #[test]
        fn general_lookup_accepts_legacy_and_checks_lake_for_indexed_archives() {
            for (schema, verified, actual, expected_command) in [
                ("lean-release-seed-v4", true, "different", "finish"),
                ("lean-release-seed-v4", false, "", "next"),
                ("lean-release-seed-v5", true, "lake", "finish"),
                ("lean-release-seed-v5", true, "different", "next"),
                ("lean-release-seed-v6", true, "lake", "finish"),
            ] {
                let mut events = vec![
                    json!({"kind":"source","scope":"","commit":"head"}),
                    json!({"kind":"candidate","schema":schema,"scope":"a different namespace","producer":"prior"}),
                    json!({"kind":"observed","verified":verified,"expected":"lake","actual":actual}),
                ];
                if expected_command == "next" {
                    events.push(json!({"kind":"end"}));
                }
                events.push(json!({"kind":"result","code":0,"receipt":"finished"}));
                let (code, _, commands) = run_with_scope(&events, true, false).unwrap();
                assert_eq!(code, 0);
                assert_eq!(
                    commands.lines().take(2).collect::<Vec<_>>(),
                    ["inspect", expected_command]
                );
            }
        }

        #[test]
        fn selects_the_first_verified_volume_from_the_named_namespace() {
            let source = "a10e25472bbceb8d3078e923a8969612f0561021";
            let producer = "310894667554b636ea4aea3401f7cb86ab9c91cf";
            let scope = "native31553-310894667554";
            let start = json!({"kind":"source","scope":scope,"commit":source});
            let candidate = |schema, scope, producer| {
                json!({"kind":"candidate","schema":schema,
                                                         "scope":scope,"producer":producer})
            };
            let observed = |verified, actual| json!({"kind":"observed","verified":verified,"expected":"lake","actual":actual});
            let physical = "lean-release-seed-v6";
            let events = [
                start,
                candidate("lean-release-seed-v5", scope, producer),
                candidate(physical, "other", producer),
                candidate(physical, scope, source),
                candidate(physical, scope, producer),
                observed(false, ""),
                candidate(physical, scope, producer),
                observed(true, "different"),
                candidate(physical, scope, producer),
                observed(true, "lake"),
                json!({"kind":"result","code":0,"receipt":"selected previously published fixture"}),
            ];
            let (code, _, commands) = run(&events, true).unwrap();
            assert_eq!(code, 0);
            assert_eq!(
                commands,
                "next\nnext\nnext\ninspect\nnext\ninspect\nnext\ninspect\nfinish\n"
            );
            let same = [
                events[0].clone(),
                events[3].clone(),
                events[9].clone(),
                events[10].clone(),
            ];
            assert_eq!(run(&same, false).unwrap().2, "inspect\nfinish\n");
        }

        #[test]
        fn selection_rejects_interleaved_events_before_later_receipts() {
            let start = json!({"kind":"source","scope":"a","commit":"head"});
            let row = json!({"kind":"candidate","schema":"lean-release-seed-v6","scope":"a","producer":"previous"});
            let end = json!({"kind":"end"});
            let success = json!({"kind":"result","code":0,"receipt":"ok"});
            let failure = json!({"kind":"result","code":2,"receipt":"error"});
            for (events, sent) in [
                (vec![start.clone(), start.clone()], ""),
                (vec![start.clone(), row.clone(), end.clone()], "inspect\n"),
                (
                    vec![start.clone(), row.clone(), success.clone()],
                    "inspect\n",
                ),
                (vec![start.clone(), end.clone(), row.clone()], "miss\n"),
            ] {
                let mut stream = Vec::new();
                for e in events {
                    serde_json::to_writer(&mut stream, &e).unwrap();
                    stream.push(b'\n');
                }
                let later = serde_json::to_vec(&failure).unwrap();
                stream.extend_from_slice(&later);
                let mut input = stream.as_slice();
                let mut output = Vec::new();
                assert_eq!(
                    select(&mut input, &mut output, false, true)
                        .unwrap_err()
                        .to_string(),
                    crate::sparse_base::BAD_STEP
                );
                assert_eq!(output, sent.as_bytes());
                assert_eq!(input, later.as_slice());
            }
            assert_eq!(
                run(&[start.clone(), row, failure.clone()], true).unwrap(),
                (2, "error".into(), "inspect\n".into())
            );
            assert_eq!(
                run(&[start, end, failure], false).unwrap(),
                (2, "error".into(), "miss\n".into())
            );
        }

        #[test]
        fn distinguishes_exhaustion_from_invalid_or_incomplete_observations() {
            let start = json!({"kind":"source","commit":"head","scope":"handoff-38586"});
            let end = json!({"kind":"end"});
            let success = json!({"kind":"result","code":0,"receipt":"miss"});
            let error = json!({"kind":"result","code":2,"receipt":"invalid publisher"});
            assert_eq!(
                run(&[start.clone(), end.clone(), success.clone()], false).unwrap(),
                (0, "miss".into(), "miss\n".into())
            );
            assert_eq!(
                run(&[error], false).unwrap(),
                (2, "invalid publisher".into(), String::new())
            );
            assert!(run(&[success.clone()], false).is_err());
            assert!(run(&[start.clone(), success], false).is_err());
            assert!(run(&[start, end], false).is_err());
        }
    }
}
