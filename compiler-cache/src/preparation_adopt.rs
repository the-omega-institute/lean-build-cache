//! Verify the binding between a preparation, its original workflow and its consumer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_run && same_attempt && dispatched && same_workflow && same_sha && same_branch)))]
fn producer_matches(
    same_run: bool,
    same_attempt: bool,
    dispatched: bool,
    same_workflow: bool,
    same_sha: bool,
    same_branch: bool,
) -> bool {
    same_run && same_attempt && dispatched && same_workflow && same_sha && same_branch
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_id && same_name && live && same_run && same_sha)))]
fn artifact_matches(
    same_id: bool,
    same_name: bool,
    live: bool,
    same_run: bool,
    same_sha: bool,
) -> bool {
    same_id && same_name && live && same_run && same_sha
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 845a931fc752d7e80e0f6865ae75b2e777ea59cc6fd812f30e61fae8820e32e5 Embed the registered Python process source. Archive and transport behavior are outside this Rust proof.
fn transport() -> &'static str {
    include_str!("preparation_adopt.py")
}

pub mod runtime {
    use super::artifact_matches;
    use super::producer_matches;
    #[cfg(not(verus_keep_ghost))]
    use super::transport;
    #[cfg(not(verus_keep_ghost))]
    use crate::pr_preparation::runtime::{check_source, same_id};
    use crate::pr_preparation::source_attempt;
    use crate::pr_preparation::{PrState, pr_state};
    use crate::publication_policy::{commit_id, lowercase_hex};
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::{
        env,
        error::Error,
        ffi::OsString,
        io::{BufRead, BufReader, Write},
        process::{Command, Stdio},
    };
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
    #[cfg(not(verus_keep_ghost))]
    type Outcome<T> = Result<T, Box<dyn Error>>;
    const WORKFLOW: &str = ".github/workflows/lean-cache-publish.yml";

    type Check = Result<(), &'static str>;
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if condition {Ok(())}else{Err(message)},))]
    fn require(condition: bool, message: &'static str) -> Check {
        if condition { Ok(()) } else { Err(message) }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Frame:Sized{
        spec fn boolean(self)->Option<bool>;
        spec fn named(namespace:&str,pr:&str,head:&str)->String;
        fn flag(&self)->(b:Option<bool>) ensures b==self.boolean();
        fn unsigned(&self)->(b:bool) ensures b==self.digits().is_some();
        fn name(namespace:&str,pr:&str,head:&str)->(s:String) ensures s==Self::named(namespace,pr,head);

        spec fn raw(self)->Option<Seq<char>>;
        spec fn digits(self)->Option<Seq<char>>;
        fn identified(&self,expected:&str)->(b:bool)
            ensures b==(self.raw()==Some(expected@)||self.digits()==Some(expected@));

        spec fn reference(repo:&str,workflow:&str,target:&str)->String;
        fn workflow(repo:&str,workflow:&str,target:&str)->(s:String) ensures s==Self::reference(repo,workflow,target);

        spec fn size(self)->Option<usize>;
        spec fn present(self,key:Seq<char>)->bool;
        spec fn at(self,key:Seq<char>)->Self;
        fn count(&self)->(n:Option<usize>) ensures n==self.size();
        fn has(&self,key:&str)->(b:bool) ensures b==self.present(key@);
        fn field<'a>(&'a self,key:&str)->(v:&'a Self) ensures *v==self.at(key@);
        fn equal(&self,other:&Self)->(b:bool) ensures b==(*self==*other);

        spec fn divided(s:&str,sep:char)->Option<(&str,&str)>;
        spec fn suffix<'a>(s:&'a str,prefix:&str)->Option<&'a str>;
        fn split(s:&str,sep:char)->(r:Option<(&str,&str)>) ensures r==Self::divided(s,sep);
        fn strip<'a>(s:&'a str,prefix:&str)->(r:Option<&'a str>) ensures r==Self::suffix(s,prefix);
        spec fn property(&self,key:Seq<char>)->Option<&str>;
        fn string<'a>(&'a self,key:&str)->(r:Option<&'a str>) ensures r==self.property(key@);
    }
    spec fn content<V:Frame>(value:&V,key:Seq<char>)->&str{
        match value.property(key){Some(s)=>s,None=>""}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Frame {
        fn flag(&self) -> Option<bool>;
        fn unsigned(&self) -> bool;
        fn name(namespace: &str, pr: &str, head: &str) -> String;
        fn identified(&self, expected: &str) -> bool;
        fn workflow(repo: &str, workflow: &str, target: &str) -> String;
        fn count(&self) -> Option<usize>;
        fn has(&self, key: &str) -> bool;
        fn field<'a>(&'a self, key: &str) -> &'a Self;
        fn equal(&self, other: &Self) -> bool;
        fn split(s: &str, sep: char) -> Option<(&str, &str)>;
        fn strip<'a>(s: &'a str, prefix: &str) -> Option<&'a str>;
        fn string<'a>(&'a self, key: &str) -> Option<&'a str>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Frame for Value {
        // verus-boundary 74d2aedb16e63d9d4e8d43ada2b0735508dc335e3f90f3259299258864bbfe25 Project the native JSON boolean without coercion.
        fn flag(&self) -> Option<bool> {
            self.as_bool()
        }
        // verus-boundary eff023eb26f532e9dc03864cb571529aca92b08bd6a82ac35beb0487a0ca0116 Use the native unsigned JSON number test, with a decimal representation exactly for u64 values.
        fn unsigned(&self) -> bool {
            self.is_u64()
        }
        // verus-boundary 6f39139f26e6f63d978702a49c597174b17a6a7f9c144726be32c52d753c0681 Format the namespace, PR and head with literal hyphens using native strings.
        fn name(namespace: &str, pr: &str, head: &str) -> String {
            format!("{namespace}-{pr}-{head}")
        }
        // verus-boundary cea9c20e0c25fe523ba318a20cb35a37fd6a9f42644e9fc4a26222931be4e9d6 Forward to pr_preparation::runtime::same_id for exact string or decimal u64 identity.
        fn identified(&self, expected: &str) -> bool {
            same_id(self, expected)
        }
        // verus-boundary 643be37d145b5c5423008280ecc9359dc26486c9b898b253a1654b502ccae938 Format the native repository, workflow and target as repository/workflow@target.
        fn workflow(repo: &str, workflow: &str, target: &str) -> String {
            format!("{repo}/{workflow}@{target}")
        }
        // verus-boundary 2a3f2e8c899903731b477b5525c834991115bb8692e05289234240be0d473e80 Project the native JSON object length, or None for any other value.
        fn count(&self) -> Option<usize> {
            self.as_object().map(|o| o.len())
        }
        // verus-boundary f418d075fef5b0e0cf79d6666a3d3ca309ec5553eef0475d03d260bacbcef729 Use native JSON key presence, including explicit null.
        fn has(&self, key: &str) -> bool {
            self.get(key).is_some()
        }
        // verus-boundary 3fda317d82ca64cc3f51543a1659a0a958101109a76228b56d96f22318253150 Borrow the native JSON index result, including null for absent keys.
        fn field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary 6a9400ee85146b41c7c89b0dc30db076360cfaf8d854b112ad4eccdb3b9cce4f Use native JSON equality without converting field types.
        fn equal(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary 95923c37e813ef53b2ba836711bb6b69862a607d782ca09a0bf111366d602426 Use the native string split at the first matching scalar, preserving both substrings.
        fn split(s: &str, sep: char) -> Option<(&str, &str)> {
            s.split_once(sep)
        }
        // verus-boundary 0dc2571382d8fa6034ffc2a9d3c2658d6478c8f346e1344c48ee1c193dbe023b Return the native suffix only when the entire given prefix matches.
        fn strip<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
            s.strip_prefix(prefix)
        }
        // verus-boundary 29ba0d44c2880831d7db839a08b1d5dbd83c65b0ba5bfbc0c917f6c5d9f071ba Use the native JSON string projection. Missing and non-string fields yield None.
        fn string<'a>(&'a self, key: &str) -> Option<&'a str> {
            self[key].as_str()
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==content(value,key@),))]
    fn text<'a, V: Frame>(value: &'a V, key: &str) -> &'a str {
        match value.string(key) {
            Some(s) => s,
            None => "",
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn positive(bytes:Seq<u8>)->bool{
        bytes.len()>0 && bytes[0]!=48 && forall|j:int|0<=j<bytes.len()==>48<=#[trigger]bytes[j]<=57
    }
    spec fn valid_part(bytes:Seq<u8>)->bool{
        bytes.len()>0 && forall|j:int|0<=j<bytes.len()==>
           (48<=#[trigger]bytes[j]<=57||97<=bytes[j]<=122||bytes[j]==95)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==positive(value.spec_bytes()),))]
    fn positive_id(value: &str) -> bool {
        let bytes = value.as_bytes();
        if bytes.is_empty() || bytes[0] == b'0' {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bytes@==value.spec_bytes(),0<bytes.len(),bytes[0]!=48,i<=bytes.len(),
                forall|j:int|0<=j<i==>48<=#[trigger]bytes@[j]<=57,
            decreases bytes.len()-i,
        ))]
        while i < bytes.len() {
            if bytes[i] < b'0' || bytes[i] > b'9' {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_part(value.spec_bytes()),))]
    fn platform_part(value: &str) -> bool {
        let bytes = value.as_bytes();
        if bytes.is_empty() {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bytes@==value.spec_bytes(),0<bytes.len(),i<=bytes.len(),
                forall|j:int|0<=j<i==>(48<=#[trigger]bytes@[j]<=57||97<=bytes@[j]<=122||bytes@[j]==95),
            decreases bytes.len()-i,
        ))]
        while i < bytes.len() {
            let b = bytes[i];
            if !(b'0' <= b && b <= b'9' || b'a' <= b && b <= b'z' || b == b'_') {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn hex(bytes:Seq<u8>,size:int)->bool{
        bytes.len()==size && forall|j:int|0<=j<bytes.len()==>
           (48<=#[trigger]bytes[j]<=57||97<=bytes[j]<=102)
    }
    spec fn native<V:Frame>(value:&V)->bool{
        &&& V::divided(content(value,"partition"@),'/') matches Some((rev,part))
            && V::divided(part,'-') matches Some((os,arch))
            && hex(rev.spec_bytes(),40)
            && valid_part(os.spec_bytes()) && valid_part(arch.spec_bytes())
        &&& V::suffix(content(value,"elan_key"@),"elan-pinned-") matches Some(key)
            && V::divided(key,'-') matches Some((o,rest))
            && V::divided(rest,'-') matches Some((a,hash))
            && valid_part(o.spec_bytes()) && valid_part(a.spec_bytes()) && hex(hash.spec_bytes(),64)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==native(value),))]
    fn native_identity<V: Frame>(value: &V) -> bool {
        let Some((rev, part)) = V::split(text(value, "partition"), '/') else {
            return false;
        };
        let Some((os, arch)) = V::split(part, '-') else {
            return false;
        };
        let Some(key) = V::strip(text(value, "elan_key"), "elan-pinned-") else {
            return false;
        };
        let Some((o, rest)) = V::split(key, '-') else {
            return false;
        };
        let Some((a, hash)) = V::split(rest, '-') else {
            return false;
        };
        // The digest alphabet excludes any further delimiter.
        platform_part(o)
            && platform_part(a)
            && lowercase_hex(hash.as_bytes(), 64)
            && commit_id(rev.as_bytes())
            && platform_part(os)
            && platform_part(arch)
    }

    const BAD_FIELDS: &str = "invalid preparation identity fields";
    const MISMATCH: &str = "preparation PR/head/target mismatch";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn fields<V:Frame>(v:V)->bool{
        v.size()==Some(4usize)&&v.present("source"@)&&v.present("runtime"@)&&v.present("partition"@)&&v.present("elan_key"@)
    }
    spec fn same_context<V:Frame>(source:V,context:V)->bool{
        source.at("repository"@)==context.at("repository"@)&&source.at("pr"@)==context.at("pr"@)
            &&source.at("head"@)==context.at("head"@)&&source.at("target_ref"@)==context.at("target_ref"@)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if fields(*value){Ok(())}else{Err(BAD_FIELDS)},))]
    fn check_fields<V: Frame>(value: &V) -> Check {
        require(
            value.count() == Some(4)
                && value.has("source")
                && value.has("runtime")
                && value.has("partition")
                && value.has("elan_key"),
            BAD_FIELDS,
        )
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if same_context(*source,*context){Ok(())}else{Err(MISMATCH)},))]
    fn check_context<V: Frame>(source: &V, context: &V) -> Check {
        require(
            source
                .field("repository")
                .equal(context.field("repository"))
                && source.field("pr").equal(context.field("pr"))
                && source.field("head").equal(context.field("head"))
                && source
                    .field("target_ref")
                    .equal(context.field("target_ref")),
            MISMATCH,
        )
    }

    const BAD_RUNTIME: &str = "invalid producer runtime identity";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn runtime_identity<V:Frame>(rt:&V,source:&V)->bool{
        let location=V::reference(content(source,"repository"@),WORKFLOW,content(source,"target_ref"@));
        rt.size()==Some(6usize)&&rt.present("ref"@)&&rt.present("sha"@)&&rt.present("workflow_ref"@)
            &&rt.present("workflow_sha"@)&&rt.present("run"@)&&rt.present("attempt"@)
            &&rt.at("ref"@)==source.at("target_ref"@)&&rt.at("sha"@)==rt.at("workflow_sha"@)
            &&hex(content(rt,"sha"@).spec_bytes(),40)
            &&positive(content(rt,"run"@).spec_bytes())&&positive(content(rt,"attempt"@).spec_bytes())
            &&(rt.property("workflow_ref"@) matches Some(t) && t@==location@)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if runtime_identity(rt,source){Ok(())}else{Err(BAD_RUNTIME)},))]
    fn check_runtime<V: Frame>(rt: &V, source: &V) -> Check {
        let workflow = V::workflow(
            text(source, "repository"),
            WORKFLOW,
            text(source, "target_ref"),
        );
        require(
            rt.count() == Some(6)
                && rt.has("ref")
                && rt.has("sha")
                && rt.has("workflow_ref")
                && rt.has("workflow_sha")
                && rt.has("run")
                && rt.has("attempt")
                && rt.field("ref").equal(source.field("target_ref"))
                && rt.field("sha").equal(rt.field("workflow_sha"))
                && commit_id(text(rt, "sha").as_bytes())
                && positive_id(text(rt, "run"))
                && positive_id(text(rt, "attempt"))
                && match rt.string("workflow_ref") {
                    Some(s) => s == workflow.as_str(),
                    None => false,
                },
            BAD_RUNTIME,
        )
    }

    const BAD_NATIVE: &str = "invalid preparation native identity";
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Host:Sized{
        type V:Frame;
        type Error;
        spec fn read(self,key:Seq<char>)->(Self,Result<String,Self::Error>);
        fn variable(&mut self,key:&str)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).read(key@);
        spec fn message(s:&str)->Self::Error;
        spec fn validated(self,value:Self::V)->(Self,Result<(),Self::Error>);
        fn reject(s:&'static str)->(e:Self::Error) ensures e==Self::message(s);
        fn validate(&mut self,value:&Self::V)->(r:Result<(),Self::Error>)
            ensures (*final(self),r)==old(self).validated(*value);
    }

    spec fn identity_result<H:Host>(io:H,value:&H::V,context:&H::V)->(H,Result<(),H::Error>){
        let source=value.at("source"@);
        if !fields(*value){(io,Err(H::message(BAD_FIELDS)))}
        else {
            let (next,r)=io.validated(source);
            (next,match r{
                Err(e)=>Err(e),
                Ok(())=>if !same_context(source,*context){Err(H::message(MISMATCH))}
                    else if !native(value){Err(H::message(BAD_NATIVE))}
                    else if !runtime_identity(&value.at("runtime"@),&source){Err(H::message(BAD_RUNTIME))}
                    else{Ok(())},
            })
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Host {
        fn variable(&mut self, key: &str) -> Result<String, Self::Error>;
        type V: Frame;
        type Error;
        fn reject(s: &'static str) -> Self::Error;
        fn validate(&mut self, value: &Self::V) -> Result<(), Self::Error>;
    }
    #[cfg(not(verus_keep_ghost))]
    struct Native;
    #[cfg(not(verus_keep_ghost))]
    impl Host for Native {
        // verus-boundary 63846f142fe9f2116d7f46db21f0399ee8b36fce3661f22aee6ab3895ee93a71 Read the requested Unicode environment value or propagate its native lookup error.
        fn variable(&mut self, key: &str) -> Outcome<String> {
            Ok(env::var(key)?)
        }
        type V = Value;
        type Error = Box<dyn Error>;
        // verus-boundary bec3c97e11864712af9ae8494e866e1c7e0a088d885ca8e79ebecd21c6d5328f Convert the original static diagnostic to a boxed native error.
        fn reject(s: &'static str) -> Self::Error {
            s.into()
        }
        // verus-boundary 5b1048c3144d78f612ee15f14cec87884a3525ff601c9ff71d7c47c6ad023387 Forward the source unchanged to pr_preparation::runtime::check_source and propagate its result. Native Git observations remain external.
        fn validate(&mut self, value: &Value) -> Outcome<()> {
            check_source(value)
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(io),r)==identity_result(*old(io),value,context),
    ))]
    fn identity<H: Host>(io: &mut H, value: &H::V, context: &H::V) -> Result<(), H::Error> {
        if let Err(e) = check_fields(value) {
            return Err(H::reject(e));
        }
        let source = value.field("source");
        io.validate(source)?;
        if let Err(e) = check_context(source, context) {
            return Err(H::reject(e));
        }
        if !native_identity(value) {
            return Err(H::reject(BAD_NATIVE));
        }
        if let Err(e) = check_runtime(value.field("runtime"), source) {
            return Err(H::reject(e));
        }
        Ok(())
    }

    const BAD_PRODUCER: &str = "preparation producer attempt identity differs";
    const BAD_ATTEMPT: &str = "source run does not bind the PR head and workflow";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn identified<V:Frame>(v:V,expected:&str)->bool{
        v.raw()==Some(expected@)||v.digits()==Some(expected@)
    }
    spec fn exact<V:Frame>(v:&V,key:Seq<char>,expected:&str)->bool{
        v.property(key) matches Some(t) && t@==expected@
    }
    spec fn branch_of<V:Frame>(source:&V)->&str{
        match V::suffix(content(source,"target_ref"@),"refs/heads/"){Some(s)=>s,None=>""}
    }
    spec fn producer_ok<V:Frame>(facts:&V)->bool{
        let rt=facts.at("runtime"@);
        let run=facts.at("producer"@);
        identified(run.at("id"@),content(&rt,"run"@))&&identified(run.at("run_attempt"@),content(&rt,"attempt"@))
            &&exact(&run,"event"@,"workflow_dispatch")&&exact(&run,"path"@,WORKFLOW)
            &&run.at("head_sha"@)==rt.at("sha"@)
            &&exact(&run,"head_branch"@,branch_of(&facts.at("source"@)))
    }
    spec fn attempt_ok<V:Frame>(facts:&V)->bool{
        let source=facts.at("source"@);
        let run=facts.at("attempt"@);
        identified(run.at("id"@),content(&source,"source_run"@))
            &&identified(run.at("run_attempt"@),content(&source,"source_attempt"@))
            &&exact(&run,"event"@,"pull_request")&&exact(&run,"path"@,WORKFLOW)
            &&run.at("head_sha"@)==source.at("head"@)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(b=>ensures b==exact(v,key@,expected),))]
    fn matches_text<V: Frame>(v: &V, key: &str, expected: &str) -> bool {
        match v.string(key) {
            Some(t) => t == expected,
            None => false,
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(s=>ensures s==branch_of(source),))]
    fn branch<V: Frame>(source: &V) -> &str {
        match V::strip(text(source, "target_ref"), "refs/heads/") {
            Some(s) => s,
            None => "",
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if producer_ok(facts){Ok(())}else{Err(BAD_PRODUCER)},))]
    fn producer<V: Frame>(facts: &V) -> Check {
        let run = facts.field("producer");
        let rt = facts.field("runtime");
        require(
            producer_matches(
                run.field("id").identified(text(rt, "run")),
                run.field("run_attempt").identified(text(rt, "attempt")),
                matches_text(run, "event", "workflow_dispatch"),
                matches_text(run, "path", WORKFLOW),
                run.field("head_sha").equal(rt.field("sha")),
                matches_text(run, "head_branch", branch(facts.field("source"))),
            ),
            BAD_PRODUCER,
        )
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if attempt_ok(facts){Ok(())}else{Err(BAD_ATTEMPT)},))]
    fn attempt<V: Frame>(facts: &V) -> Check {
        let run = facts.field("attempt");
        let source = facts.field("source");
        require(
            source_attempt(
                run.field("id").identified(text(source, "source_run")),
                run.field("run_attempt")
                    .identified(text(source, "source_attempt")),
                matches_text(run, "event", "pull_request"),
                run.field("head_sha").equal(source.field("head")),
                matches_text(run, "path", WORKFLOW),
            ),
            BAD_ATTEMPT,
        )
    }

    const BAD_ARTIFACT: &str = "artifact is expired or does not bind the producer run";
    const ACCEPTED: &str = "accepted";
    const NOT_READY: &str = "not-ready";
    type Admission = Result<&'static str, &'static str>;
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn inspected<V:Frame>(facts:&V)->Admission{
        let src=facts.at("source"@);
        let rt=facts.at("runtime"@);
        let producer=facts.at("producer"@);
        let detail=facts.at("detail"@);
        let run=detail.at("workflow_run"@);
        let namespace=if facts.at("sharded"@).boolean()==Some(true){"lean-pr-preparation-shards-v1"}else{"lean-pr-preparation"};
        let name=V::named(namespace,content(&src,"pr"@),content(&src,"head"@));
        if detail.at("id"@).digits().is_none()||detail.at("id"@)!=facts.at("artifact"@).at("id"@)
            ||!(detail.property("name"@) matches Some(t) && t@==name@)||detail.at("expired"@).boolean()!=Some(false)
            ||!identified(run.at("id"@),content(&rt,"run"@))||run.at("head_sha"@)!=rt.at("sha"@){
            Err(BAD_ARTIFACT)
        }else if exact(&producer,"status"@,"completed")&&exact(&producer,"conclusion"@,"success"){
            Ok(ACCEPTED)
        }else{Ok(NOT_READY)}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==inspected(facts),))]
    fn artifact<V: Frame>(facts: &V) -> Admission {
        let source = facts.field("source");
        let rt = facts.field("runtime");
        let detail = facts.field("detail");
        let namespace = if facts.field("sharded").flag() == Some(true) {
            "lean-pr-preparation-shards-v1"
        } else {
            "lean-pr-preparation"
        };
        let name = V::name(namespace, text(source, "pr"), text(source, "head"));
        let run = detail.field("workflow_run");
        let id = detail.field("id");
        require(
            artifact_matches(
                id.unsigned() && id.equal(facts.field("artifact").field("id")),
                matches_text(detail, "name", name.as_str()),
                detail.field("expired").flag() == Some(false),
                run.field("id").identified(text(rt, "run")),
                run.field("head_sha").equal(rt.field("sha")),
            ),
            BAD_ARTIFACT,
        )?;
        let producer = facts.field("producer");
        if !matches_text(producer, "status", "completed")
            || !matches_text(producer, "conclusion", "success")
        {
            return Ok(NOT_READY);
        }
        Ok(ACCEPTED)
    }

    const FOREIGN: &str = "foreign source repository";
    const WRONG_NUMBER: &str = "source PR identity differs";
    const CHANGED: &str = "PR head or target changed, or PR is no longer open";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn pull_result<H:Host>(io:H,facts:&H::V)->(H,Result<(),H::Error>){
        let src=facts.at("source"@);
        let pr=facts.at("pr"@);
        let number=pr.at("number"@);
        let base=pr.at("base"@);
        let (next,repo)=io.read("GITHUB_REPOSITORY"@);
        (next,match repo{
            Err(e)=>Err(e),
            Ok(r)=>if !(src.property("repository"@) matches Some(s) && s@==r@){
                Err(H::message(FOREIGN))
            }else if number.digits().is_none()||!identified(number,content(&src,"pr"@)){
                Err(H::message(WRONG_NUMBER))
            }else if pr.at("head"@).at("sha"@)==src.at("head"@)
                && exact(&base,"ref"@,branch_of(&src))
                && base.at("repo"@).at("full_name"@)==src.at("repository"@)
                && (exact(&pr,"state"@,"open")
                    ||(facts.at("merged"@).boolean()==Some(true)&&pr.at("merged"@).boolean()==Some(true))){
                Ok(())
            }else{Err(H::message(CHANGED))},
        })
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==pull_result(*old(io),facts),))]
    fn pull<H: Host>(io: &mut H, facts: &H::V) -> Result<(), H::Error> {
        let source = facts.field("source");
        let pr = facts.field("pr");
        let repo = io.variable("GITHUB_REPOSITORY")?;
        if !matches_text(source, "repository", repo.as_str()) {
            return Err(H::reject(FOREIGN));
        }
        let number = pr.field("number");
        if !number.unsigned() || !number.identified(text(source, "pr")) {
            return Err(H::reject(WRONG_NUMBER));
        }
        let base = pr.field("base");
        let state = pr_state(
            matches_text(pr, "state", "open"),
            pr.field("merged").flag() == Some(true),
            facts.field("merged").flag() == Some(true),
            true,
            pr.field("head").field("sha").equal(source.field("head")),
            matches_text(base, "ref", branch(source)),
            base.field("repo")
                .field("full_name")
                .equal(source.field("repository")),
        );
        match state {
            PrState::Eligible => Ok(()),
            _ => Err(H::reject(CHANGED)),
        }
    }

    const UNKNOWN: &str = "unknown preparation observation";
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn admitted<H:Host>(io:H,facts:&H::V)->(H,Result<&'static str,H::Error>){
        let op=content(facts,"operation"@);
        if op@=="artifact"@ {
            (io,match inspected(facts){Ok(status)=>Ok(status),Err(e)=>Err(H::message(e))})
        }else{
            let (next,r)=if op@=="identity"@{
                identity_result(io,&facts.at("value"@),&facts.at("context"@))
            }else if op@=="pr"@{
                pull_result(io,facts)
            }else if op@=="producer"@ {
                (io,if producer_ok(facts){Ok(())}else{Err(H::message(BAD_PRODUCER))})
            }else if op@=="source-attempt"@{
                (io,if attempt_ok(facts){Ok(())}else{Err(H::message(BAD_ATTEMPT))})
            }else{(io,Err(H::message(UNKNOWN)))};
            (next,match r{Ok(())=>Ok(ACCEPTED),Err(e)=>Err(e)})
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==admitted(*old(io),facts),))]
    fn admit<H: Host>(io: &mut H, facts: &H::V) -> Result<&'static str, H::Error> {
        let operation = text(facts, "operation");
        if operation == "identity" {
            identity(io, facts.field("value"), facts.field("context"))?;
        } else if operation == "producer" {
            if let Err(e) = producer(facts) {
                return Err(H::reject(e));
            }
        } else if operation == "artifact" {
            return match artifact(facts) {
                Ok(status) => Ok(status),
                Err(e) => Err(H::reject(e)),
            };
        } else if operation == "pr" {
            pull(io, facts)?;
        } else if operation == "source-attempt" {
            if let Err(e) = attempt(facts) {
                return Err(H::reject(e));
            }
        } else {
            return Err(H::reject(UNKNOWN));
        }
        Ok(ACCEPTED)
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString]) -> Outcome<bool> {
        let mut child = Command::new("python3")
            .args(["-I", "-B", "-c", transport()])
            .arg(env::current_exe()?)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().unwrap();
        let output = child.stdout.take().unwrap();
        let exchange = (|| -> Outcome<()> {
            for line in BufReader::new(output).lines() {
                let frame: Value = serde_json::from_str(&line?)?;
                if let Some(log) = frame["log"].as_str() {
                    print!("{log}");
                    std::io::stdout().flush()?;
                    continue;
                }
                let facts = frame
                    .get("observation")
                    .ok_or("invalid preparation observation")?;
                let reply = match admit(&mut Native, facts) {
                    Ok(status) => json!({"status":status}),
                    Err(error) => json!({"error":error.to_string()}),
                };
                crate::observer_io::send(&mut input, &reply)?;
            }
            Ok(())
        })();
        drop(input);
        let completed = child.wait()?;
        exchange?;
        Ok(completed.success())
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn positive_identifiers_are_unbounded_ascii_decimals_without_a_leading_zero() {
            for good in ["1", "10", "900", "18446744073709551616"] {
                assert!(positive_id(good));
            }
            for bad in [
                "", "0", "00", "09", " 1", "+1", "1\n", "1２", "1.0", "1:", "/1",
            ] {
                assert!(!positive_id(bad));
            }
        }
        #[test]
        fn platform_fields_allow_lowercase_digits_and_underscores_only() {
            for good in ["0", "_", "z", "aarch64", "x86_64", "1_2_3"] {
                assert!(platform_part(good));
            }
            for bad in ["", "x86-64", "a/b", "A", "arm64 ", "é", "z.", "a\n"] {
                assert!(!platform_part(bad));
            }
        }
        #[test]
        fn text_keeps_strings_verbatim_and_uses_empty_only_for_absent_or_non_text_fields() {
            let fact = json!({"a":" 01 ","b":1,"c":true,"d":["d"],"e":null,"f":{}});
            assert_eq!(text(&fact, "a"), " 01 ");
            for key in ["b", "c", "d", "e", "f", "g"] {
                assert_eq!(text(&fact, key), "");
            }
            assert_eq!(text(&Value::Null, "x"), "");
        }
        #[test]
        fn required_observations_preserve_the_supplied_diagnostic() {
            assert_eq!(require(true, "not returned"), Ok(()));
            assert_eq!(require(false, "original cause\n"), Err("original cause\n"));
        }
        fn platform() -> Value {
            json!({"partition":format!("{}/linux-x86_64","0".repeat(40)),
                "elan_key":format!("elan-pinned-macos-arm64-{}","ab".repeat(32))})
        }
        #[test]
        fn native_identity_checks_both_shapes_without_requiring_identical_platforms() {
            let mut v = platform();
            assert!(native_identity(&v));
            for part in [
                "",
                "linux",
                "-arm64",
                "macOS-arm64",
                "a-b-c",
                "os-",
                "os-arch/other",
            ] {
                v["partition"] = json!(format!("{}/{part}", "a".repeat(40)));
                assert!(!native_identity(&v));
            }
            for rev in ["a".repeat(39), "a".repeat(41), "A".repeat(40)] {
                v["partition"] = json!(format!("{rev}/x-y"));
                assert!(!native_identity(&v));
            }
        }
        #[test]
        fn elan_key_needs_the_exact_prefix_two_components_and_one_lowercase_digest() {
            let mut v = platform();
            for prefix in [
                "elan-Pinned-a-b-",
                "elan-pinned-a-",
                "elan-pinned--b-",
                "elan-pinned-a--",
                "elan-pinned-a-b-c-",
                "elan-pinned-a-B-",
            ] {
                v["elan_key"] = json!(format!("{prefix}{}", "0".repeat(64)));
                assert!(!native_identity(&v));
            }
            for bad in [
                "a".repeat(63),
                "a".repeat(65),
                "0".repeat(63) + "-",
                "A".repeat(64),
                "a".repeat(64) + "-",
            ] {
                v["elan_key"] = json!(format!("elan-pinned-a-b-{bad}"));
                assert!(!native_identity(&v));
            }
        }
        #[test]
        fn identity_requires_exactly_the_four_keys_before_reading_a_source() {
            let v = json!({"source":null,"runtime":null,"partition":false,"elan_key":""});
            assert_eq!(check_fields(&v), Ok(()));
            for field in ["source", "runtime", "partition", "elan_key"] {
                let mut missing = v.clone();
                missing.as_object_mut().unwrap().remove(field);
                assert_eq!(
                    check_fields(&missing),
                    Err("invalid preparation identity fields")
                );
                missing["other"] = json!(1);
                assert_eq!(check_fields(&missing), Err(BAD_FIELDS));
            }
            let mut extra = v;
            extra["other"] = json!(true);
            assert_eq!(check_fields(&extra), Err(BAD_FIELDS));
            assert_eq!(check_fields(&json!([0, 0, 0, 0])), Err(BAD_FIELDS));
        }
        #[test]
        fn context_matches_only_repository_pr_head_and_target_without_coercion() {
            let source = json!({"repository":"Org/A","pr":"17","head":"abc","target_ref":"refs/heads/dev","base":"old"});
            let mut context = source.clone();
            context["base"] = json!("new");
            context["merged"] = json!(true);
            assert_eq!(check_context(&source, &context), Ok(()));
            for field in ["repository", "pr", "head", "target_ref"] {
                let mut other = context.clone();
                other[field] = json!(17);
                assert_eq!(
                    check_context(&source, &other),
                    Err("preparation PR/head/target mismatch")
                );
            }
        }
        fn source() -> Value {
            json!({"repository":"Org/repo","pr":"7","head":"x","target_ref":"refs/heads/dev"})
        }
        fn runtime() -> Value {
            json!({"ref":"refs/heads/dev","run":"18446744073709551616","attempt":"4","sha":"0".repeat(40),
            "workflow_sha":"0".repeat(40),"workflow_ref":"Org/repo/.github/workflows/lean-cache-publish.yml@refs/heads/dev"})
        }
        #[test]
        fn runtime_uses_exactly_six_fields_and_the_original_workflow_reference() {
            let rt = runtime();
            let src = source();
            assert_eq!(check_runtime(&rt, &src), Ok(()));
            for key in [
                "ref",
                "sha",
                "workflow_ref",
                "workflow_sha",
                "run",
                "attempt",
            ] {
                let mut other = rt.clone();
                other.as_object_mut().unwrap().remove(key);
                other["unexpected"] = json!(false);
                assert_eq!(
                    check_runtime(&other, &src),
                    Err("invalid producer runtime identity")
                );
            }
            let mut other = rt.clone();
            other["extra"] = Value::Null;
            assert_eq!(check_runtime(&other, &src), Err(BAD_RUNTIME));
            for key in ["repository", "target_ref"] {
                let mut wrong = src.clone();
                wrong[key] = json!("different");
                assert_eq!(check_runtime(&rt, &wrong), Err(BAD_RUNTIME));
            }
        }
        #[test]
        fn runtime_binds_both_commits_and_requires_positive_string_ids() {
            let src = source();
            for (key, value) in [
                ("run", json!(1)),
                ("attempt", json!("02")),
                ("run", json!("0")),
                ("ref", json!("dev")),
                ("sha", json!("a".repeat(40))),
                ("workflow_sha", json!("1".repeat(40))),
                ("workflow_ref", json!("wrong")),
            ] {
                let mut rt = runtime();
                rt[key] = value;
                assert_eq!(check_runtime(&rt, &src), Err(BAD_RUNTIME));
            }
            let mut rt = runtime();
            rt["sha"] = json!("A".repeat(40));
            rt["workflow_sha"] = rt["sha"].clone();
            assert_eq!(check_runtime(&rt, &src), Err(BAD_RUNTIME));
        }
        #[derive(Default)]
        struct Mock {
            seen: Vec<Value>,
            fail: bool,
        }
        impl Host for Mock {
            fn variable(&mut self, key: &str) -> Result<String, Self::Error> {
                self.seen.push(json!(key));
                if self.fail {
                    Err("env unavailable")
                } else {
                    Ok("Org/repo".into())
                }
            }
            type V = Value;
            type Error = &'static str;
            fn reject(s: &'static str) -> Self::Error {
                s
            }
            fn validate(&mut self, value: &Value) -> Result<(), Self::Error> {
                self.seen.push(value.clone());
                require(!self.fail, "source failure")
            }
        }
        fn prepared() -> Value {
            let mut v = platform();
            v["source"] = source();
            v["runtime"] = runtime();
            v
        }
        #[test]
        fn source_validation_runs_once_only_after_the_exact_field_check() {
            let mut mock = Mock {
                fail: true,
                ..Mock::default()
            };
            assert_eq!(
                identity(&mut mock, &json!({}), &Value::Null),
                Err(BAD_FIELDS)
            );
            assert!(mock.seen.is_empty());
            assert_eq!(
                identity(&mut mock, &prepared(), &Value::Null),
                Err("source failure")
            );
            assert_eq!(mock.seen, [source()]);
        }
        #[test]
        fn identity_preserves_context_then_platform_then_runtime_failures() {
            let mut mock = Mock::default();
            let mut broken = prepared();
            broken["runtime"] = Value::Null;
            broken["elan_key"] = Value::Null;
            assert_eq!(identity(&mut mock, &broken, &Value::Null), Err(MISMATCH));
            assert_eq!(
                identity(&mut mock, &broken, &source()),
                Err("invalid preparation native identity")
            );
            broken["elan_key"] = prepared()["elan_key"].clone();
            assert_eq!(identity(&mut mock, &broken, &source()), Err(BAD_RUNTIME));
            assert_eq!(identity(&mut mock, &prepared(), &source()), Ok(()));
            assert_eq!(mock.seen, vec![source(); 4]);
        }
        fn runs() -> Value {
            let mut s = source();
            s["source_run"] = json!("123");
            s["source_attempt"] = json!("2");
            json!({"source":s,"runtime":runtime(),
              "producer":{"id":"18446744073709551616","run_attempt":4,"event":"workflow_dispatch","head_branch":"dev","head_sha":"0".repeat(40),"path":WORKFLOW},
              "attempt":{"id":123,"run_attempt":"2","event":"pull_request","head_sha":"x","path":WORKFLOW}})
        }
        #[test]
        fn producer_checks_the_workflow_runtime_and_unprefixed_branch() {
            let good = runs();
            assert_eq!(producer(&good), Ok(()));
            for key in [
                "id",
                "run_attempt",
                "event",
                "head_branch",
                "head_sha",
                "path",
            ] {
                let mut bad = good.clone();
                bad["producer"][key] = json!("other");
                assert_eq!(
                    producer(&bad),
                    Err("preparation producer attempt identity differs")
                );
            }
            let mut f = good;
            f["source"]["target_ref"] = json!("tags/dev");
            assert_eq!(producer(&f), Err(BAD_PRODUCER));
            f["producer"]["head_branch"] = json!("");
            assert_eq!(producer(&f), Ok(()));
            f["producer"]["head_branch"] = Value::Null;
            assert_eq!(producer(&f), Err(BAD_PRODUCER));
        }
        #[test]
        fn source_attempt_uses_the_pr_head_and_source_numbers_instead_of_the_producer() {
            let mut good = runs();
            assert_eq!(attempt(&good), Ok(()));
            good["attempt"]["id"] = json!("123");
            good["attempt"]["run_attempt"] = json!(2);
            assert_eq!(attempt(&good), Ok(()));
            for (key, value) in [
                ("id", json!("0123")),
                ("run_attempt", json!(4)),
                ("event", json!("workflow_dispatch")),
                ("head_sha", json!("0".repeat(40))),
                ("path", json!("lean-cache-publish.yml")),
            ] {
                let mut bad = good.clone();
                bad["attempt"][key] = value;
                assert_eq!(
                    attempt(&bad),
                    Err("source run does not bind the PR head and workflow")
                );
            }
        }
        fn artifact_facts() -> Value {
            let mut f = runs();
            f["artifact"] = json!({"id":90});
            f["detail"] = json!({"id":90,"name":"lean-pr-preparation-7-x","expired":false,
              "workflow_run":{"id":"18446744073709551616","head_sha":"0".repeat(40)}});
            f
        }
        #[test]
        fn artifact_identity_and_expiration_fail_before_not_ready() {
            let good = artifact_facts();
            assert_eq!(artifact(&good), Ok("not-ready"));
            for (key, v) in [
                ("id", json!(91)),
                ("name", json!("wrong")),
                ("expired", Value::Null),
                ("expired", json!(true)),
                ("expired", json!("false")),
                ("workflow_run", Value::Null),
            ] {
                let mut bad = good.clone();
                bad["detail"][key] = v;
                assert_eq!(
                    artifact(&bad),
                    Err("artifact is expired or does not bind the producer run")
                );
            }
            let mut bad = good;
            bad["artifact"]["id"] = json!("90");
            bad["detail"]["id"] = json!("90");
            assert_eq!(artifact(&bad), Err(BAD_ARTIFACT));
        }
        #[test]
        fn artifact_binds_both_run_fields_and_requires_successful_completion() {
            let mut f = artifact_facts();
            for (status, conclusion, expect) in [
                ("completed", "failure", NOT_READY),
                ("in_progress", "success", NOT_READY),
                ("completed", "success", ACCEPTED),
            ] {
                f["producer"]["status"] = json!(status);
                f["producer"]["conclusion"] = json!(conclusion);
                assert_eq!(artifact(&f), Ok(expect));
            }
            for key in ["id", "head_sha"] {
                let mut bad = f.clone();
                bad["detail"]["workflow_run"][key] = json!("wrong");
                assert_eq!(artifact(&bad), Err(BAD_ARTIFACT));
            }
        }
        #[test]
        fn only_boolean_true_selects_the_sharded_artifact_name() {
            let mut f = artifact_facts();
            f["sharded"] = json!("true");
            assert_eq!(artifact(&f), Ok(NOT_READY));
            f["sharded"] = json!(true);
            assert_eq!(artifact(&f), Err(BAD_ARTIFACT));
            f["detail"]["name"] = json!("lean-pr-preparation-shards-v1-7-x");
            assert_eq!(artifact(&f), Ok(NOT_READY));
        }
        fn pr() -> Value {
            json!({"source":source(),"pr":{"number":7,"state":"open","head":{"sha":"x"},"base":{"ref":"dev","repo":{"full_name":"Org/repo"}}}})
        }
        #[test]
        fn pull_checks_environment_before_repository_then_numeric_pr_before_state() {
            let mut mock = Mock {
                fail: true,
                ..Mock::default()
            };
            let mut f = pr();
            f["pr"]["number"] = json!("7");
            f["pr"]["state"] = json!("closed");
            f["source"]["repository"] = json!("foreign");
            assert_eq!(pull(&mut mock, &f), Err("env unavailable"));
            mock.fail = false;
            assert_eq!(pull(&mut mock, &f), Err("foreign source repository"));
            f["source"] = source();
            assert_eq!(pull(&mut mock, &f), Err("source PR identity differs"));
            f["pr"]["number"] = json!(7);
            assert_eq!(pull(&mut mock, &f), Err(CHANGED));
            assert_eq!(mock.seen, vec![json!("GITHUB_REPOSITORY"); 4]);
        }
        #[test]
        fn pull_requires_both_merge_flags_for_closed_pr_and_always_binds_head_and_base() {
            let mut mock = Mock::default();
            let mut f = pr();
            assert_eq!(pull(&mut mock, &f), Ok(()));
            f["pr"]["state"] = json!("closed");
            for consumer in [false, true] {
                for merged in [false, true] {
                    f["merged"] = json!(consumer);
                    f["pr"]["merged"] = json!(merged);
                    assert_eq!(
                        pull(&mut mock, &f),
                        if consumer && merged {
                            Ok(())
                        } else {
                            Err(CHANGED)
                        }
                    );
                }
            }
            for path in ["/pr/base/ref", "/pr/base/repo/full_name", "/pr/head/sha"] {
                let mut changed = f.clone();
                *changed.pointer_mut(path).unwrap() = json!("other");
                assert_eq!(
                    pull(&mut mock, &changed),
                    Err("PR head or target changed, or PR is no longer open")
                );
            }
        }
        #[test]
        fn operation_selects_only_its_own_checks_and_only_artifact_can_return_not_ready() {
            let mut mock = Mock::default();
            for (op, mut f, status) in [
                ("producer", runs(), "accepted"),
                ("source-attempt", runs(), "accepted"),
                ("artifact", artifact_facts(), "not-ready"),
                (
                    "identity",
                    json!({"value":prepared(),"context":source()}),
                    "accepted",
                ),
                ("pr", pr(), "accepted"),
            ] {
                f["operation"] = json!(op);
                assert_eq!(admit(&mut mock, &f), Ok(status));
            }
            assert_eq!(mock.seen, [source(), json!("GITHUB_REPOSITORY")]);
        }
        #[test]
        fn operation_preserves_first_errors_and_unknown_frames_have_no_side_effects() {
            let mut mock = Mock::default();
            for (op, msg) in [
                ("producer", BAD_PRODUCER),
                ("artifact", BAD_ARTIFACT),
                ("source-attempt", BAD_ATTEMPT),
                ("identity", BAD_FIELDS),
                ("PR", UNKNOWN),
            ] {
                assert_eq!(admit(&mut mock, &json!({"operation":op})), Err(msg));
            }
            assert_eq!(
                admit(&mut mock, &Value::Null),
                Err("unknown preparation observation")
            );
            assert_eq!(admit(&mut mock, &json!({"operation":false})), Err(UNKNOWN));
            assert!(mock.seen.is_empty());
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{artifact_matches, producer_matches};

    #[test]
    fn an_artifact_and_its_producer_must_match_each_observation() {
        for index in 0..=6 {
            let [run, attempt, event, workflow, sha, branch] = std::array::from_fn(|i| i != index);
            assert_eq!(
                producer_matches(run, attempt, event, workflow, sha, branch),
                index == 6
            );
        }
        for index in 0..=5 {
            let [id, name, live, run, sha] = std::array::from_fn(|i| i != index);
            assert_eq!(artifact_matches(id, name, live, run, sha), index == 5);
        }
    }
}
