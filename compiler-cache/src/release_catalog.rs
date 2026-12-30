#![cfg_attr(verus_keep_ghost, allow(dead_code))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay == if status == 500 || status == 502 || status == 503 || status == 504 {
        if attempt == 0 { 1u8 } else if attempt == 1 { 2u8 } else if attempt == 2 { 4u8 } else { 0u8 }
    } else { 0u8 }
))]
fn get_retry_delay(status: u16, attempt: u8) -> u8 {
    match (status, attempt) {
        (500 | 502 | 503 | 504, 0) => 1,
        (500 | 502 | 503 | 504, 1) => 2,
        (500 | 502 | 503 | 504, 2) => 4,
        _ => 0,
    }
}

#[derive(Clone, Copy)]
enum Stage {
    Lookup,
    Create,
    Reread,
}

enum FailureAction {
    Create,
    Reread,
    KeepCreateError,
    ReturnError,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (matches!(action, FailureAction::Create) == (matches!(stage, Stage::Lookup) && http_failure && missing))
    && (matches!(action, FailureAction::Reread) == (matches!(stage, Stage::Create) && http_failure))
    && (matches!(action, FailureAction::KeepCreateError) == (matches!(stage, Stage::Reread) && http_failure && missing))
    && (matches!(action, FailureAction::ReturnError) == !(http_failure && (matches!(stage, Stage::Create) || missing)))
))]
fn after_failure(stage: Stage, http_failure: bool, missing: bool) -> FailureAction {
    match (stage, http_failure, missing) {
        (Stage::Lookup, true, true) => FailureAction::Create,
        (Stage::Create, true, _) => FailureAction::Reread,
        (Stage::Reread, true, true) => FailureAction::KeepCreateError,
        _ => FailureAction::ReturnError,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(open => ensures open == (same_tag && !draft && !prerelease)))]
fn regular_release(same_tag: bool, draft: bool, prerelease: bool) -> bool {
    same_tag && !draft && !prerelease
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn get_retries_only_transient_statuses_and_stops_after_the_fourth_attempt() {
        for status in [500, 502, 503, 504] {
            assert_eq!(
                [0, 1, 2, 3].map(|attempt| get_retry_delay(status, attempt)),
                [1, 2, 4, 0]
            );
        }
        for status in [200, 302, 403, 404, 422, 429, 501, 505] {
            assert_eq!(
                [0, 1, 2, 3].map(|attempt| get_retry_delay(status, attempt)),
                [0; 4]
            );
        }
    }

    #[test]
    fn catalog_preserves_create_failure_only_if_the_reread_is_missing() {
        assert!(matches!(
            after_failure(Stage::Lookup, true, true),
            FailureAction::Create
        ));
        assert!(matches!(
            after_failure(Stage::Lookup, true, false),
            FailureAction::ReturnError
        ));
        assert!(matches!(
            after_failure(Stage::Create, true, false),
            FailureAction::Reread
        ));
        assert!(matches!(
            after_failure(Stage::Create, false, false),
            FailureAction::ReturnError
        ));
        assert!(matches!(
            after_failure(Stage::Reread, true, true),
            FailureAction::KeepCreateError
        ));
        assert!(matches!(
            after_failure(Stage::Reread, true, false),
            FailureAction::ReturnError
        ));
    }

    #[test]
    fn catalog_accepts_only_a_regular_release_at_the_requested_tag() {
        assert!(regular_release(true, false, false));
        assert!(!regular_release(false, false, false));
        assert!(!regular_release(true, true, false));
        assert!(!regular_release(true, false, true));
    }
}

const INTERRUPTED: &str = "GitHub connection interrupted";
const NOT_FOUND: &str = "HTTP 404";

// These were the only two diagnostic constructors. Keep the transport's status
// instead of parsing it back out of the printed line for every GET retry.
enum HttpFailure {
    Interrupted,
    Response(u16, String),
}
enum Failure<E> {
    Http(HttpFailure),
    Other(E),
}

type Neighbor = (Option<char>, Option<char>);
type StatusField = Option<(Option<String>, Option<i64>)>;

#[cfg(verus_keep_ghost)]
verus! {
trait Diagnostics:Sized {
    spec fn status_field(text:Seq<char>)->StatusField;
    spec fn matches(text:Seq<char>,needle:Seq<char>)->Seq<Neighbor>;
    spec fn alnum(c:char)->bool;
    spec fn printed(status:u16,text:Seq<char>)->Seq<char>;
    spec fn as_text(&self)->Seq<char>;
    fn field(body:&str)->(o:StatusField) ensures o==Self::status_field(body@);
    fn neighbors(body:&str,needle:&str)->(v:Vec<Neighbor>) ensures v@==Self::matches(body@,needle@);
    fn alphanumeric(c:char)->(b:bool) ensures b==Self::alnum(c);
    fn diagnostic(status:u16,body:&str)->(s:String) ensures s@==Self::printed(status,body@);
    fn describe(&self)->(s:String) ensures s@==self.as_text();
}
spec fn word_char<E:Diagnostics>(c:Option<char>)->bool{
    match c{None=>false,Some(ch)=>ch=='_' || E::alnum(ch)}
}
spec fn standalone<E:Diagnostics>(edges:Seq<Neighbor>,i:int)->bool {
    !word_char::<E>(edges[i].0) && !word_char::<E>(edges[i].1)
}
spec fn absent<E:Diagnostics>(h:&HttpFailure)->bool{
    match h{
        HttpFailure::Interrupted=>false,
        HttpFailure::Response(code,body)=>match E::status_field(body@){
            Some((text,n))=>n==Some(404i64) || (text is Some && text->0@=="404"@),
            None=>{
                let edges=E::matches(body@,NOT_FOUND@);
                *code==404 || exists|i:int|0<=i<edges.len() && #[trigger] standalone::<E>(edges,i)
            },
        },
    }
}
spec fn missing_error<E:Diagnostics>(e:&Failure<E>)->bool{
    match e{Failure::Http(h)=>absent::<E>(h),_=>false}
}
spec fn diagnostic_text<E:Diagnostics>(e:&Failure<E>)->Seq<char>{
    match e{
        Failure::Other(x)=>x.as_text(),
        Failure::Http(HttpFailure::Interrupted)=>INTERRUPTED@,
        Failure::Http(HttpFailure::Response(n,text))=>E::printed(*n,text@),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Diagnostics: Sized {
    fn field(body: &str) -> StatusField;
    fn neighbors(body: &str, needle: &str) -> Vec<Neighbor>;
    fn alphanumeric(c: char) -> bool;
    fn diagnostic(status: u16, body: &str) -> String;
    fn describe(&self) -> String;
}

#[cfg_attr(verus_keep_ghost,verus_spec(b=>ensures b==word_char::<E>(c)))]
fn word<E: Diagnostics>(c: Option<char>) -> bool {
    match c {
        None => false,
        Some(ch) => ch == '_' || E::alphanumeric(ch),
    }
}

impl HttpFailure {
    #[cfg_attr(verus_keep_ghost,verus_spec(n=>ensures n==match self{Self::Interrupted=>0u16,Self::Response(status,_)=>*status}))]
    fn status(&self) -> u16 {
        match self {
            Self::Interrupted => 0,
            Self::Response(n, _) => *n,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(b=>ensures b==absent::<E>(self)))]
    fn missing<E: Diagnostics>(&self) -> bool {
        let Self::Response(n, body) = self else {
            return false;
        };
        if let Some((text, code)) = E::field(body.as_str()) {
            if let Some(s) = text {
                if s.as_str() == "404" {
                    return true;
                }
            }
            return matches!(code, Some(404));
        }
        // The formatted diagnostic starts with "HTTP {status}: ". Neither
        // a match nor a word can span the colon and space before the body.
        if *n == 404 {
            return true;
        }
        let edges = E::neighbors(body.as_str(), NOT_FOUND);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=edges.len(),edges@==E::matches(body@,NOT_FOUND@),
                E::status_field(body@) is None,*n!=404,
                *self==HttpFailure::Response(*n,*body),
                forall|k:int|0<=k<i ==> !(#[trigger] standalone::<E>(edges@,k)),
            decreases edges.len()-i,
        ))]
        while i < edges.len() {
            let (left, right) = edges[i];
            if !word::<E>(left) && !word::<E>(right) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(standalone::<E>(edges@,i as int));
                    assert(exists|k:int|0<=k<edges.len() && #[trigger] standalone::<E>(edges@,k));
                }
                return true;
            }
            i += 1;
        }
        false
    }
}

impl<E: Diagnostics> Failure<E> {
    #[cfg_attr(verus_keep_ghost,verus_spec(a=>ensures
        (a is Create)==(stage is Lookup && missing_error(self)),
        (a is Reread)==(stage is Create && self is Http),
        (a is KeepCreateError)==(stage is Reread && missing_error(self)),
        (a is ReturnError)==!(if stage is Create {self is Http}else{missing_error(self)}),
    ))]
    fn action(&self, stage: Stage) -> FailureAction {
        match self {
            Self::Http(error) => {
                let missing = !matches!(stage, Stage::Create) && error.missing::<E>();
                after_failure(stage, true, missing)
            }
            Self::Other(_) => after_failure(stage, false, false),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(s=>ensures s@==diagnostic_text(self)))]
    fn diagnostic(&self) -> String {
        match self {
            Self::Other(error) => error.describe(),
            Self::Http(HttpFailure::Interrupted) => INTERRUPTED.to_string(),
            Self::Http(HttpFailure::Response(code, body)) => E::diagnostic(*code, body.as_str()),
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match result{
        Ok(v)=>out==Ok(v),
        Err(e)=>if missing_error(&e){out==Ok(null)}else{out is Err && out->Err_0@==diagnostic_text(&e)},
    },
))]
fn lookup_result<V, E: Diagnostics>(result: Result<V, Failure<E>>, null: V) -> Result<V, String> {
    match result {
        Ok(v) => Ok(v),
        Err(e) if matches!(e.action(Stage::Lookup), FailureAction::Create) => Ok(null),
        Err(e) => Err(e.diagnostic()),
    }
}

// Rate-limit advice applies to both verbs. Only GET retries transient
// server errors, and its counter belongs to the outer loop.
const DEADLINE: &str = "Release operation deadline exhausted";
const SECOND: u128 = 1_000_000_000;
const MAX_TIMEOUT: u64 = 120_000_000_000;
type Reply<H> = Result<(u16, H, Vec<u8>), ()>;

#[cfg(verus_keep_ghost)]
verus! {
trait Remote:Sized{
    type Fault:Diagnostics;
    type Data;
    type Headers;
    spec fn clock(self)->(Self,u128);
    spec fn replied(self,path:Seq<char>,payload:Option<Seq<char>>,timeout:u64)->(Self,Reply<Self::Headers>);
    spec fn decoded(bytes:Seq<u8>)->Result<Self::Data,Self::Fault>;
    spec fn lossy(bytes:Seq<u8>)->String;
    spec fn advice(self,status:u16,h:&Self::Headers,message:Seq<char>,attempt:u8)->(Self,Result<Option<u64>,Self::Fault>);
    spec fn rated(self,seconds:u64,method:Seq<char>)->Self;
    spec fn paused(self,path:Seq<char>,delay:u8,code:u16)->Self;
    spec fn deadline()->Self::Fault;
    spec fn exhausted(seconds:u64)->Self::Fault;
    fn nanos(&mut self)->(n:u128) ensures (*final(self),n)==old(self).clock();
    fn send(&mut self,path:&str,payload:Option<&str>,timeout:u64)->(r:Reply<Self::Headers>)
        requires 0<timeout<=MAX_TIMEOUT,
        ensures (*final(self),r)==old(self).replied(path@,body_text(payload),timeout);
    fn decode(bytes:&[u8])->(r:Result<Self::Data,Self::Fault>) ensures r==Self::decoded(bytes@);
    fn message(bytes:&[u8])->(s:String) requires bytes.len()<=8192,ensures s==Self::lossy(bytes@);
    fn delay(&mut self,status:u16,h:&Self::Headers,message:&str,attempt:u8)->(r:Result<Option<u64>,Self::Fault>)
        requires attempt<=7,ensures (*final(self),r)==old(self).advice(status,h,message@,attempt);
    fn wait_rate(&mut self,seconds:u64,method:&str) ensures *final(self)==old(self).rated(seconds,method@);
    fn wait_get(&mut self,path:&str,delay:u8,code:u16) ensures *final(self)==old(self).paused(path@,delay,code);
    fn timeout()->(e:Self::Fault) ensures e==Self::deadline();
    fn rate_error(seconds:u64)->(e:Self::Fault) ensures e==Self::exhausted(seconds);
}

spec fn body_text(body:Option<&str>)->Option<Seq<char>>{
    match body {Some(s)=>Some(s@),None=>None}
}

spec fn time_left<R:Remote>(io:R)->(R,Result<u128,Failure<R::Fault>>){
    let (timed,n)=io.clock();
    (timed,if n==0{Err(Failure::Other(R::deadline()))}else{Ok(n)})
}

spec fn requested<R:Remote>(io:R,path:Seq<char>,payload:Option<Seq<char>>,attempt:u8)
    ->(R,Result<R::Data,Failure<R::Fault>>)
    decreases 7-attempt
{
    let (timed,available)=time_left(io);
    match available{
        Err(e)=>(timed,Err(e)),
        Ok(n)=>{
            let timeout=if n>MAX_TIMEOUT{MAX_TIMEOUT}else{n as u64};
            let (sent,result)=timed.replied(path,payload,timeout);
            match result {
                Err(_)=>(sent,Err(Failure::Http(HttpFailure::Interrupted))),
                Ok((code,h,body))=>if 200<=code<300{
                    (sent,match R::decoded(body@){Ok(v)=>Ok(v),Err(e)=>Err(Failure::Other(e))})
                }else{
                    let msg=R::lossy(if body.len()>8192{body@.take(8192)}else{body@});
                    let (rated,advice)=sent.advice(code,&h,msg@,attempt);
                    match advice{
                        Err(e)=>(rated,Err(Failure::Other(e))),
                        Ok(Some(seconds)) if attempt<7=>{
                            let (checked,left)=time_left(rated);
                            match left{
                                Err(e)=>(checked,Err(e)),
                                Ok(budget)=>if seconds*1000000000>=budget{
                                    (checked,Err(Failure::Other(R::exhausted(seconds))))
                                }else{
                                    let method=if payload is Some{"POST"@}else{"GET"@};
                                    requested(checked.rated(seconds,method),path,payload,(attempt+1) as u8)
                                }
                            }
                        },
                        _=>(rated,Err(Failure::Http(HttpFailure::Response(code,msg)))),
                    }
                }
            }
        },
    }
}

spec fn code(error:&HttpFailure)->u16{
    match error{HttpFailure::Interrupted=>0u16,HttpFailure::Response(n,_)=>*n}
}
spec fn backoff(n:u16,attempt:u8)->u8{
    if n==500||n==502||n==503||n==504{
        if attempt==0{1u8}else if attempt==1{2u8}else if attempt==2{4u8}else{0u8}
    }else{0u8}
}
spec fn fetched<R:Remote>(io:R,path:Seq<char>,attempt:u8)->(R,Result<R::Data,Failure<R::Fault>>)
    decreases 3-attempt
{
    let (first,r)=requested(io,path,None,0);
    match r {
        Err(Failure::Http(e))=>{
            let status=code(&e);
            let delay=backoff(status,attempt);
            if delay==0 || attempt>=3{(first,r)}else{
                let (timed,left)=time_left(first);
                match left{
                    Err(exhausted)=>(timed,Err(exhausted)),
                    Ok(n)=>if n<=delay*1000000000{(timed,r)}
                    else{fetched(timed.paused(path,delay,status),path,(attempt+1) as u8)}
                }
            }
        },
        _=>(first,r)
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Remote: Sized {
    type Fault: Diagnostics;
    type Data;
    type Headers;
    fn nanos(&mut self) -> u128;
    fn send(&mut self, path: &str, payload: Option<&str>, timeout: u64) -> Reply<Self::Headers>;
    fn decode(bytes: &[u8]) -> Result<Self::Data, Self::Fault>;
    fn message(bytes: &[u8]) -> String;
    fn delay(
        &mut self,
        status: u16,
        h: &Self::Headers,
        message: &str,
        attempt: u8,
    ) -> Result<Option<u64>, Self::Fault>;
    fn wait_rate(&mut self, seconds: u64, method: &str);
    fn wait_get(&mut self, path: &str, delay: u8, code: u16);
    fn timeout() -> Self::Fault;
    fn rate_error(seconds: u64) -> Self::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==time_left(*old(io)),out is Ok ==> out->Ok_0>0,
))]
fn remaining<R: Remote>(io: &mut R) -> Result<u128, Failure<R::Fault>> {
    let n = io.nanos();
    if n == 0 {
        Err(Failure::Other(R::timeout()))
    } else {
        Ok(n)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==requested(*old(io),path@,body_text(payload),0),
))]
fn request<R: Remote>(
    io: &mut R,
    path: &str,
    payload: Option<&str>,
) -> Result<R::Data, Failure<R::Fault>> {
    let method = if payload.is_some() { "POST" } else { "GET" };
    let mut attempt = 0u8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant attempt<=7,
            method@==if payload is Some{"POST"@}else{"GET"@},
            requested(*old(io),path@,body_text(payload),0)==requested(*io,path@,body_text(payload),attempt),
        decreases 7-attempt,
    ))]
    loop {
        let left = remaining(io)?;
        let timeout = if left > MAX_TIMEOUT as u128 {
            MAX_TIMEOUT
        } else {
            left as u64
        };
        let Ok((status, headers, body)) = io.send(path, payload, timeout) else {
            return Err(Failure::Http(HttpFailure::Interrupted));
        };
        if 200 <= status && status < 300 {
            return match R::decode(&body) {
                Ok(value) => Ok(value),
                Err(e) => Err(Failure::Other(e)),
            };
        }
        let msg = if body.len() > 8192 {
            R::message(&body[..8192])
        } else {
            R::message(&body)
        };
        let delay = match io.delay(status, &headers, msg.as_str(), attempt) {
            Ok(v) => v,
            Err(e) => return Err(Failure::Other(e)),
        };
        let seconds = match delay {
            Some(seconds) if attempt < 7 => seconds,
            _ => return Err(Failure::Http(HttpFailure::Response(status, msg))),
        };
        if seconds as u128 * SECOND >= remaining(io)? {
            return Err(Failure::Other(R::rate_error(seconds)));
        }
        io.wait_rate(seconds, method);
        attempt += 1;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==fetched(*old(io),path@,0)))]
fn get<R: Remote>(io: &mut R, path: &str) -> Result<R::Data, Failure<R::Fault>> {
    let mut attempt = 0u8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant attempt<=3,fetched(*old(io),path@,0)==fetched(*io,path@,attempt),
        decreases 3-attempt,
    ))]
    loop {
        let error = match request(io, path, None) {
            Err(Failure::Http(e)) => e,
            result => return result,
        };
        let status = error.status();
        let delay = get_retry_delay(status, attempt);
        if delay == 0 || remaining(io)? <= delay as u128 * SECOND {
            return Err(Failure::Http(error));
        }
        io.wait_get(path, delay, status);
        attempt += 1;
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::publication_policy::commit_id;
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::path::Path;
    use std::process::{Command, ExitCode, Stdio};
    use std::time::{Duration, Instant};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    type Fault = Box<dyn Error>;
    impl Diagnostics for Fault {
        // verus-boundary 5c8c84be87ab4c3f78fd5283f3bbc2da9e0c36beb0c05e98db4689617a870380 Expose the optional serde_json status field through its native string and signed integer views, including present nulls.
        fn field(body: &str) -> StatusField {
            let value: Value = serde_json::from_str(body).ok()?;
            let field = value.get("status")?;
            Some((field.as_str().map(str::to_owned), field.as_i64()))
        }
        // verus-boundary cc6b54cdce095663713ed4dcb842c948694028992c9a64e7a0119e521e238a2b Read Unicode neighbors at Rust match_indices UTF-8 byte boundaries.
        fn neighbors(body: &str, needle: &str) -> Vec<Neighbor> {
            body.match_indices(needle)
                .map(|(start, matched)| {
                    let end = start + matched.len();
                    (
                        body[..start].chars().next_back(),
                        body[end..].chars().next(),
                    )
                })
                .collect()
        }
        // verus-boundary a408b3f6585c815b448cac2194f9f0ccfa64430322ee159af8bd9dee09a826cd Use the Rust standard Unicode alphanumeric classification for one character.
        fn alphanumeric(c: char) -> bool {
            c.is_alphanumeric()
        }
        // verus-boundary b7c1640fc9668cb87a991a6f20e5c9c878dfccc5b3429b4e3217ff505fa18eea Format the original numeric HTTP status and decoded message.
        fn diagnostic(status: u16, body: &str) -> String {
            format!("HTTP {status}: {body}")
        }
        // verus-boundary 34ffe647965c8a03ed1ad00fd7104200ab8f7bd7fb371c1a924850a323bd002a Render the external boxed error using Display.
        fn describe(&self) -> String {
            self.to_string()
        }
    }

    pub(crate) struct Catalog<'a> {
        root: &'a Path,
        repository: String,
        token: String,
        deadline: Instant,
    }

    impl<'a> Catalog<'a> {
        pub(crate) fn start(root: &'a Path) -> Result<Self> {
            let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
            let seconds = crate::operation_budget::operation_timeout(
                timeout.as_ref().map(|s| s.as_encoded_bytes()),
            )
            .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
            let deadline = Instant::now() + Duration::from_secs(u64::from(seconds));
            let repository = match env::var("STRATALINT_CACHE_REPO") {
                Ok(value) => value,
                Err(env::VarError::NotPresent) => crate::publication_policy::REPO.to_owned(),
                Err(error) => return Err(error.into()),
            };
            if option_env!("LEAN_CACHE_REPOSITORY").is_some()
                && !crate::publication_policy::equal_bytes(
                    repository.as_bytes(),
                    crate::publication_policy::REPO.as_bytes(),
                )
            {
                return Err("unexpected compiler repository".into());
            }
            let token = ["GH_TOKEN", "GITHUB_TOKEN"]
                .into_iter()
                .find_map(|key| env::var_os(key).filter(|v| !v.is_empty()));
            let token = if let Some(value) = token {
                value
                    .into_string()
                    .map_err(|_| "invalid GitHub credential")?
            } else {
                let output = crate::operation_budget::output_until(
                    Command::new("gh")
                        .args(["auth", "token", "--hostname", "github.com"])
                        .current_dir(root),
                    deadline,
                )?;
                if !output.status.success() {
                    return Err("GitHub authentication failed".into());
                }
                std::str::from_utf8(&output.stdout)?.trim().to_owned()
            };
            Ok(Self {
                root,
                repository,
                token,
                deadline,
            })
        }

        // verus-boundary 3818ab53e6510eb332d8b46fef652c4a17e662b9c4eab6198d349da3dfa06650 Lend the exact native Instant used for the catalog operations.
        pub(crate) fn deadline(&self) -> Instant {
            self.deadline
        }

        // verus-boundary 0b981422de796b0dad55639ced27ff1675afffd74df886cd0d8c112a417d7675 Use the formatted tag path for get and adapt lookup_result to serde_json null and a boxed error.
        pub(crate) fn lookup(&self, tag: &str) -> Result<Value> {
            lookup_result(get(&mut &*self, &format!("releases/tags/{tag}")), Value::Null).map_err(Into::into)
        }

        // verus-boundary 7474de24fee234d31fc8d7d2573ce03b57d38b39e40f6fff22f12dff411e8500 Pass the exact catalog context, time limit, tag and asset to the staged download.
        pub(crate) fn download(&self, tag: &str, asset: &Value) -> Result<Vec<u8>> {
            crate::staged_asset::runtime::download(
                self.root,
                &self.repository,
                &self.token,
                self.deadline,
                tag,
                asset,
            )
        }
    }

    impl Remote for &Catalog<'_> {
        type Fault = Fault;
        type Data = Value;
        type Headers = std::collections::BTreeMap<String, String>;

        // verus-boundary 3ac3ce02bb26acd1b02bb2b1779c441fbbee75b6bf59ff04ac98e0553940e6db Read the remaining duration from the monotonic clock in nanoseconds.
        fn nanos(&mut self) -> u128 {
            self.deadline
                .saturating_duration_since(Instant::now())
                .as_nanos()
        }
        // verus-boundary 1a3d927e2551f5a50b7f3dcb22c7557932c15b5cb233fd85adbaaeefd400ea0e Pass the original URL components and capped timeout to the catalog transport and project its raw response.
        fn send(&mut self, path: &str, payload: Option<&str>, timeout: u64) -> Reply<Self::Headers> {
            crate::catalog_transport::runtime::request(
                self.root,
                &self.repository,
                path,
                &self.token,
                payload,
                Duration::from_nanos(timeout),
            )
            .map(|r| (r.status, r.headers, r.body))
            .map_err(|_| ())
        }
        // verus-boundary 8c1bc96d8bffca2717b047fa2d9a9310847d4990141130ea280f1a75438e1f53 Decode the complete successful response using serde_json.
        fn decode(bytes: &[u8]) -> Result<Value> {
            Ok(serde_json::from_slice(bytes)?)
        }
        // verus-boundary 7c32281378ef905415a060e35579d5cde296e4238b985c28c13f503e5eda17b3 Use the native lossy UTF-8 conversion on the bounded error slice.
        fn message(bytes: &[u8]) -> String {
            String::from_utf8_lossy(bytes).into_owned()
        }
        // verus-boundary f39668360a54a0bc7e45985011879d8f141a75b662aeb02279dee0a38db92438 Invoke the shared catalog rate policy with the supplied status, headers, error text and attempt.
        fn delay(
            &mut self,
            status: u16,
            h: &Self::Headers,
            message: &str,
            attempt: u8,
        ) -> Result<Option<u64>> {
            crate::catalog_rate::runtime::retry_delay(status, h, message, attempt)
        }
        // verus-boundary 36dc2cc0c10b81a575e2d7c49a96653d9ea60c8bac6bd66458ae2eb71f9ac229 Write the rate diagnostic and sleep for the authorized duration.
        fn wait_rate(&mut self, seconds: u64, method: &str) {
            eprintln!("GitHub rate limit: waiting {seconds}s before retrying {method}");
            std::thread::sleep(Duration::from_secs(seconds));
        }
        // verus-boundary 0709e478616d6d39c0e573a4423221f6ca5651a8ba3a988e8418ff777a2ee786 Write the GET retry diagnostic and sleep for the supplied number of seconds.
        fn wait_get(&mut self, path: &str, delay: u8, code: u16) {
            eprintln!("Retrying GET {path} in {delay}s after HTTP {code}.");
            std::thread::sleep(Duration::from_secs(u64::from(delay)));
        }
        // verus-boundary 2e6f30343f551fec02cd4c00448a0e4765e52bfc7c0189379522e4014b66b718 Box the catalog deadline diagnostic.
        fn timeout() -> Fault {
            DEADLINE.into()
        }
        // verus-boundary e4ef76000ef2f57cec5ad83258068ca4a03886f3c212fbbde7b47a1d8e90e496 Format the original rate budget diagnostic with the rejected duration.
        fn rate_error(seconds: u64) -> Fault {
            format!("GitHub rate limit requires {seconds}s beyond the remaining Release budget").into()
        }
    }

    fn truthy(value: &Value) -> bool {
        match value {
            Value::Null | Value::Bool(false) => false,
            Value::Bool(true) => true,
            Value::Number(value) => value.as_f64() != Some(0.0),
            Value::String(value) => !value.is_empty(),
            Value::Array(value) => !value.is_empty(),
            Value::Object(value) => !value.is_empty(),
        }
    }

    fn open(root: &Path) -> Result<()> {
        let output = Command::new("git")
            .args(["rev-parse", "HEAD"])
            .current_dir(root)
            .stderr(Stdio::inherit())
            .output()?;
        if !output.status.success() {
            return Err("git rev-parse HEAD failed".into());
        }
        let source = std::str::from_utf8(&output.stdout)?.trim();
        if !commit_id(source.as_bytes()) {
            return Err("invalid module cache release tag".into());
        }
        let tag = format!("lean-modules-{source}");
        let path = format!("releases/tags/{tag}");
        let observer = Catalog::start(root)?;
        let repo = &observer.repository;
        let release = match get(&mut &observer, &path) {
            Ok(release) => release,
            Err(error) if matches!(error.action(Stage::Lookup), FailureAction::Create) => {
                let payload = json!({
                    "tag_name": tag,
                    "name": format!("Lean compilation cache · {}", &source[..8]),
                    "body": if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
                        "CI uses this cache to restore compiled Lean modules. Available after index verification.".to_owned()
                    } else {
                        format!("CI uses this cache to restore compiled Lean modules. Available after index verification. [Download the latest Truth snapshot and DAG](https://github.com/{repo}/releases/latest)")
                    },
                    "prerelease": false,
                    "target_commitish": source,
                    "make_latest": "false",
                });
                let wire = crate::staged_compiler::runtime::wire_json(&payload)?;
                match request(&mut &observer, "releases", Some(&wire)) {
                    Ok(release) => release,
                    Err(create)
                        if matches!(create.action(Stage::Create), FailureAction::Reread) =>
                    {
                        match get(&mut &observer, &path) {
                            Ok(release) => release,
                            Err(read)
                                if matches!(
                                    read.action(Stage::Reread),
                                    FailureAction::KeepCreateError
                                ) =>
                            {
                                return Err(format!(
                                    "{}\nNo release for {tag} after the failed create request.",
                                    create.diagnostic()
                                )
                                .into());
                            }
                            Err(read) => return Err(read.diagnostic().into()),
                        }
                    }
                    Err(error) => return Err(error.diagnostic().into()),
                }
            }
            Err(error) => return Err(error.diagnostic().into()),
        };
        let same_tag = release["tag_name"] == tag;
        let draft = release.get("draft");
        let draft_truth = match draft {
            Some(value) if same_tag => truthy(value),
            None if same_tag => return Err("missing module Release draft field".into()),
            _ => false,
        };
        if !regular_release(same_tag, draft_truth, truthy(&release["prerelease"])) {
            return Err(format!("unexpected module Release: {tag}").into());
        }
        let assets = release["assets"]
            .as_array()
            .ok_or("invalid module Release assets")?;
        for asset in assets {
            if asset
                .get("name")
                .is_none_or(|name| name.is_array() || name.is_object())
            {
                return Err("invalid module Release asset name".into());
            }
        }
        if release.get("id").is_none() {
            return Err("missing module Release id".into());
        }
        println!("Opened compiler Release {tag} for the pinned plan.");
        Ok(())
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let [option, root] = args else {
            eprintln!(
                "usage: trureturing-compiler-publication open-release-catalog --repository PATH"
            );
            return ExitCode::FAILURE;
        };
        if option != "--repository" {
            eprintln!("expected --repository PATH");
            return ExitCode::FAILURE;
        }
        match open(Path::new(root)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn missing_release_requires_the_json_status_or_an_entire_http_word() {
            for (n, body, absent) in [
                (404, "{}", true),
                (404, "not json", true),
                (404, r#"{"status":null}"#, false),
                (404, r#"{"status":"403","message":"HTTP 404"}"#, false),
                (404, r#"{"status":404.0}"#, false),
                (403, r#"{"status":"404"}"#, true),
                (403, r#"{"status":404}"#, true),
                (403, r#"{"status":"0404"}"#, false),
                (403, r#"{"status":["404"]}"#, false),
                (
                    403,
                    "HTTP 4040/HTTP 404_/aHTTP 404/HTTP 404甲/éHTTP 404/_HTTP 404",
                    false,
                ),
                (403, "HTTP 4040 HTTP 404: HTTP 4040", true),
                (422, "HTTP 404HTTP 404", false),
                (502, "connection interrupted", false),
                (500, "(HTTP 404)", true),
            ] {
                let error: Failure<Fault> = Failure::Http(HttpFailure::Response(n, body.to_owned()));
                assert_eq!(error.diagnostic(), format!("HTTP {n}: {body}"));
                assert_eq!(
                    matches!(error.action(Stage::Lookup), FailureAction::Create),
                    absent,
                    "{n} {body}"
                );
                assert!(matches!(error.action(Stage::Create), FailureAction::Reread));
                assert_eq!(
                    matches!(error.action(Stage::Reread), FailureAction::KeepCreateError),
                    absent
                );
                let Failure::Http(http) = error else {
                    unreachable!()
                };
                assert_eq!(http.status(), n);
                assert_eq!(http.missing::<Fault>(), absent);
            }
        }

        #[test]
        fn transport_failures_reread_only_after_attempted_creation() {
            let interrupted: Failure<Fault> = Failure::Http(HttpFailure::Interrupted);
            assert_eq!(interrupted.diagnostic(), "GitHub connection interrupted");
            assert!(matches!(
                interrupted.action(Stage::Create),
                FailureAction::Reread
            ));
            for stage in [Stage::Lookup, Stage::Reread] {
                assert!(matches!(
                    interrupted.action(stage),
                    FailureAction::ReturnError
                ));
            }
            let Failure::Http(http) = interrupted else {
                unreachable!()
            };
            assert_eq!(http.status(), 0);
            assert!(!http.missing::<Fault>());
            let other: Failure<Fault> = Failure::Other("HTTP 404".into());
            assert_eq!(other.diagnostic(), "HTTP 404");
            for stage in [Stage::Lookup, Stage::Create, Stage::Reread] {
                assert!(matches!(other.action(stage), FailureAction::ReturnError));
            }
        }

        #[test]
        fn staged_lookup_maps_only_a_missing_http_failure_to_null() {
            let read = |r| lookup_result::<Value, Fault>(r, Value::Null);
            assert_eq!(
                read(Ok(json!({"assets":[]}))).unwrap(),
                json!({"assets":[]})
            );
            assert_eq!(
                read(Err(Failure::Http(HttpFailure::Response(
                    403,
                    r#"{"status":404}"#.into()
                ))))
                .unwrap(),
                Value::Null
            );
            for err in [
                Failure::Http(HttpFailure::Interrupted),
                Failure::Http(HttpFailure::Response(404, r#"{"status":"403"}"#.into())),
                Failure::Other(Fault::from("HTTP 404")),
            ] {
                let msg = err.diagnostic();
                assert_eq!(read(Err(err)).unwrap_err(), msg);
            }
        }

        type Headers = std::collections::BTreeMap<String, String>;
        #[derive(Default)]
        struct Script {
            replies: std::collections::VecDeque<Reply<Headers>>,
            clock: std::collections::VecDeque<u128>,
            calls: Vec<(String, Option<String>, u64)>,
            waited: Vec<String>,
            advised: Vec<(u16, u8, usize)>,
        }
        impl Script {
            fn responses(codes: &[u16]) -> Self {
                let mut io = Self::default();
                for &code in codes {
                    let mut h = Headers::new();
                    if code == 429 {
                        h.insert("retry-after".into(), "2".into());
                    }
                    let body = if code == 200 || code == 201 {
                        br#"{"id":42}"#.to_vec()
                    } else {
                        format!("response {code}").into_bytes()
                    };
                    io.replies.push_back(Ok((code, h, body)));
                }
                io
            }
            fn bad_header(&mut self) {
                self.replies
                    .back_mut()
                    .unwrap()
                    .as_mut()
                    .unwrap()
                    .1
                    .insert("retry-after".into(), "invalid".into());
            }
        }
        impl Remote for Script {
            type Fault = Fault;
            type Data = Value;
            type Headers = Headers;
            fn nanos(&mut self) -> u128 {
                self.clock.pop_front().unwrap_or(200 * SECOND)
            }
            fn send(&mut self, path: &str, payload: Option<&str>, timeout: u64) -> Reply<Headers> {
                self.calls
                    .push((path.to_owned(), payload.map(str::to_owned), timeout));
                self.replies.pop_front().expect("unexpected request")
            }
            fn decode(bytes: &[u8]) -> Result<Value> {
                <&Catalog as Remote>::decode(bytes)
            }
            fn message(bytes: &[u8]) -> String {
                <&Catalog as Remote>::message(bytes)
            }
            fn delay(
                &mut self,
                status: u16,
                h: &Headers,
                message: &str,
                attempt: u8,
            ) -> Result<Option<u64>> {
                self.advised.push((status, attempt, message.len()));
                crate::catalog_rate::runtime::retry_delay(status, h, message, attempt)
            }
            fn wait_rate(&mut self, seconds: u64, method: &str) {
                self.waited.push(format!("{method} {seconds}"))
            }
            fn wait_get(&mut self, path: &str, delay: u8, code: u16) {
                self.waited.push(format!("{path} {code} {delay}"))
            }
            fn timeout() -> Fault {
                <&Catalog as Remote>::timeout()
            }
            fn rate_error(seconds: u64) -> Fault {
                <&Catalog as Remote>::rate_error(seconds)
            }
        }

        #[test]
        fn get_retries_server_failures_but_post_only_retries_rate_limits() {
            let path = "releases/tags/t";
            let mut io = Script::responses(&[500, 502, 504, 503]);
            assert_eq!(
                get(&mut io, path).unwrap_err().diagnostic(),
                "HTTP 503: response 503"
            );
            assert_eq!(io.calls, vec![(path.to_owned(), None, 120_000_000_000); 4]);
            assert_eq!(
                io.waited,
                [
                    "releases/tags/t 500 1",
                    "releases/tags/t 502 2",
                    "releases/tags/t 504 4"
                ]
            );
            let mut io = Script::responses(&[429, 503, 429, 200]);
            assert_eq!(get(&mut io, path).ok(), Some(json!({"id":42})));
            assert_eq!(io.waited, ["GET 2", "releases/tags/t 503 1", "GET 2"]);
            assert_eq!(io.advised, [(429, 0, 12), (503, 1, 12), (429, 0, 12)]);
            let mut io = Script::responses(&[429, 503]);
            assert_eq!(
                request(&mut io, "releases", Some("{}"))
                    .unwrap_err()
                    .diagnostic(),
                "HTTP 503: response 503"
            );
            assert_eq!(
                io.calls,
                vec![("releases".into(), Some("{}".into()), 120_000_000_000); 2]
            );
            assert_eq!(io.waited, ["POST 2"]);
        }

        #[test]
        fn read_uses_the_last_rate_header_and_at_most_seven_waits() {
            for invalid in [false, true] {
                let mut io = Script::responses(&[429; 8]);
                if invalid {
                    io.bad_header()
                }
                let expected = if invalid {
                    "invalid GitHub Retry-After header"
                } else {
                    "HTTP 429: response 429"
                };
                assert_eq!(get(&mut io, "tag").unwrap_err().diagnostic(), expected);
                assert_eq!(io.waited, ["GET 2"; 7]);
                assert_eq!(io.calls.len(), 8);
                assert_eq!(io.advised.last(), Some(&(429, 7, 12)));
            }
        }

        #[test]
        fn retries_do_not_spend_the_last_nanosecond() {
            for (code, budget, err) in [
                (503, 0, DEADLINE),
                (503, SECOND, "HTTP 503: response 503"),
                (429, 0, DEADLINE),
                (
                    429,
                    2 * SECOND,
                    "GitHub rate limit requires 2s beyond the remaining Release budget",
                ),
            ] {
                let mut io = Script::responses(&[code]);
                io.clock.extend([10 * SECOND + 1, budget]);
                assert_eq!(get(&mut io, "tag").unwrap_err().diagnostic(), err);
                assert_eq!(io.calls, [("tag".into(), None, 10_000_000_001)]);
                assert!(io.waited.is_empty());
            }
            let mut io = Script::responses(&[503, 200]);
            io.clock.extend([SECOND + 2, SECOND + 1, 0]);
            assert_eq!(get(&mut io, "tag").unwrap_err().diagnostic(), DEADLINE);
            assert_eq!(io.waited, ["tag 503 1"]);
            assert_eq!(io.calls.len(), 1);
            assert_eq!(io.replies.len(), 1);
        }

        #[test]
        fn diagnosis_truncates_bytes_before_decoding_only_for_failed_responses() {
            let mut io = Script::default();
            let mut body = vec![b'a'; 8191];
            body.extend("α!".as_bytes());
            io.replies.push_back(Ok((403, Headers::new(), body)));
            io.replies.push_back(Ok((
                200,
                Headers::new(),
                vec![b' '; 8193].into_iter().chain([b'4', b'2']).collect(),
            )));
            io.replies
                .push_back(Ok((201, Headers::new(), b"{".to_vec())));
            io.replies.push_back(Err(()));
            assert_eq!(
                get(&mut io, "t").unwrap_err().diagnostic(),
                format!("HTTP 403: {}�", "a".repeat(8191))
            );
            assert_eq!(get(&mut io, "t").ok(), Some(json!(42)));
            assert!(matches!(
                request(&mut io, "releases", Some("{}")),
                Err(Failure::Other(_))
            ));
            assert_eq!(get(&mut io, "t").unwrap_err().diagnostic(), INTERRUPTED);
            assert_eq!(io.advised, [(403, 0, 8194)]);
            assert!(io.waited.is_empty());
            assert_eq!(io.calls.len(), 4);
        }
    }
}
