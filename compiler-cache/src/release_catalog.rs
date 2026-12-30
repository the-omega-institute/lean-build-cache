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

        // verus-boundary 3a58702ffe2a8c7c5c7793664775a308188122e17e35a07d9d9a6b881dbbbcc7 Format the tag path for get and adapt the verified lookup_result to serde_json null and a boxed error.
        pub(crate) fn lookup(&self, tag: &str) -> Result<Value> {
            lookup_result(self.get(&format!("releases/tags/{tag}")), Value::Null).map_err(Into::into)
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

        fn remaining(&self) -> std::result::Result<Duration, Failure<Fault>> {
            self.deadline
                .checked_duration_since(Instant::now())
                .filter(|v| !v.is_zero())
                .ok_or_else(|| Failure::Other("Release operation deadline exhausted".into()))
        }

        fn request(
            &self,
            path: &str,
            payload: Option<&str>,
        ) -> std::result::Result<Value, Failure<Fault>> {
            let method = if payload.is_some() { "POST" } else { "GET" };
            for attempt in 0..8 {
                let timeout = self.remaining()?.min(Duration::from_secs(120));
                let response = crate::catalog_transport::runtime::request(
                    self.root,
                    &self.repository,
                    path,
                    &self.token,
                    payload,
                    timeout,
                )
                .map_err(|_| Failure::Http(HttpFailure::Interrupted))?;
                let status = response.status;
                if (200..300).contains(&status) {
                    return serde_json::from_slice(&response.body)
                        .map_err(|e| Failure::Other(e.into()));
                }
                let message =
                    String::from_utf8_lossy(&response.body[..response.body.len().min(8192)])
                        .into_owned();
                let delay = crate::catalog_rate::runtime::retry_delay(
                    status,
                    &response.headers,
                    &message,
                    attempt,
                )
                .map_err(Failure::Other)?;
                let Some(seconds) = delay.filter(|_| attempt < 7) else {
                    return Err(Failure::Http(HttpFailure::Response(status, message)));
                };
                let wait = Duration::from_secs(seconds);
                if wait >= self.remaining()? {
                    return Err(Failure::Other(format!(
                        "GitHub rate limit requires {seconds}s beyond the remaining Release budget"
                    ).into()));
                }
                eprintln!("GitHub rate limit: waiting {seconds}s before retrying {method}");
                std::thread::sleep(wait);
            }
            unreachable!()
        }

        fn get(&self, path: &str) -> std::result::Result<Value, Failure<Fault>> {
            for attempt in 0..4 {
                let error = match self.request(path, None) {
                    Err(Failure::Http(error)) => error,
                    result => return result,
                };
                let delay = get_retry_delay(error.status(), attempt);
                if delay == 0 {
                    return Err(Failure::Http(error));
                }
                if self.remaining()? <= Duration::from_secs(u64::from(delay)) {
                    return Err(Failure::Http(error));
                }
                eprintln!(
                    "Retrying GET {path} in {delay}s after HTTP {}.",
                    error.status()
                );
                std::thread::sleep(Duration::from_secs(u64::from(delay)));
            }
            unreachable!()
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
        let release = match observer.get(&path) {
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
                match observer.request("releases", Some(&wire)) {
                    Ok(release) => release,
                    Err(create)
                        if matches!(create.action(Stage::Create), FailureAction::Reread) =>
                    {
                        match observer.get(&path) {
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
    }
}
