//! Single authenticated GitHub API exchange for the Release catalog.
//! HTTP failure statuses belong to the caller's retry and publication policy.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit == if remaining_ms > 120000 { 120000u128 } else { remaining_ms },
    (limit == 0) == (remaining_ms == 0),
))]
fn timeout_ms(remaining_ms: u128) -> u128 {
    if remaining_ms > 120_000 {
        120_000
    } else {
        remaining_ms
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (token@.len() > 0 && forall|j: int| 0 <= j < token@.len() ==>
        33 <= (#[trigger] token@[j]) <= 126)
))]
fn bearer(token: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= token.len(),
            forall|j: int| 0 <= j < i ==> 33 <= (#[trigger] token@[j]) <= 126,
        decreases token.len() - i,
    ))]
    while i < token.len() {
        if token[i] < 33 || token[i] > 126 {
            return false;
        }
        i += 1;
    }
    !token.is_empty()
}

enum Head {
    Interim,
    Final,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(head => ensures
    (head is Interim) == (100 <= status < 200 && status != 101),
    (head is Final) == (200 <= status < 600),
    (head is Reject) == (status < 100 || status == 101 || status >= 600),
))]
fn classify(status: u16) -> Head {
    if status < 100 || status == 101 || status >= 600 {
        Head::Reject
    } else if status < 200 {
        Head::Interim
    } else {
        Head::Final
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

const INTERRUPTED: &str = "GitHub connection interrupted";

#[cfg(verus_keep_ghost)]
verus! {
spec fn boundary(s:Seq<u8>,b:u8,i:int)->bool{
    0<=i<=s.len() && (i==s.len() || s[i]==b)
        && forall|k:int|0<=k<i ==> (#[trigger] s[k])!=b
}
spec fn first(s:Seq<u8>,b:u8)->int{choose|i:int|boundary(s,b,i)}
spec fn read_line(s:Seq<u8>)->Option<(Seq<u8>,Seq<u8>)>{
    let i=first(s,10);
    if i==s.len(){None}else{
        let n=if i>0 && s[i-1]==13{i-1}else{i};
        Some((s.take(n),s.skip(i+1)))
    }
}
spec fn http_version(v:Seq<u8>)->bool{
    v=="HTTP/1.0".spec_bytes() || v=="HTTP/1.1".spec_bytes() ||
    v=="HTTP/2".spec_bytes() || v=="HTTP/3".spec_bytes()
}
spec fn decimal_status(s:Seq<u8>)->Option<u16>{
    if s.len()==3 && 48<=s[0]<=57 && 48<=s[1]<=57 && 48<=s[2]<=57{
        Some(((s[0]-48)*100+(s[1]-48)*10+s[2]-48) as u16)
    }else{None}
}
spec fn status_line(s:Seq<u8>)->Option<u16>{
    let i=first(s,32);
    if i==s.len() || !http_version(s.take(i)){None}
    else{
        let suffix=s.skip(i+1);
        decimal_status(suffix.take(first(suffix,32)))
    }
}
}

// Return the first delimiter or the length, preserving empty fields.
#[cfg_attr(verus_keep_ghost,verus_spec(i=>ensures
    boundary(s@,b,i as int),i==first(s@,b),
))]
fn delimiter(s: &[u8], b: u8) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|j:int|0<=j<i ==> (#[trigger] s@[j])!=b,
        decreases s.len()-i,
    ))]
    while i < s.len() && s[i] != b {
        i += 1
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(boundary(s@,b,i as int));
        assert(exists|k:int|boundary(s@,b,k));
        let n=first(s@,b);
        assert(boundary(s@,b,n));
        if n<i {assert(s@[n]!=b);}
        if i<n {assert(s@[i as int]!=b);}
    }
    i
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out{
        None=>read_line(rest@) is None,
        Some((text,tail))=>read_line(rest@)==Some((text@,tail@)) && tail.len()<rest.len() && tail@==rest@.skip(rest.len()-tail.len()),
    },
))]
fn line(rest: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = delimiter(rest, b'\n');
    if end == rest.len() {
        return None;
    }
    let n = if end > 0 && rest[end - 1] == b'\r' {
        end - 1
    } else {
        end
    };
    Some((&rest[..n], &rest[end + 1..]))
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(s@==version.spec_bytes())))]
fn same_bytes(s: &[u8], version: &str) -> bool {
    let other = version.as_bytes();
    if other.len() != s.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),s.len()==other.len(),other@==version.spec_bytes(),
            forall|j:int|0<=j<i ==> (#[trigger] s@[j])==other@[j],
        decreases s.len()-i,
    ))]
    while i < s.len() {
        if s[i] != other[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(s@,other@);}
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==status_line(s@)))]
fn status(s: &[u8]) -> Option<u16> {
    let end = delimiter(s, b' ');
    if end == s.len() {
        return None;
    }
    let version = &s[..end];
    if !same_bytes(version, "HTTP/1.0")
        && !same_bytes(version, "HTTP/1.1")
        && !same_bytes(version, "HTTP/2")
        && !same_bytes(version, "HTTP/3")
    {
        return None;
    }
    let rest = &s[end + 1..];
    let code = &rest[..delimiter(rest, b' ')];
    if code.len() != 3
        || code[0] < 48
        || code[0] > 57
        || code[1] < 48
        || code[1] > 57
        || code[2] < 48
        || code[2] > 57
    {
        return None;
    }
    Some(((code[0] - 48) as u16) * 100 + ((code[1] - 48) as u16) * 10 + ((code[2] - 48) as u16))
}

#[cfg(verus_keep_ghost)]
verus! {
type Fields=Map<Seq<char>,Seq<char>>;
trait Headers:Sized{
    spec fn entries(&self)->Fields;
    spec fn folded(bytes:Seq<u8>)->Seq<char>;
    spec fn latin1(bytes:Seq<u8>)->Seq<char>;
    fn empty()->(h:Self) ensures h.entries()==Map::empty();
    fn lower(bytes:&[u8])->(name:String)
        requires valid_name(bytes@),ensures name@==Self::folded(bytes@);
    fn contains(&self,name:&String)->(b:bool) ensures b==self.entries().contains_key(name@);
    fn store(&mut self,name:String,value:&[u8])
        requires !old(self).entries().contains_key(name@),
        ensures final(self).entries()==old(self).entries().insert(name@,Self::latin1(value@));
    fn drain(wire:Vec<u8>,prefix:usize)->(body:Vec<u8>)
        requires prefix<=wire.len(),ensures body@==wire@.skip(prefix as int);
}

spec fn valid_name(name:Seq<u8>)->bool{
    name.len()>0 && forall|j:int|0<=j<name.len() ==> 33<=(#[trigger] name[j])<=126
}
spec fn field<H:Headers>(headers:Fields,s:Seq<u8>)->Option<Fields>{
    let pos=first(s,58);
    let raw=s.take(pos);
    let key=H::folded(raw);
    if pos==s.len() || !valid_name(raw){None}
    else if headers.contains_key(key){Some(headers)}
    else{Some(headers.insert(key,H::latin1(s.skip(pos+1))))}
}

type Reply=Option<(u16,Fields,Seq<u8>)>;
spec fn scanned<H:Headers>(s:Seq<u8>,code:Option<u16>,headers:Fields)->Reply
    decreases s.len()
{
    match read_line(s){
        None=>None,
        Some((row,tail))=>{
            if tail.len()>=s.len(){None}
            else{match code{
                None=>match status_line(row){
                    None=>None,
                    Some(n)=>scanned::<H>(tail,Some(n),Map::empty()),
                },
                Some(n)=>if row.len()>0{
                    match field::<H>(headers,row){
                        None=>None,
                        Some(updated)=>scanned::<H>(tail,code,updated),
                    }
                }else if 100<=n<200 && n!=101{
                    scanned::<H>(tail,None,Map::empty())
                }else if 200<=n<600{Some((n,headers,tail))}
                else{None}
            }}
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Headers: Sized {
    fn empty() -> Self;
    fn lower(bytes: &[u8]) -> String;
    fn contains(&self, name: &String) -> bool;
    fn store(&mut self, name: String, value: &[u8]);
    fn drain(wire: Vec<u8>, prefix: usize) -> Vec<u8>;
}

// The first value wins, including when subsequent names differ in case.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    field::<H>(old(headers).entries(),s@)==if ok{Some(final(headers).entries())}else{None},
    !ok ==> final(headers).entries()==old(headers).entries(),
))]
fn add_header<H: Headers>(headers: &mut H, s: &[u8]) -> bool {
    let colon = delimiter(s, b':');
    if colon == s.len() || !bearer(&s[..colon]) {
        return false;
    }
    let name = H::lower(&s[..colon]);
    if !headers.contains(&name) {
        headers.store(name, &s[colon + 1..]);
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out{
        Err(e)=>e@==INTERRUPTED@ && scanned::<H>(wire@,None,Map::empty()) is None,
        Ok((n,h,bytes))=>200<=n<600 && scanned::<H>(wire@,None,Map::empty())==Some((n,h.entries(),bytes@)),
    },
))]
fn parse_wire<H: Headers>(wire: Vec<u8>) -> Result<(u16, H, Vec<u8>), &'static str> {
    let mut rest = wire.as_slice();
    let mut code = None;
    let mut headers = H::empty();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant rest.len()<=wire.len(),rest@==wire@.skip(wire.len()-rest.len()),
            scanned::<H>(wire@,None,Map::empty())==scanned::<H>(rest@,code,headers.entries()),
            code is None ==> headers.entries()==Map::<Seq<char>,Seq<char>>::empty(),
        decreases rest.len(),
    ))]
    loop {
        let Some((row, tail)) = line(rest) else {
            return Err(INTERRUPTED);
        };
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(tail@,wire@.skip(wire.len()-tail.len()));}
        let Some(n) = code else {
            code = status(row);
            if code.is_none() {
                return Err(INTERRUPTED);
            }
            rest = tail;
            continue;
        };
        if !row.is_empty() {
            if !add_header(&mut headers, row) {
                return Err(INTERRUPTED);
            }
            rest = tail;
            continue;
        }
        match classify(n) {
            Head::Interim => {
                rest = tail;
                code = None;
                headers = H::empty();
            }
            Head::Reject => return Err(INTERRUPTED),
            Head::Final => {
                let prefix = wire.len() - tail.len();
                return Ok((n, headers, H::drain(wire, prefix)));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use std::{
        collections::BTreeMap,
        error::Error,
        io::Write,
        path::Path,
        process::{Command, Stdio},
        time::Duration,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    pub struct Response {
        pub status: u16,
        pub headers: BTreeMap<String, String>,
        pub body: Vec<u8>,
    }

    fn slug(value: &str) -> bool {
        !matches!(value, "" | "." | "..")
            && value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    }

    fn command(
        root: &Path,
        repo: &str,
        path: &str,
        token: &str,
        payload: Option<&str>,
        timeout: Duration,
    ) -> Result<Command> {
        let ms = timeout_ms(timeout.as_millis());
        // curl interprets zero as an unlimited transfer.
        if ms == 0 {
            return Err("Release operation deadline exhausted".into());
        }
        if !bearer(token.as_bytes()) {
            return Err("invalid GitHub bearer token".into());
        }
        if !repo
            .split_once('/')
            .is_some_and(|(owner, name)| slug(owner) && slug(name))
            || path.is_empty()
            || path.starts_with('/')
            || path.contains("://")
            || path.contains(['\\', '#'])
            || !path.bytes().all(|b| b.is_ascii_graphic())
            || path.split('/').any(|part| matches!(part, "." | ".."))
        {
            return Err("invalid authenticated GitHub API address".into());
        }
        let url = format!("https://api.github.com/repos/{repo}/{path}");
        if url.contains(token) || payload.is_some_and(|body| body.contains(token)) {
            return Err("credential in GitHub request arguments".into());
        }
        let mut curl = Command::new("curl");
        curl.current_dir(root)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            // -q must be the first argument to suppress the default curl configuration.
            .args([
                "-q",
                "--silent",
                "--globoff",
                "--proto",
                "=https",
                "--max-redirs",
                "0",
            ])
            .args(["--suppress-connect-headers", "--include", "--max-time"])
            .arg(format!("{}.{:03}", ms / 1000, ms % 1000))
            .args(["--request", if payload.is_some() { "POST" } else { "GET" }])
            .args(["--header", "@-"])
            .args(["--header", "Accept: application/vnd.github+json"])
            .args(["--header", "User-Agent: trureturing-generation"]);
        if let Some(body) = payload {
            // In particular, curl must never interpret the payload as @filename.
            if !body.is_ascii() || serde_json::from_str::<serde_json::Value>(body).is_err() {
                return Err("expected ASCII JSON for GitHub POST".into());
            }
            curl.args([
                "--header",
                "Content-Type: application/json",
                "--data-binary",
                body,
            ]);
        }
        curl.args(["--url", &url]);
        Ok(curl)
    }

    fn authorize(mut input: impl Write, token: &str) -> std::io::Result<()> {
        writeln!(input, "Authorization: Bearer {token}")
    }

    /// Perform one exchange. Only transport and framing errors fail here.
    pub(crate) fn request(
        root: &Path,
        repo: &str,
        path: &str,
        token: &str,
        payload: Option<&str>,
        timeout: Duration,
    ) -> Result<Response> {
        let mut curl = command(root, repo, path, token, payload, timeout)?;
        let mut child = curl.spawn().map_err(|_| INTERRUPTED)?;
        if child
            .stdin
            .take()
            .is_none_or(|input| authorize(input, token).is_err())
        {
            let _ = child.kill();
            let _ = child.wait();
            return Err(INTERRUPTED.into());
        }
        let output = child.wait_with_output().map_err(|_| INTERRUPTED)?;
        if !output.status.success() {
            return Err(INTERRUPTED.into());
        }
        parse(output.stdout)
    }

    impl Headers for BTreeMap<String, String> {
        // verus-boundary fc343dd110b87da5e8fd1658311150a9ee4db2f8e37151763cc4b11569b4b95b Construct an empty native header map.
        fn empty() -> Self {
            BTreeMap::new()
        }
        // verus-boundary c3aaed72ad9976c0420c05f04e1e2095e0ec924d0d1ac7c8d568ba361639f524 Convert the screened graphic ASCII bytes to a lower-case native key.
        fn lower(bytes: &[u8]) -> String {
            std::str::from_utf8(bytes)
                .expect("graphic ASCII header name")
                .to_ascii_lowercase()
        }
        // verus-boundary f34ed7ca9c5424266b284714a952db24dda134e0357abfd1dc1a53f433355924 Observe whether the native map already has a value.
        fn contains(&self, name: &String) -> bool {
            self.contains_key(name)
        }
        // verus-boundary 5675f7880de40729315034fd4b2dca41c96821807d4cec17031529df124fec52 Store the first value after native ASCII trim and Latin-1 byte conversion.
        fn store(&mut self, name: String, value: &[u8]) {
            self.insert(
                name,
                value.trim_ascii().iter().copied().map(char::from).collect(),
            );
        }
        // verus-boundary 2b2c09338a1f86c051d78f857d2d3842b8cae904d32c512ecc753c33314a9ddf Drain the verified prefix from the original byte vector in place.
        fn drain(mut wire: Vec<u8>, prefix: usize) -> Vec<u8> {
            wire.drain(..prefix);
            wire
        }
    }
    // verus-boundary 7ab06fc57abd238941efe72d41ea554442ba36183f010aa0a7aa9d9ac8030463 Convert the verified response tuple and diagnostic into the native catalog result.
    pub(crate) fn parse(wire: Vec<u8>) -> Result<Response> {
        let (status, headers, body) = parse_wire(wire)?;
        Ok(Response {
            status,
            headers,
            body,
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const TOKEN: &str = "fixture-secret";
        const REPO: &str = "owner/repo";
        const PATH: &str = "releases/tags/lean-modules-abc";

        #[test]
        fn curl_receives_one_url_and_authorization_only_on_stdin() {
            let json = r#"{"name":"Lean \u00b7 cache"}"#;
            for (path, payload, method) in [(PATH, None, "GET"), ("releases", Some(json), "POST")] {
                let cmd = command(
                    Path::new("."),
                    REPO,
                    path,
                    TOKEN,
                    payload,
                    Duration::from_secs(180),
                )
                .unwrap();
                let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
                let pair = |key: &str, value: &str| args.windows(2).any(|w| w == [key, value]);
                assert_eq!(args[0], "-q");
                assert!(args.contains(&"--include"));
                assert!(args.contains(&"--globoff"));
                assert!(pair("--proto", "=https"));
                assert!(pair("--max-redirs", "0"));
                assert!(pair("--max-time", "120.000"));
                assert!(pair("--request", method));
                assert!(pair(
                    "--url",
                    &format!("https://api.github.com/repos/{REPO}/{path}")
                ));
                assert!(pair("--header", "@-"));
                assert!(pair("--header", "Accept: application/vnd.github+json"));
                assert!(pair("--header", "User-Agent: trureturing-generation"));
                assert_eq!(
                    pair("--header", "Content-Type: application/json"),
                    payload.is_some()
                );
                assert_eq!(pair("--data-binary", json), payload.is_some());
                assert!(args.iter().all(|arg| !arg.contains(TOKEN)));
                assert!(
                    !args
                        .iter()
                        .any(|arg| matches!(*arg, "--retry" | "-L" | "--location"))
                );
                let mut input = Vec::new();
                authorize(&mut input, TOKEN).unwrap();
                assert_eq!(input, b"Authorization: Bearer fixture-secret\n");
            }
        }

        #[test]
        fn invalid_requests_fail_before_spawn() {
            for (path, token, payload) in [
                (PATH, "", None),
                (PATH, "bad\r\nOther: value", None),
                ("https://example.invalid", TOKEN, None),
                ("releases/fixture-secret", TOKEN, None),
                ("releases", TOKEN, Some("@file")),
                ("releases", TOKEN, Some(r#"{"name":"\q"}"#)),
                ("releases", TOKEN, Some(r#"{"name":"fixture-secret"}"#)),
                ("releases", TOKEN, Some("\"non-ascii \u{b7}\"")),
            ] {
                let err = command(
                    Path::new("."),
                    REPO,
                    path,
                    token,
                    payload,
                    Duration::from_secs(1),
                )
                .unwrap_err();
                assert!(!err.to_string().contains(TOKEN));
            }
            assert!(command(Path::new("."), REPO, PATH, TOKEN, None, Duration::ZERO).is_err());
            let cmd = command(
                Path::new("."),
                REPO,
                PATH,
                TOKEN,
                None,
                Duration::from_millis(75),
            )
            .unwrap();
            assert!(cmd.get_args().any(|a| a == "0.075"));
        }

        #[test]
        fn only_final_headers_are_returned_and_body_is_opaque() {
            let bytes = b"HTTP/1.1 100 Continue\r\nX-Tmp: ignored\r\n\r\nHTTP/2 429 \r\nRetry-After: 7\r\nX-RateLimit-Remaining: 0\r\nDate: Thu, 01 Jan 1970 00:00:00 GMT\r\n\r\n\xff\0\r\n\r\nHTTP/1.1 200 OK";
            let reply = parse(bytes.to_vec()).unwrap();
            assert_eq!(reply.status, 429);
            assert_eq!(reply.headers.len(), 3);
            assert_eq!(reply.headers["retry-after"], "7");
            assert_eq!(reply.headers["x-ratelimit-remaining"], "0");
            assert_eq!(reply.headers["date"], "Thu, 01 Jan 1970 00:00:00 GMT");
            assert_eq!(reply.body, b"\xff\0\r\n\r\nHTTP/1.1 200 OK");
        }

        #[test]
        fn catalog_status_blocks_preserve_the_final_headers_and_opaque_suffix() {
            for (version, status) in [
                ("HTTP/1.0", 200),
                ("HTTP/1.1", 301),
                ("HTTP/2", 401),
                ("HTTP/3", 599),
            ] {
                let mut wire = format!(
                    "HTTP/3 100\nX-Test: old\n\nHTTP/1.1 199\r\n\r\n{version} {status} message\r\nX-TeSt:\t"
                )
                .into_bytes();
                wire.extend_from_slice(
                    b"\xff:1  \r\nx-test: second\r\nEmpty:\r\nEMPTY: second\n\n\r\n\0\xff",
                );
                let response = parse(wire).unwrap();
                assert_eq!(response.status, status);
                assert_eq!(response.headers.len(), 2);
                assert_eq!(response.headers["x-test"], "\u{ff}:1");
                assert_eq!(response.headers["empty"], "");
                assert_eq!(response.body, b"\r\n\0\xff");
            }
        }

        #[test]
        fn any_invalid_block_stops_before_later_valid_data() {
            for broken in [
                "HTTP/2 099",
                "HTTP/1.1 101",
                "HTTP/3 600",
                "HTTP/2 618",
                "HTTP/4 200",
                "HTTP/2  200",
                "HTTP/2 2000",
                "HTTP/2 2a0",
                "HTTP/2 20.",
                "HTTP/2 200\r\r",
                "HTTP/2 103\nBad Field: x",
                "HTTP/2 103\n: x",
                "HTTP/2 103\né: x",
                "HTTP/2 103\nbroken",
                "HTTP/2 200\nX\x7f: x",
            ] {
                let err = parse(format!("{broken}\n\nHTTP/2 200\n\nbody").into_bytes())
                    .err()
                    .expect(broken);
                assert_eq!(err.to_string(), "GitHub connection interrupted");
            }
            for broken in [
                b"HTTP/2 103\n\nHTTP/2 200\r".as_slice(),
                b"HTTP/2 200\nY: No LF",
                b"HTTP/2 200\n\xff: empty\n\n",
            ] {
                assert!(parse(broken.to_vec()).is_err());
            }
        }

        #[test]
        fn http_errors_keep_the_first_rate_limit_header() {
            let reply = parse(
                b"HTTP/1.1 403 Forbidden\r\nRetry-After: 5\r\nretry-after: 9\r\n\r\nlimited"
                    .to_vec(),
            )
            .unwrap();
            assert_eq!(reply.status, 403);
            assert_eq!(reply.headers["retry-after"], "5");
            assert_eq!(reply.body, b"limited");
        }

        #[test]
        fn redirect_is_a_response_and_broken_framing_is_an_error() {
            let reply =
                parse(b"HTTP/1.1 302 Found\nLocation: https://example.invalid/\n\n".to_vec())
                    .unwrap();
            assert_eq!(reply.status, 302);
            assert!(reply.body.is_empty());
            for bad in [
                "",
                "HTTP/1.1 100 Continue\r\n\r\n",
                "HTTP/2 20\n\n",
                "HTTP/2 200\nbroken\n\n",
                "HTTP/2 200\r\n",
            ] {
                assert!(parse(bad.as_bytes().to_vec()).is_err());
            }
        }
    }
}
