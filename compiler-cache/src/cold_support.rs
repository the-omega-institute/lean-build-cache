//! Admission for the historical aggregate-backed cold compiler entry.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum SparseRoute {
    Skip,
    SameCheckout,
    CompareAggregate,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == SparseRoute::Skip) <==> !has_preparer,
    (route == SparseRoute::SameCheckout) <==> (has_preparer && same_checkout),
    (route == SparseRoute::CompareAggregate) <==> (has_preparer && !same_checkout),
))]
fn sparse_route(has_preparer: bool, same_checkout: bool) -> SparseRoute {
    if !has_preparer {
        SparseRoute::Skip
    } else if same_checkout {
        SparseRoute::SameCheckout
    } else {
        SparseRoute::CompareAggregate
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (has_preparer && (same_checkout || (valid_consumer_pin && matching_pin))),
))]
fn sparse_supported(
    has_preparer: bool,
    same_checkout: bool,
    valid_consumer_pin: bool,
    matching_pin: bool,
) -> bool {
    match sparse_route(has_preparer, same_checkout) {
        SparseRoute::Skip => false,
        SparseRoute::SameCheckout => true,
        SparseRoute::CompareAggregate => valid_consumer_pin && matching_pin,
    }
}

pub mod runtime {
    use super::{SparseRoute, sparse_route, sparse_supported};
    use crate::publication_policy::{commit_id, equal_bytes, lowercase_hex};
    #[cfg(not(verus_keep_ghost))]
    use std::env;
    #[cfg(not(verus_keep_ghost))]
    use std::ffi::OsString;
    #[cfg(not(verus_keep_ghost))]
    use std::fs::OpenOptions;
    #[cfg(not(verus_keep_ghost))]
    use std::io::{self, Write};
    #[cfg(not(verus_keep_ghost))]
    use std::os::unix::process::ExitStatusExt;
    #[cfg(not(verus_keep_ghost))]
    use std::path::Path;
    #[cfg(not(verus_keep_ghost))]
    use std::process::{Command, ExitCode, ExitStatus, Stdio};
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

    const ACTION: &str = ".github/actions/lean-compile-layer/action.yml";
    const DRIVER: &str = "tools/scripts/worktree/lean_compile_layers.py";
    const PREPARER: &str = ".github/actions/lean-cache-release-seed/prepare-compiler.sh";
    const PIN: &str = "Meta/tools-release.json";

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Termination: Sized {
        spec fn exit(&self) -> Option<i32>;
        spec fn killed(&self) -> Option<i32>;
        fn number(&self) -> (n:Option<i32>) ensures n == self.exit();
        // A Unix wait status cannot overflow the original 128 + signal.
        fn signal_number(&self) -> (n:Option<i32>)
            ensures n == self.killed(), n matches Some(k) ==> k <= i32::MAX - 128;
    }

    spec fn exit_byte<T: Termination>(s: &T) -> u8 {
        match s.exit() {
            Some(n) => n as u8,
            None => match s.killed() { Some(k) => (128 + k) as u8, None => 128u8 },
        }
    }

    trait Shell: Sized {
        type Status: Termination;
        type Error;
        spec fn captured(self, program:&str, args:Seq<&str>) -> (Self, Result<(Self::Status, Vec<u8>), Self::Error>);
        fn capture(&mut self, program:&str, args:&[&str]) -> (r:Result<(Self::Status, Vec<u8>), Self::Error>)
            ensures (*final(self), r) == old(self).captured(program, args@);
    }

    spec fn trim_lf(bytes:Seq<u8>) -> Seq<u8>
        decreases bytes.len()
    {
        if bytes.len() > 0 && bytes.last() == 10 {
            trim_lf(bytes.drop_last())
        } else { bytes }
    }
    spec fn as_bytes<E>(r:Result<(u8,Vec<u8>),E>) -> Result<(u8,Seq<u8>),E> {
        match r { Err(e) => Err(e), Ok((exit,v)) => Ok((exit,v@)) }
    }
    spec fn observed<S:Shell>(io:S, program:&str, args:Seq<&str>) -> (S,Result<(u8,Seq<u8>),S::Error>) {
        match io.captured(program,args) {
            (after,Err(e)) => (after,Err(e)),
            (after,Ok((s,bytes))) => (after,Ok((exit_byte(&s),trim_lf(bytes@)))),
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Termination {
        fn number(&self) -> Option<i32>;
        fn signal_number(&self) -> Option<i32>;
    }

    #[cfg(not(verus_keep_ghost))]
    trait Shell {
        type Status: Termination;
        type Error;
        fn capture(
            &mut self,
            program: &str,
            args: &[&str],
        ) -> Result<(Self::Status, Vec<u8>), Self::Error>;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(n=>ensures n==exit_byte(&status)))]
    fn code<T: Termination>(status: T) -> u8 {
        if let Some(n) = status.number() {
            return n as u8;
        }
        let signal = match status.signal_number() {
            Some(k) => k,
            None => 0,
        };
        (128 + signal) as u8
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures
        (*final(io),as_bytes(r))==observed(*old(io),program,args@)
    ))]
    fn observe<S: Shell>(
        io: &mut S,
        program: &str,
        args: &[&str],
    ) -> Result<(u8, Vec<u8>), S::Error> {
        let (status, mut value) = io.capture(program, args)?;
        #[cfg(verus_keep_ghost)]
        let target: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(trim_lf(value@)));
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant trim_lf(value@)==target@,
            decreases value.len(),
        ))]
        while value.len() > 0 && value[value.len() - 1] == b'\n' {
            value.pop();
        }
        Ok((code(status), value))
    }

    #[cfg(not(verus_keep_ghost))]
    struct Native;

    #[cfg(not(verus_keep_ghost))]
    impl Termination for ExitStatus {
        // verus-boundary d7f706168b1162342dfad9d3eb91b9b3dbb503b7b2eca6d2e504ed60769d2981 Observe the native Unix exit code without inferring it from the signal.
        fn number(&self) -> Option<i32> {
            self.code()
        }
        // verus-boundary 2de938c32ab189577dffba620db74bc24eb32b1ea95a3972b5e3e54f9cb88a14 Return the Unix signal from the wait status, small enough for adding 128 in i32.
        fn signal_number(&self) -> Option<i32> {
            self.signal()
        }
    }
    #[cfg(not(verus_keep_ghost))]
    impl Shell for Native {
        type Status = ExitStatus;
        type Error = io::Error;
        // verus-boundary 6604596485e03a791bdeca9872400d27a4d7d4717981497649e22ed254809899 Launch the specified command once with inherited stderr, returning its exit status and unmodified stdout or the original I/O error.
        fn capture(&mut self, program: &str, args: &[&str]) -> io::Result<(ExitStatus, Vec<u8>)> {
            let output = Command::new(program)
                .args(args)
                .stderr(Stdio::inherit())
                .output()?;
            Ok((output.status, output.stdout))
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Output: Sized {
        type Path;
        type Fault;
        spec fn variable(self,key:Seq<char>) -> (Self, Option<Self::Path>);
        spec fn empty(path:&Self::Path) -> bool;
        spec fn fault(msg:Seq<char>) -> Self::Fault;
        spec fn appended(self,path:Self::Path,line:Seq<u8>) -> (Self,Result<(),Self::Fault>);

        fn path(&mut self,key:&str) -> (p:Option<Self::Path>)
            ensures (*final(self),p)==old(self).variable(key@);
        fn is_empty(path:&Self::Path) -> (b:bool) ensures b==Self::empty(path);
        fn error(msg:&'static str) -> (e:Self::Fault) ensures e==Self::fault(msg@);
        fn append(&mut self,path:Self::Path,line:&[u8]) -> (r:Result<(),Self::Fault>)
            ensures (*final(self),r)==old(self).appended(path,line@);
    }
    spec fn emitted<O:Output>(io:O,line:Seq<u8>) -> (O,Result<(),O::Fault>) {
        let (after,path)=io.variable("GITHUB_OUTPUT"@);
        match path {
            Some(p) if !O::empty(&p) => after.appended(p,line),
            _ => (after, Err(O::fault("GITHUB_OUTPUT is required"@))),
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Output {
        type Path;
        type Fault;
        fn path(&mut self, key: &str) -> Option<Self::Path>;
        fn is_empty(path: &Self::Path) -> bool;
        fn error(msg: &'static str) -> Self::Fault;
        fn append(&mut self, path: Self::Path, line: &[u8]) -> Result<(), Self::Fault>;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures
        (*final(io),r)==emitted(*old(io),line@)
    ))]
    fn emit<O: Output>(io: &mut O, line: &[u8]) -> Result<(), O::Fault> {
        if let Some(path) = io.path("GITHUB_OUTPUT") {
            if !O::is_empty(&path) {
                return io.append(path, line);
            }
        }
        Err(O::error("GITHUB_OUTPUT is required"))
    }

    #[cfg(not(verus_keep_ghost))]
    impl Output for Native {
        type Path = OsString;
        type Fault = io::Error;
        // verus-boundary 3aad2a1b21cb0ea8c56bdd18a6db62058c8a237b71cba55b9b22a363953b1766 Read the supplied environment variable as an OS string, preserving non-UTF-8 paths.
        fn path(&mut self, key: &str) -> Option<OsString> {
            env::var_os(key)
        }
        // verus-boundary cdb7ae5f5f1a5031efb6145f2b6ad695f9576127041f58908b24f2f3b7c05652 Expose the platform OS string emptiness predicate.
        fn is_empty(path: &OsString) -> bool {
            path.is_empty()
        }
        // verus-boundary c00bcf05bb1a63db7f5102e3c375230f7e42dbab5bdec57528e9821e129a3dc7 Convert the supplied static diagnostic to the existing I/O error kind.
        fn error(msg: &'static str) -> io::Error {
            io::Error::other(msg)
        }
        // verus-boundary ce942bf1c92a148dc01b6b080123537df9075aa996a1ee45bd49dba19b708cd3 Open the supplied path in native create-and-append mode and write all supplied bytes or return the first open or write error.
        fn append(&mut self, path: OsString, line: &[u8]) -> io::Result<()> {
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)?
                .write_all(line)
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Checkout: Output {
        type Install: Termination;
        spec fn file(self,path:Seq<char>) -> (Self,bool);
        spec fn installed(self,program:Seq<char>,arg:Seq<char>) -> (Self,Result<Self::Install,Self::Fault>);
        spec fn completed(s:&Self::Install) -> bool;

        fn is_file(&mut self,path:&str) -> (b:bool) ensures (*final(self),b)==old(self).file(path@);
        fn install(&mut self,program:&str,arg:&str) -> (r:Result<Self::Install,Self::Fault>)
            ensures (*final(self),r)==old(self).installed(program@,arg@);
        fn success(s:&Self::Install) -> (b:bool) ensures b==Self::completed(s);
    }
    spec fn probed<C:Checkout>(io:C) -> (C,Result<Option<u8>,C::Fault>) {
        let (checked,present)=io.file(ACTION@);
        if !present { (checked,Ok(Some(0u8))) }
        else {
            match checked.installed("python3"@,".github/scripts/install-tools.py"@) {
                (after,Err(e)) => (after,Err(e)),
                (after,Ok(s)) => if !C::completed(&s) { (after,Ok(Some(exit_byte(&s)))) }
                else {
                    let (driver,exists)=after.file(DRIVER@);
                    if !exists { (driver,Ok(Some(1u8))) }
                    else {
                        match emitted(driver,"supported=true\n".spec_bytes()) {
                            (out,Err(e)) => (out,Err(e)),
                            (out,Ok(())) => {
                                let (next,preparer)=out.file(PREPARER@);
                                (next,Ok(if preparer { None } else { Some(0u8) }))
                            },
                        }
                    }
                }
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Checkout: Output {
        type Install: Termination;
        fn is_file(&mut self, path: &str) -> bool;
        fn install(&mut self, program: &str, arg: &str) -> Result<Self::Install, Self::Fault>;
        fn success(s: &Self::Install) -> bool;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Checkout for Native {
        type Install = ExitStatus;
        // verus-boundary 0f19a66ec2f3179703a550bdc3a786493715f2dbc9257a9d68584c2eee66161b Observe whether the supplied native path is a file, preserving Path::is_file behavior on inaccessible paths.
        fn is_file(&mut self, path: &str) -> bool {
            Path::new(path).is_file()
        }
        // verus-boundary 5a126696a98beef489517a76678b021f052a514cd70ca6b55cfde53b9c32dddf Run the specified installer and argument via Command::status with inherited streams and return its native wait status or I/O error.
        fn install(&mut self, program: &str, arg: &str) -> io::Result<ExitStatus> {
            Command::new(program).arg(arg).status()
        }
        // verus-boundary 3f9dcc73f97f1d5dea80f7229df22d80288c76c0305a751a885995a572ba9aca Read the success flag of the original wait status before converting any failure to an exit byte.
        fn success(s: &ExitStatus) -> bool {
            s.success()
        }
    }

    // A returned exit byte ends the command. Only a present preparer
    // after the first successful append proceeds to sparse admission.
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(io),r)==probed(*old(io))
    ))]
    fn probe<C: Checkout>(io: &mut C) -> Result<Option<u8>, C::Fault> {
        if !io.is_file(ACTION) {
            return Ok(Some(0));
        }
        // The selected source owns aggregate installation and its archive checks.
        let installed = io.install("python3", ".github/scripts/install-tools.py")?;
        if !C::success(&installed) {
            return Ok(Some(code(installed)));
        }
        if !io.is_file(DRIVER) {
            return Ok(Some(1));
        }
        emit(io, "supported=true\n".as_bytes())?;
        Ok(if io.is_file(PREPARER) { None } else { Some(0) })
    }

    #[derive(Debug, PartialEq, Eq)]
    enum Pin {
        Exit(u8),
        Compared(bool),
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn hex_digits(bytes: Seq<u8>,width:nat)->bool {
        bytes.len()==width && forall|j:int| 0<=j<bytes.len() ==>
           (('0' as u8) <= (#[trigger] bytes[j]) <= ('9' as u8)
            || ('a' as u8) <= bytes[j] <= ('f' as u8))
    }

    trait Remote: Shell {
        spec fn variable_text(self,key: Seq<char>)->(Self,Result<String,Self::Error>);
        spec fn address(repo: Seq<char>,path: Seq<char>,consumer:Seq<u8>)->String;
        spec fn borrowed(text:&String)->&str;
        fn repository(&mut self,key:&str)->(r:Result<String,Self::Error>)
            ensures (*final(self),r)==old(self).variable_text(key@);
        fn endpoint(repo:&String,path:&str,consumer:&[u8])->(s:String)
            requires hex_digits(consumer@,40)
            ensures s==Self::address(repo@,path@,consumer@);
        fn borrow(text:&String)->(s:&str) ensures s==Self::borrowed(text), s@==text@;
    }

    spec fn pins<R:Remote>(io:R,consumer:Seq<u8>)->(R,Result<Pin,R::Error>) {
        match io.variable_text("GITHUB_REPOSITORY"@) {
            (after,Err(e))=>(after,Err(e)),
            (after,Ok(repo))=>{
                let endpoint=R::address(repo@,PIN@,consumer);
                let args=seq!["api","-H","Accept: application/vnd.github.raw+json",R::borrowed(&endpoint),"--jq",".sha256"];
                match observed(after,"gh",args) {
                    (next,Err(e))=>(next,Err(e)),
                    (next,Ok((exit,upstream)))=>if exit!=0 { (next,Ok(Pin::Exit(exit))) }
                    else if !hex_digits(upstream,64) { (next,Ok(Pin::Exit(1u8))) }
                    else {
                        match observed(next,"jq",seq!["-er",".sha256",PIN]) {
                            (out,Err(e))=>(out,Err(e)),
                            (out,Ok((rc,local)))=>(out,Ok(Pin::Compared(rc==0 && local==upstream))),
                        }
                    },
                }
            },
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Remote: Shell {
        fn repository(&mut self, key: &str) -> Result<String, Self::Error>;
        fn endpoint(repo: &String, path: &str, consumer: &[u8]) -> String;
        fn borrow(text: &String) -> &str;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Remote for Native {
        // verus-boundary 47922208778bce3cf58c59e939731536c1ff4cb6ea67be3e6f6efbfdd49448be Read the supplied repository variable with its original Unicode and I/O error mapping.
        fn repository(&mut self, key: &str) -> io::Result<String> {
            env::var(key).map_err(io::Error::other)
        }
        // verus-boundary f575532215824c2915a3760e19a793478b0a7b4ec6ee84104520cf8b2b7c74e7 Format the GitHub contents path using the supplied repository, path and proven 40-digit ASCII commit.
        fn endpoint(repo: &String, path: &str, consumer: &[u8]) -> String {
            let consumer = std::str::from_utf8(consumer).expect("validated ASCII SHA");
            format!("repos/{repo}/contents/{path}?ref={consumer}")
        }
        // verus-boundary 55a4c5e70e0c46f5d390923000bef5a0e3bbac2ecea3c77d58c851e62405c28d Borrow a native string for the exact endpoint argument without reallocating or changing its contents.
        fn borrow(text: &String) -> &str {
            text
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>
        requires hex_digits(consumer@,40),
        ensures (*final(io),r)==pins(*old(io),consumer@),
    ))]
    fn compare<R: Remote>(io: &mut R, consumer: &[u8]) -> Result<Pin, R::Error> {
        let repo = io.repository("GITHUB_REPOSITORY")?;
        let endpoint = R::endpoint(&repo, PIN, consumer);
        let (exit, upstream) = observe(
            io,
            "gh",
            &[
                "api",
                "-H",
                "Accept: application/vnd.github.raw+json",
                R::borrow(&endpoint),
                "--jq",
                ".sha256",
            ],
        )?;
        if exit != 0 {
            return Ok(Pin::Exit(exit));
        }
        if !lowercase_hex(&upstream, 64) {
            return Ok(Pin::Exit(1));
        }
        let (exit, local) = observe(io, "jq", &["-er", ".sha256", PIN])?;
        // The historical RHS is a command substitution inside a comparison.
        Ok(Pin::Compared(exit == 0 && equal_bytes(&local, &upstream)))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn finish_sparse<C:Output>(io:C,enabled:bool) -> (C,Result<u8,C::Fault>) {
        if enabled {
            match emitted(io,"sparse=true\n".spec_bytes()) {
                (out,Err(e))=>(out,Err(e)),
                (out,Ok(()))=>(out,Ok(0u8)),
            }
        } else { (io,Ok(0u8)) }
    }
    spec fn sparse<C:Checkout+Remote<Error=C::Fault>>(io:C,consumer:Seq<u8>) -> (C,Result<u8,C::Fault>) {
        if !hex_digits(consumer,40) {
            (io,Err(C::fault("expected a full sparse consumer commit SHA"@)))
        } else {
            match observed(io,"git",seq!["rev-parse","HEAD"]) {
                (next,Err(e))=>(next,Err(e)),
                (next,Ok((exit,head)))=>if exit!=0 { (next,Ok(exit)) }
                else if !hex_digits(head,40) { (next,Err(C::fault("expected a full selected-source commit SHA"@))) }
                else if head == consumer { finish_sparse(next,true) }
                else {
                    match pins(next,consumer) {
                        (out,Err(e))=>(out,Err(e)),
                        (out,Ok(Pin::Exit(rc)))=>(out,Ok(rc)),
                        (out,Ok(Pin::Compared(same)))=>finish_sparse(out,same),
                    }
                },
            }
        }
    }
    spec fn supported<C:Checkout+Remote<Error=C::Fault>>(io:C,consumer:Seq<u8>) -> (C,Result<u8,C::Fault>) {
        match probed(io) {
            (out,Err(e))=>(out,Err(e)),
            (out,Ok(Some(exit)))=>(out,Ok(exit)),
            (out,Ok(None))=>sparse(out,consumer),
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        (*final(io),r)==supported(*old(io),consumer@)
    ))]
    fn support<C: Checkout + Remote<Error = C::Fault>>(
        io: &mut C,
        consumer: &[u8],
    ) -> Result<u8, C::Fault> {
        if let Some(exit) = probe(io)? {
            return Ok(exit);
        }
        if !commit_id(consumer) {
            return Err(C::error("expected a full sparse consumer commit SHA"));
        }
        let (exit, selected) = observe(io, "git", &["rev-parse", "HEAD"])?;
        if exit != 0 {
            return Ok(exit);
        }
        if !commit_id(&selected) {
            return Err(C::error("expected a full selected-source commit SHA"));
        }
        let same_checkout = equal_bytes(&selected, consumer);
        let (valid_pin, matching_pin) = match sparse_route(true, same_checkout) {
            SparseRoute::CompareAggregate => match compare(io, consumer)? {
                Pin::Exit(code) => return Ok(code),
                Pin::Compared(same) => (true, same),
            },
            _ => (false, false),
        };
        if sparse_supported(true, same_checkout, valid_pin, matching_pin) {
            emit(io, "sparse=true\n".as_bytes())?;
        }
        Ok(0)
    }

    const USAGE: &str = "usage: cold-compiler-support --sparse-consumer SHA";
    const PREFIX: &str = "cold-compiler-support: ";

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Console:Checkout + Remote<Error=Self::Fault> {
        type Arg;
        spec fn bytes(a:&Self::Arg)->Seq<u8>;
        spec fn usage_sent(self,text:Seq<char>)->Self;
        spec fn reported(self,prefix:Seq<char>,error:Self::Fault)->Self;
        fn encoded(a:&Self::Arg)->(b:&[u8]) ensures b@==Self::bytes(a);
        fn usage(&mut self,text:&str) ensures *final(self)==old(self).usage_sent(text@);
        fn report(&mut self,prefix:&str,error:Self::Fault) ensures *final(self)==old(self).reported(prefix@,error);
    }

    spec fn completed<C:Console>(io:C,args:Seq<C::Arg>)->(C,u8) {
        if args.len()!=2 || C::bytes(&args[0])!="--sparse-consumer".spec_bytes() {
            (io.usage_sent(USAGE@),2u8)
        } else {
            match supported(io,C::bytes(&args[1])) {
                (out,Ok(code))=>(out,code),
                (out,Err(e))=>(out.reported(PREFIX@,e),1u8),
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Console: Checkout + Remote<Error = Self::Fault> {
        type Arg;
        fn encoded(a: &Self::Arg) -> &[u8];
        fn usage(&mut self, text: &str);
        fn report(&mut self, prefix: &str, error: Self::Fault);
    }

    #[cfg(not(verus_keep_ghost))]
    impl Console for Native {
        type Arg = OsString;
        // verus-boundary be9d530982ac191b84157eeceb7ae1f2f22ec923a63850c79ff51bfdfe369621 Borrow the OS argument encoding on Unix without replacing non-UTF-8 bytes.
        fn encoded(a: &OsString) -> &[u8] {
            a.as_encoded_bytes()
        }
        // verus-boundary b759ed73f3074b1ba16af6a5e4d98e3b7b889f181538cf85ac02b16ba3ee7ecc Print the supplied usage line to the existing standard error stream.
        fn usage(&mut self, text: &str) {
            eprintln!("{text}");
        }
        // verus-boundary 07eaf750a6faacc82609799844f7469a4f13f05df2b4374e851093936caa94af Print the supplied diagnostic prefix and native I/O error on one standard error line.
        fn report(&mut self, prefix: &str, error: io::Error) {
            eprintln!("{prefix}{error}");
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(rc=>ensures
        (*final(io),rc)==completed(*old(io),args@)
    ))]
    fn command<C: Console>(io: &mut C, args: &[C::Arg]) -> u8 {
        if args.len() != 2 || !equal_bytes(C::encoded(&args[0]), "--sparse-consumer".as_bytes()) {
            io.usage(USAGE);
            return 2;
        }
        match support(io, C::encoded(&args[1])) {
            Ok(code) => code,
            Err(error) => {
                io.report(PREFIX, error);
                1
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 503caca0985651cf058c88b010c62635c6b5f7aeb9cbc865d5cd3b7b0df86a7f Supply native services and the original argument slice, then convert the verified byte directly to a platform exit code.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(command(&mut Native, args))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn status_prefers_the_exit_byte_and_uses_signal_or_128_only_when_absent() {
            struct Report(Option<i32>, Option<i32>);
            impl Termination for Report {
                fn number(&self) -> Option<i32> {
                    self.0
                }
                fn signal_number(&self) -> Option<i32> {
                    assert!(self.0.is_none());
                    self.1
                }
            }
            assert_eq!(code(Report(Some(257), Some(9))), 1);
            assert_eq!(code(Report(Some(-1), None)), 255);
            assert_eq!(code(Report(None, None)), 128);
            assert_eq!(code(ExitStatus::from_raw(42 << 8)), 42);
            assert_eq!(code(ExitStatus::from_raw(9)), 137);
        }

        #[test]
        fn observations_strip_only_trailing_lf_and_keep_status_raw_bytes_and_first_error() {
            struct Capture(Option<io::Result<(ExitStatus, Vec<u8>)>>);
            impl Shell for Capture {
                type Status = ExitStatus;
                type Error = io::Error;
                fn capture(
                    &mut self,
                    program: &str,
                    args: &[&str],
                ) -> io::Result<(ExitStatus, Vec<u8>)> {
                    assert_eq!((program, args), ("git", &["rev-parse", "HEAD"][..]));
                    self.0.take().unwrap()
                }
            }
            for (source, expected) in [
                (&b"\xff\n\x00 \r\n\n"[..], &b"\xff\n\x00 \r"[..]),
                (b"left\nright ", b"left\nright "),
                (b"\n\n", b""),
                (b"", b""),
            ] {
                let mut shell = Capture(Some(Ok((ExitStatus::from_raw(7 << 8), source.into()))));
                assert_eq!(
                    observe(&mut shell, "git", &["rev-parse", "HEAD"]).unwrap(),
                    (7, expected.to_vec())
                );
                assert!(shell.0.is_none());
            }
            let mut shell = Capture(Some(Err(io::Error::other("capture"))));
            assert_eq!(
                observe(&mut shell, "git", &["rev-parse", "HEAD"])
                    .unwrap_err()
                    .to_string(),
                "capture"
            );
        }

        #[test]
        fn output_requires_a_nonempty_path_and_preserves_the_first_append_failure() {
            struct Sink(Option<OsString>, usize, usize);
            impl Output for Sink {
                type Path = OsString;
                type Fault = io::Error;
                fn path(&mut self, key: &str) -> Option<OsString> {
                    assert_eq!(key, "GITHUB_OUTPUT");
                    self.1 += 1;
                    self.0.clone()
                }
                fn is_empty(p: &OsString) -> bool {
                    Native::is_empty(p)
                }
                fn error(s: &'static str) -> io::Error {
                    Native::error(s)
                }
                fn append(&mut self, p: OsString, line: &[u8]) -> io::Result<()> {
                    assert_eq!(Some(p), self.0);
                    assert_eq!(line, b"supported=true\n");
                    self.2 += 1;
                    Err(io::Error::other("append"))
                }
            }
            for value in [None, Some(OsString::new()), Some(" ".into())] {
                let exists = value.as_deref() == Some(std::ffi::OsStr::new(" "));
                let mut out = Sink(value, 0, 0);
                let error = emit(&mut out, b"supported=true\n").unwrap_err();
                assert_eq!(
                    error.to_string(),
                    if exists {
                        "append"
                    } else {
                        "GITHUB_OUTPUT is required"
                    }
                );
                assert_eq!((out.1, out.2), (1, usize::from(exists)));
            }
        }

        #[test]
        fn native_output_creates_then_appends_without_truncating_or_adding_newlines() {
            use std::fs;
            let dir = env::temp_dir().join(format!("cold-output-{}", std::process::id()));
            fs::create_dir(&dir).unwrap();
            let path = dir.join("output").into_os_string();
            Native.append(path.clone(), b"other=1\n").unwrap();
            Native.append(path.clone(), b"supported=true\n").unwrap();
            Native.append(path.clone(), b"sparse=true\n").unwrap();
            assert_eq!(
                fs::read(&path).unwrap(),
                b"other=1\nsupported=true\nsparse=true\n"
            );
            assert!(Native.append(dir.clone().into_os_string(), b"x").is_err());
            fs::remove_file(path).unwrap();
            fs::remove_dir(dir).unwrap();
        }

        use std::collections::VecDeque;

        #[derive(Debug)]
        enum Event {
            Diagnostic(&'static str),
            Repository(io::Result<String>),
            Capture(
                &'static str,
                &'static [&'static str],
                io::Result<(ExitStatus, Vec<u8>)>,
            ),
            File(&'static str, bool),
            Install(io::Result<ExitStatus>),
            Path,
            Write(&'static [u8], io::Result<()>),
        }

        #[derive(Default)]
        struct Script(VecDeque<Event>);
        impl Script {
            fn take(&mut self) -> Event {
                self.0.pop_front().expect("unexpected operation")
            }
            fn done(&self) {
                assert!(self.0.is_empty(), "{:?}", self.0);
            }
        }
        impl Output for Script {
            type Path = OsString;
            type Fault = io::Error;
            fn path(&mut self, key: &str) -> Option<OsString> {
                assert_eq!(key, "GITHUB_OUTPUT");
                assert!(matches!(self.take(), Event::Path));
                Some("result".into())
            }
            fn is_empty(path: &OsString) -> bool {
                Native::is_empty(path)
            }
            fn error(msg: &'static str) -> io::Error {
                Native::error(msg)
            }
            fn append(&mut self, path: OsString, line: &[u8]) -> io::Result<()> {
                assert_eq!(path, "result");
                let Event::Write(expected, res) = self.take() else {
                    panic!("expected append")
                };
                assert_eq!(line, expected);
                res
            }
        }
        impl Checkout for Script {
            type Install = ExitStatus;
            fn is_file(&mut self, path: &str) -> bool {
                let Event::File(expected, found) = self.take() else {
                    panic!("expected file observation")
                };
                assert_eq!(path, expected);
                found
            }
            fn install(&mut self, program: &str, arg: &str) -> io::Result<ExitStatus> {
                assert_eq!(
                    (program, arg),
                    ("python3", ".github/scripts/install-tools.py")
                );
                let Event::Install(res) = self.take() else {
                    panic!("expected install")
                };
                res
            }
            fn success(status: &ExitStatus) -> bool {
                Native::success(status)
            }
        }
        const LAYER: &str = ".github/actions/lean-compile-layer/action.yml";
        const SCRIPT: &str = "tools/scripts/worktree/lean_compile_layers.py";
        const SEED: &str = ".github/actions/lean-cache-release-seed/prepare-compiler.sh";

        fn installed() -> Script {
            Script(
                [
                    Event::File(LAYER, true),
                    Event::Install(Ok(ExitStatus::from_raw(0))),
                ]
                .into(),
            )
        }
        fn checkout(preparer: bool) -> Script {
            let mut s = installed();
            s.0.extend([
                Event::File(SCRIPT, true),
                Event::Path,
                Event::Write(b"supported=true\n", Ok(())),
                Event::File(SEED, preparer),
            ]);
            s
        }

        #[test]
        fn absent_action_failed_installer_and_missing_driver_stop_before_any_output() {
            let mut missing = Script([Event::File(LAYER, false)].into());
            assert_eq!(probe(&mut missing).unwrap(), Some(0));
            missing.done();
            for (raw, exit) in [(12 << 8, 12), (9, 137)] {
                let mut s = Script(
                    [
                        Event::File(LAYER, true),
                        Event::Install(Ok(ExitStatus::from_raw(raw))),
                    ]
                    .into(),
                );
                assert_eq!(probe(&mut s).unwrap(), Some(exit));
                s.done();
            }
            let mut s = Script(
                [
                    Event::File(LAYER, true),
                    Event::Install(Err(io::Error::other("installer"))),
                ]
                .into(),
            );
            assert_eq!(probe(&mut s).unwrap_err().to_string(), "installer");
            s.done();
            let mut s = installed();
            s.0.push_back(Event::File(SCRIPT, false));
            assert_eq!(probe(&mut s).unwrap(), Some(1));
            s.done();
        }

        #[test]
        fn supported_is_appended_before_examining_the_preparer_even_when_absent() {
            for preparer in [false, true] {
                let mut s = checkout(preparer);
                assert_eq!(
                    probe(&mut s).unwrap(),
                    if preparer { None } else { Some(0) }
                );
                s.done();
            }
            let mut s = installed();
            s.0.extend([
                Event::File(SCRIPT, true),
                Event::Path,
                Event::Write(b"supported=true\n", Err(io::Error::other("first append"))),
            ]);
            assert_eq!(probe(&mut s).unwrap_err().to_string(), "first append");
            s.done();
        }

        const CONSUMER: &[u8] = b"0123456789abcdef0123456789abcdef01234567";
        const UPSTREAM: &[u8] = b"0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        impl Shell for Script {
            type Status = ExitStatus;
            type Error = io::Error;
            fn capture(
                &mut self,
                program: &str,
                args: &[&str],
            ) -> io::Result<(ExitStatus, Vec<u8>)> {
                let Event::Capture(cmd, expected, result) = self.take() else {
                    panic!("expected command")
                };
                assert_eq!((program, args), (cmd, expected));
                result
            }
        }
        impl Remote for Script {
            fn repository(&mut self, key: &str) -> io::Result<String> {
                assert_eq!(key, "GITHUB_REPOSITORY");
                let Event::Repository(r) = self.take() else {
                    panic!("expected repository")
                };
                r
            }
            fn endpoint(repo: &String, path: &str, consumer: &[u8]) -> String {
                Native::endpoint(repo, path, consumer)
            }
            fn borrow(text: &String) -> &str {
                Native::borrow(text)
            }
        }

        const API: &[&str] = &[
            "api",
            "-H",
            "Accept: application/vnd.github.raw+json",
            "repos/a/b/contents/Meta/tools-release.json?ref=0123456789abcdef0123456789abcdef01234567",
            "--jq",
            ".sha256",
        ];
        const QUERY: &[&str] = &["-er", ".sha256", "Meta/tools-release.json"];
        fn response(exit: i32, bytes: &[u8]) -> io::Result<(ExitStatus, Vec<u8>)> {
            Ok((ExitStatus::from_raw(exit << 8), bytes.to_vec()))
        }
        fn remote(exit: i32, bytes: &[u8]) -> Script {
            Script(
                [
                    Event::Repository(Ok("a/b".into())),
                    Event::Capture("gh", API, response(exit, bytes)),
                ]
                .into(),
            )
        }
        #[test]
        fn remote_failure_or_malformed_digest_stops_before_reading_the_local_pin() {
            for (exit, bytes, want) in [
                (18, &b""[..], 18),
                (0, &UPSTREAM[..63], 1),
                (0, &UPSTREAM.to_ascii_uppercase(), 1),
                (0, &[UPSTREAM, b"\r\n"].concat(), 1),
            ] {
                let mut s = remote(exit, bytes);
                assert_eq!(compare(&mut s, CONSUMER).unwrap(), Pin::Exit(want));
                s.done();
            }
            let mut s = Script([Event::Repository(Err(io::Error::other("repo")))].into());
            assert_eq!(compare(&mut s, CONSUMER).unwrap_err().to_string(), "repo");
            s.done();
            let mut s = Script(
                [
                    Event::Repository(Ok("a/b".into())),
                    Event::Capture("gh", API, Err(io::Error::other("gh"))),
                ]
                .into(),
            );
            assert_eq!(compare(&mut s, CONSUMER).unwrap_err().to_string(), "gh");
            s.done();
        }
        #[test]
        fn local_nonzero_means_mismatch_even_with_matching_bytes_but_launch_failure_propagates() {
            for (exit, bytes, want) in [
                (0, UPSTREAM, true),
                (0, &b"different"[..], false),
                (6, UPSTREAM, false),
            ] {
                let mut s = remote(0, &[UPSTREAM, b"\n\n"].concat());
                s.0.push_back(Event::Capture("jq", QUERY, response(exit, bytes)));
                assert_eq!(compare(&mut s, CONSUMER).unwrap(), Pin::Compared(want));
                s.done();
            }
            let mut s = remote(0, UPSTREAM);
            s.0.push_back(Event::Capture("jq", QUERY, Err(io::Error::other("jq"))));
            assert_eq!(compare(&mut s, CONSUMER).unwrap_err().to_string(), "jq");
            s.done();
        }

        fn selected(code: i32, head: &[u8]) -> Script {
            let mut s = checkout(true);
            s.0.push_back(Event::Capture(
                "git",
                &["rev-parse", "HEAD"],
                response(code, head),
            ));
            s
        }
        fn enable(s: &mut Script, result: io::Result<()>) {
            s.0.extend([Event::Path, Event::Write(b"sparse=true\n", result)]);
        }

        #[test]
        fn consumer_and_selected_commits_are_checked_in_order_only_with_a_preparer() {
            let mut s = checkout(false);
            assert_eq!(support(&mut s, b"\xff").unwrap(), 0);
            s.done();
            for value in [
                &b"\xff"[..],
                &CONSUMER[..39],
                &CONSUMER.to_ascii_uppercase(),
            ] {
                let mut s = checkout(true);
                assert_eq!(
                    support(&mut s, value).unwrap_err().to_string(),
                    "expected a full sparse consumer commit SHA"
                );
                s.done();
            }
            let mut s = selected(12, b"bad");
            assert_eq!(support(&mut s, CONSUMER).unwrap(), 12);
            s.done();
            let mut s = selected(0, &[CONSUMER, b"\r\n"].concat());
            assert_eq!(
                support(&mut s, CONSUMER).unwrap_err().to_string(),
                "expected a full selected-source commit SHA"
            );
            s.done();
        }

        #[test]
        fn same_checkout_appends_sparse_without_a_repository_and_keeps_second_write_failure() {
            let mut s = selected(0, &[CONSUMER, b"\n\n"].concat());
            enable(&mut s, Ok(()));
            assert_eq!(support(&mut s, CONSUMER).unwrap(), 0);
            s.done();
            let mut s = selected(0, CONSUMER);
            enable(&mut s, Err(io::Error::other("sparse")));
            assert_eq!(support(&mut s, CONSUMER).unwrap_err().to_string(), "sparse");
            s.done();
        }

        #[test]
        fn different_checkout_requires_an_exact_successful_pin_match_to_append_sparse() {
            for (exit, local, enabled) in [
                (0, UPSTREAM, true),
                (0, &b"different"[..], false),
                (1, UPSTREAM, false),
            ] {
                let mut s = selected(0, &[b'a'; 40]);
                s.0.extend(remote(0, UPSTREAM).0);
                s.0.push_back(Event::Capture("jq", QUERY, response(exit, local)));
                if enabled {
                    enable(&mut s, Ok(()));
                }
                assert_eq!(support(&mut s, CONSUMER).unwrap(), 0);
                s.done();
            }
            for (rc, want) in [(0, 1), (9, 9)] {
                let mut s = selected(0, &[b'a'; 40]);
                s.0.extend(remote(rc, b"invalid").0);
                assert_eq!(support(&mut s, CONSUMER).unwrap(), want);
                s.done();
            }
        }

        impl Console for Script {
            type Arg = OsString;
            fn encoded(a: &OsString) -> &[u8] {
                Native::encoded(a)
            }
            fn usage(&mut self, text: &str) {
                let Event::Diagnostic(expected) = self.take() else {
                    panic!("expected usage")
                };
                assert_eq!(text, expected);
            }
            fn report(&mut self, prefix: &str, error: io::Error) {
                let Event::Diagnostic(expected) = self.take() else {
                    panic!("expected diagnostic")
                };
                assert_eq!(format!("{prefix}{error}"), expected);
            }
        }
        #[test]
        fn wrong_arity_or_flag_prints_usage_once_without_observing_the_checkout() {
            use std::os::unix::ffi::OsStringExt;
            for args in [
                vec![],
                vec!["--sparse-consumer".into()],
                vec!["--sparse-consumer".into(), "a".into(), "b".into()],
                vec!["--sparse-Consumer".into(), "a".into()],
                vec![OsString::from_vec(vec![255]), "a".into()],
            ] {
                let mut s = Script(
                    [Event::Diagnostic(
                        "usage: cold-compiler-support --sparse-consumer SHA",
                    )]
                    .into(),
                );
                assert_eq!(command(&mut s, &args), 2);
                s.done();
            }
        }
        #[test]
        fn command_preserves_success_and_child_status_and_reports_only_io_failures() {
            let args = [
                OsString::from("--sparse-consumer"),
                String::from_utf8(CONSUMER.to_vec()).unwrap().into(),
            ];
            let mut s = selected(0, CONSUMER);
            enable(&mut s, Ok(()));
            assert_eq!(command(&mut s, &args), 0);
            s.done();
            let mut s = selected(47, b"bad");
            assert_eq!(command(&mut s, &args), 47);
            s.done();
            let mut s = checkout(true);
            s.0.extend([
                Event::Capture(
                    "git",
                    &["rev-parse", "HEAD"],
                    Err(io::Error::other("read head")),
                ),
                Event::Diagnostic("cold-compiler-support: read head"),
            ]);
            assert_eq!(command(&mut s, &args), 1);
            s.done();
        }
    }
}
