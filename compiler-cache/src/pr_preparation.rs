//! Bind a cache preparation to its source PR and the target workflow dispatch.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum PrState {
    Changed,
    LabelRemoved,
    Eligible,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == PrState::Changed) == !(same_head && same_target && same_repository && (open || (packing && merged))),
    (result == PrState::LabelRemoved) == (same_head && same_target && same_repository && open && !packing && !opted_in),
    (result == PrState::Eligible) == (same_head && same_target && same_repository && ((open && (packing || opted_in)) || (packing && merged)))
))]
pub fn pr_state(
    open: bool,
    merged: bool,
    packing: bool,
    opted_in: bool,
    same_head: bool,
    same_target: bool,
    same_repository: bool,
) -> PrState {
    if !same_head || !same_target || !same_repository || !(open || (packing && merged)) {
        PrState::Changed
    } else if !packing && !opted_in {
        PrState::LabelRemoved
    } else {
        PrState::Eligible
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_run && same_attempt && pr_event && same_head && same_workflow)
))]
pub fn source_attempt(
    same_run: bool,
    same_attempt: bool,
    pr_event: bool,
    same_head: bool,
    same_workflow: bool,
) -> bool {
    same_run && same_attempt && pr_event && same_head && same_workflow
}

pub mod runtime {
    use super::{PrState, pr_state, source_attempt};
    #[cfg(not(verus_keep_ghost))]
    use crate::git;
    use crate::publication_policy::{commit_id, equal_bytes};
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::env;
    #[cfg(not(verus_keep_ghost))]
    use std::error::Error;
    #[cfg(not(verus_keep_ghost))]
    use std::ffi::OsStr;
    #[cfg(not(verus_keep_ghost))]
    use std::path::Path;
    #[cfg(not(verus_keep_ghost))]
    use std::process::Command;
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

    #[cfg(not(verus_keep_ghost))]
    type Outcome<T> = Result<T, Box<dyn Error>>;
    const WORKFLOW: &str = ".github/workflows/lean-cache-publish.yml";
    #[cfg(not(verus_keep_ghost))]
    const SOURCE_FIELDS: [&str; 8] = [
        "repository",
        "pr",
        "head",
        "merge",
        "base",
        "source_run",
        "source_attempt",
        "target_ref",
    ];

    #[derive(Clone, Copy)]
    enum Component {
        Owner,
        Project,
        Integration,
        Number,
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn permitted(kind:Component,b:u8,first:bool)->bool{
        let digit=48<=b<=57;
        let alnum=digit || 65<=b<=90 || 97<=b<=122;
        match kind{
            Component::Owner=>alnum||(!first&&b==45),
            Component::Project=>alnum||b==45||b==46||b==95,
            Component::Integration=>alnum||b==45||b==46||b==95||b==47,
            Component::Number=>digit&&(!first||b!=48),
        }
    }

    spec fn component_ok(kind:Component,value:&str)->bool{
        value.spec_bytes().len()>0 &&
        (kind==Component::Project ==> value@!="."@ && value@!=".."@) &&
        forall|i:int| 0<=i<value.spec_bytes().len() ==> permitted(kind,#[trigger] value.spec_bytes()[i],i==0)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==component_ok(kind,value),))]
    fn component(kind: Component, value: &str) -> bool {
        let bytes = value.as_bytes();
        if bytes.is_empty() {
            return false;
        }
        if let Component::Project = kind {
            if value == "." || value == ".." {
                return false;
            }
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bytes@==value.spec_bytes(), 0<bytes.len(), i<=bytes.len(),
                kind==Component::Project ==> value@!="."@ && value@!=".."@,
                forall|j:int|0<=j<i ==> permitted(kind,#[trigger] bytes@[j],j==0),
            decreases bytes.len()-i,
        ))]
        while i < bytes.len() {
            let b = bytes[i];
            let digit = b'0' <= b && b <= b'9';
            let alnum = digit || (b'A' <= b && b <= b'Z') || (b'a' <= b && b <= b'z');
            let ok = match kind {
                Component::Owner => alnum || (i > 0 && b == b'-'),
                Component::Project => alnum || b == b'-' || b == b'.' || b == b'_',
                Component::Integration => alnum || b == b'-' || b == b'.' || b == b'_' || b == b'/',
                Component::Number => digit && (i > 0 || b != b'0'),
            };
            if !ok {
                #[cfg(verus_keep_ghost)]
                proof! {assert(!component_ok(kind,value));}
                return false;
            }
            i += 1;
        }
        true
    }

    type Admission = Result<(), &'static str>;
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==if value{Ok(())}else{Err(diagnostic)},))]
    fn require(value: bool, diagnostic: &'static str) -> Admission {
        if value { Ok(()) } else { Err(diagnostic) }
    }

    struct Identity<'a> {
        count: usize,
        present: [bool; 8],
        repo: &'a str,
        owner: &'a str,
        project: &'a str,
        pr: &'a str,
        run: &'a str,
        attempt: &'a str,
        head: &'a str,
        merge: &'a str,
        base: &'a str,
        reference: &'a str,
        branch: &'a str,
        suffix: &'a str,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn admissible(src:&Identity,protected:&str)->Admission{
        if src.count!=8 || !(forall|i:int|0<=i<8 ==> #[trigger] src.present@[i]){
            Err("invalid source identity fields")
        }else if !component_ok(Component::Owner,src.owner)||!component_ok(Component::Project,src.project){
            Err("invalid repository")
        }else if !component_ok(Component::Number,src.pr){Err("invalid pr")}
        else if !component_ok(Component::Number,src.run){Err("invalid source_run")}
        else if !component_ok(Component::Number,src.attempt){Err("invalid source_attempt")}
        else if !nonzero(src.head.spec_bytes()){Err("invalid head")}
        else if !nonzero(src.merge.spec_bytes()){Err("invalid merge")}
        else if !nonzero(src.base.spec_bytes()){Err("invalid base")}
        else if src.branch.spec_bytes()!=protected.spec_bytes() && !component_ok(Component::Integration,src.suffix){
            Err("target outside protected dev/integration scope")
        }else{Ok(())}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==admissible(src,protected),))]
    fn validate(src: &Identity, protected: &str) -> Admission {
        require(src.count == 8, "invalid source identity fields")?;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=8,src.count==8,forall|j:int|0<=j<i ==> #[trigger] src.present@[j],
            decreases 8-i,
        ))]
        while i < 8 {
            if !src.present[i] {
                #[cfg(verus_keep_ghost)]
                proof! {assert(!(forall|j:int|0<=j<8 ==> #[trigger] src.present@[j]));}
                return Err("invalid source identity fields");
            }
            i += 1;
        }
        require(
            component(Component::Owner, src.owner) && component(Component::Project, src.project),
            "invalid repository",
        )?;
        require(component(Component::Number, src.pr), "invalid pr")?;
        require(component(Component::Number, src.run), "invalid source_run")?;
        require(
            component(Component::Number, src.attempt),
            "invalid source_attempt",
        )?;
        require(nonzero_oid(src.head), "invalid head")?;
        require(nonzero_oid(src.merge), "invalid merge")?;
        require(nonzero_oid(src.base), "invalid base")?;
        require(
            equal_bytes(src.branch.as_bytes(), protected.as_bytes())
                || component(Component::Integration, src.suffix),
            "target outside protected dev/integration scope",
        )
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 2a5e4919eb31a3c8860d64c80ca1c1d99977bd133b7783f80232c2d45d6754e2 Project the eight optional strings and their presence, including the entire repository. Split at the first slash and strip literal branch prefixes for validate.
    fn identity(source: &Value) -> Identity<'_> {
        let fields = SOURCE_FIELDS.map(|name| source.get(name));
        let present = fields.map(|field| field.is_some());
        let [repo, pr, head, merge, base, run, attempt, reference] =
            fields.map(|field| field.and_then(Value::as_str).unwrap_or(""));
        let (owner, project) = repo.split_once('/').unwrap_or(("", ""));
        let branch = reference.strip_prefix("refs/heads/").unwrap_or("");
        Identity {
            count: source.as_object().map_or(0, |obj| obj.len()),
            present,
            repo,
            owner,
            project,
            pr,
            run,
            attempt,
            head,
            merge,
            base,
            reference,
            branch,
            suffix: branch.strip_prefix("integration-").unwrap_or(""),
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Reference:Sized{
        type Error;
        spec fn refused(message:&str)->Self::Error;
        spec fn observed(self,program:&str,operation:&str,target:&str)->(Self,Result<bool,Self::Error>);
        fn refuse(message:&'static str)->(e:Self::Error) ensures e==Self::refused(message);
        fn check(&mut self,program:&str,operation:&str,target:&str)->(r:Result<bool,Self::Error>)
            ensures (*final(self),r)==old(self).observed(program,operation,target);
    }
    spec fn admitted<G:Reference>(io:G,src:&Identity,protected:&str)->(G,Result<(),G::Error>){
        match admissible(src,protected){
            Err(reason)=>(io,Err(G::refused(reason))),
            Ok(())=>{
                let (next,check)=io.observed("git","check-ref-format",src.reference);
                (next,match check{
                    Err(e)=>Err(e),
                    Ok(true)=>Ok(()),
                    Ok(false)=>Err(G::refused("invalid target ref")),
                })
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Reference: Sized {
        type Error;
        fn refuse(message: &'static str) -> Self::Error;
        fn check(
            &mut self,
            program: &str,
            operation: &str,
            target: &str,
        ) -> Result<bool, Self::Error>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==admitted(*old(io),src,protected),))]
    fn admit<G: Reference>(io: &mut G, src: &Identity, protected: &str) -> Result<(), G::Error> {
        if let Err(reason) = validate(src, protected) {
            return Err(G::refuse(reason));
        }
        if !io.check("git", "check-ref-format", src.reference)? {
            return Err(G::refuse("invalid target ref"));
        }
        Ok(())
    }

    #[cfg(not(verus_keep_ghost))]
    struct Native;

    #[cfg(not(verus_keep_ghost))]
    impl Reference for Native {
        type Error = Box<dyn Error>;
        // verus-boundary e143f783f657532069148c62853504483905a43aa81dbba6ae7d1441beeb24a7 Convert the diagnostic selected by admit to the existing boxed error.
        fn refuse(message: &'static str) -> Self::Error {
            message.into()
        }
        // verus-boundary a1e52453f0159d9cad88d4684341109e1870da4d5eaeffb2257b0bb52da3e875 Run the supplied git arguments and observe launch failure or exit success without changing the ref.
        fn check(&mut self, program: &str, operation: &str, target: &str) -> Outcome<bool> {
            Ok(Command::new(program)
                .args([operation, target])
                .output()?
                .status
                .success())
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary ce1b7b705b373bea3cfe8ef71e1f203aa854169c3bd6155ab8d85ca9e1f243cc Forward the projected serde identity and build-bound branch to admit with native git I/O.
    pub(crate) fn check_source(source: &Value) -> Outcome<()> {
        admit(
            &mut Native,
            &identity(source),
            crate::publication_policy::BRANCH,
        )
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn revision(bytes:Seq<u8>)->bool{
        bytes.len()==40 && (forall|i:int| 0<=i<bytes.len()==> (48<=#[trigger] bytes[i]<=57||97<=bytes[i]<=102))
    }
    spec fn nonzero(bytes:Seq<u8>)->bool{
        revision(bytes) && exists|i:int| 0<=i<bytes.len() && #[trigger] bytes[i]!=48
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==nonzero(value.spec_bytes()),))]
    fn nonzero_oid(value: &str) -> bool {
        let bytes = value.as_bytes();
        if !commit_id(bytes) {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=bytes.len(), bytes@==value.spec_bytes(),revision(bytes@),
                forall|j:int|0<=j<i ==> #[trigger] bytes@[j]==48,
            decreases bytes.len()-i,
        ))]
        while i < bytes.len() {
            if bytes[i] != b'0' {
                #[cfg(verus_keep_ghost)]
                proof! {assert(nonzero(bytes@));}
                return true;
            }
            i += 1;
        }
        false
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>
        ensures
            ok==((text matches Some(s) && s.spec_bytes()==expected.spec_bytes()) ||
                 (digits matches Some(n) && n@==expected@)),
    ))]
    fn id_matches(text: Option<&str>, expected: &str, digits: Option<String>) -> bool {
        if let Some(s) = text {
            if equal_bytes(s.as_bytes(), expected.as_bytes()) {
                return true;
            }
        }
        match digits {
            Some(n) => n.as_str() == expected,
            None => false,
        }
    }

    // Python supervises each individual gh call. Only Rust interprets its status and response.
    const SUPERVISOR: &str =
        "import subprocess,sys; sys.exit(subprocess.run(sys.argv[1:], timeout=60).returncode)";
    struct Reply {
        success: bool,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Remote:Sized{
        type Json;
        type Error;
        spec fn resource(repo:&str,path:Seq<char>)->String;
        spec fn sent(self,program:&str,args:Seq<Seq<char>>)->(Self,Result<Reply,Self::Error>);
        spec fn message(bytes:Seq<u8>)->Self::Error;
        spec fn json(bytes:Seq<u8>)->Result<Self::Json,Self::Error>;
        fn url(repo:&str,path:&str)->(s:String) ensures s==Self::resource(repo,path@);
        fn execute(&mut self,program:&str,args:[&str;6])->(r:Result<Reply,Self::Error>)
            ensures (*final(self),r)==old(self).sent(program,seq![args[0]@,args[1]@,args[2]@,args[3]@,args[4]@,args[5]@]);
        fn failure(bytes:&[u8])->(e:Self::Error) ensures e==Self::message(bytes@);
        fn decode(bytes:&[u8])->(r:Result<Self::Json,Self::Error>) ensures r==Self::json(bytes@);
    }
    spec fn response<R:Remote>(io:R,repo:&str,path:Seq<char>)->(R,Result<R::Json,R::Error>){
        let url=R::resource(repo,path);
        let (next,r)=io.sent("python3",seq!["-I"@,"-c"@,SUPERVISOR@,"gh"@,"api"@,url@]);
        (next,match r{
            Err(e)=>Err(e),
            Ok(reply)=>if reply.success{R::json(reply.stdout@)}else{Err(R::message(reply.stderr@))},
        })
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Remote: Sized {
        type Json;
        type Error;
        fn url(repo: &str, path: &str) -> String;
        fn execute(&mut self, program: &str, args: [&str; 6]) -> Result<Reply, Self::Error>;
        fn failure(bytes: &[u8]) -> Self::Error;
        fn decode(bytes: &[u8]) -> Result<Self::Json, Self::Error>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==response(*old(io),repo,path@),))]
    fn api<R: Remote>(io: &mut R, repo: &str, path: &str) -> Result<R::Json, R::Error> {
        let url = R::url(repo, path);
        let child = io.execute(
            "python3",
            ["-I", "-c", SUPERVISOR, "gh", "api", url.as_str()],
        )?;
        if !child.success {
            return Err(R::failure(child.stderr.as_slice()));
        }
        R::decode(child.stdout.as_slice())
    }

    #[cfg(not(verus_keep_ghost))]
    impl Remote for Native {
        type Json = Value;
        type Error = Box<dyn Error>;
        // verus-boundary d333027560c6fa0264f650847b3ead65858d6867860da4617a9f6be4d5e0e3ea Format the repos/{repo}/{path} resource exactly as supplied by the metadata caller.
        fn url(repo: &str, path: &str) -> String {
            format!("repos/{repo}/{path}")
        }
        // verus-boundary 8e3544e389f092b8e6ac196292573dd9f8801f227b8a66bdaa8edcf3930c2c7a Run the supplied command once and capture launch failure, exit success and raw stdout and stderr.
        fn execute(&mut self, program: &str, args: [&str; 6]) -> Outcome<Reply> {
            let output = Command::new(program).args(args).output()?;
            Ok(Reply {
                success: output.status.success(),
                stdout: output.stdout,
                stderr: output.stderr,
            })
        }
        // verus-boundary 41822a5decef98308729c79ce180616f1bc97fc76f66f848f1e878d2e335d33b Decode the unsuccessful process stderr lossily and trim surrounding whitespace into a boxed diagnostic.
        fn failure(bytes: &[u8]) -> Self::Error {
            String::from_utf8_lossy(bytes).trim().to_owned().into()
        }
        // verus-boundary 04b8f2229d592857e7df52fe45899096da12511bc38622e52f5b14cffd01d514 Deserialize the entire successful stdout as a serde JSON value, retaining the original decoder error.
        fn decode(bytes: &[u8]) -> Outcome<Value> {
            Ok(serde_json::from_slice(bytes)?)
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait History:Sized{
        spec fn entries(&self)->Seq<Self>;
        spec fn sha(&self)->Option<Seq<char>>;
        spec fn merge_base(&self)->Option<Seq<char>>;
        fn commits(&self)->(r:&[Self]) ensures r@==self.entries();
        fn commit(&self)->(r:Option<&str>) ensures (match r{Some(s)=>Some(s@),None=>None})==self.sha();
        fn common(&self)->(r:Option<&str>) ensures (match r{Some(s)=>Some(s@),None=>None})==self.merge_base();
    }
    spec fn in_history<H:History>(history:&H,ancestor:&str,target:&str)->Option<bool>{
        let rows=history.entries();
        if rows.len()==0 || rows[0].sha()!=Some(target@){None}
        else{Some(exists|i:int|0<=i<rows.len() && #[trigger] rows[i].sha()==Some(ancestor@))}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait History: Sized {
        fn commits(&self) -> &[Self];
        fn commit(&self) -> Option<&str>;
        fn common(&self) -> Option<&str>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
        ok==(actual matches Some(s) && s@==expected@),
    ))]
    fn named(actual: Option<&str>, expected: &str) -> bool {
        match actual {
            Some(v) => v == expected,
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==in_history(history,ancestor,target),))]
    fn scan<H: History>(history: &H, ancestor: &str, target: &str) -> Option<bool> {
        let commits = history.commits();
        if commits.is_empty() || !named(commits[0].commit(), target) {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant commits@==history.entries(),0<commits.len(),i<=commits.len(),
                commits@[0].sha()==Some(target@),
                forall|j:int|0<=j<i ==> #[trigger] commits@[j].sha()!=Some(ancestor@),
            decreases commits.len()-i,
        ))]
        while i < commits.len() {
            if named(commits[i].commit(), ancestor) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(in_history(history,ancestor,target)==Some(true));}
                return Some(true);
            }
            i += 1;
        }
        Some(false)
    }

    #[cfg(not(verus_keep_ghost))]
    impl History for Value {
        // verus-boundary 0a90eec1d6c035f0a91498ebcb7cee334ffe1bbea5671526a1e7f7889b80ab34 Borrow the serde array or an empty slice for a non-array. Both empty and non-array fail the same head check.
        fn commits(&self) -> &[Self] {
            self.as_array().map_or(&[], Vec::as_slice)
        }
        // verus-boundary 3dc979c3ed002d33816bf2e6e7bb925e4293a1b37efd9317368649969fc5d0bd Read the optional string at the sha field of this history row.
        fn commit(&self) -> Option<&str> {
            self["sha"].as_str()
        }
        // verus-boundary a2449c3fd1509ed7c8c194a066890eade98d48a46280d267ed4d77ac77190953 Read the optional string at merge_base_commit.sha from the comparison reply.
        fn common(&self) -> Option<&str> {
            self["merge_base_commit"]["sha"].as_str()
        }
    }

    const WRONG_HISTORY: &str = "commit history does not bind the protected target";

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Lineage:Remote{
        spec fn recent(target:&str)->Seq<char>;
        spec fn comparison(ancestor:&str,target:&str)->Seq<char>;
        spec fn denied(reason:&str)->Self::Error;
        fn page(target:&str)->(s:String) ensures s@==Self::recent(target);
        fn compare(ancestor:&str,target:&str)->(s:String) ensures s@==Self::comparison(ancestor,target);
        fn reject(reason:&'static str)->(e:Self::Error) ensures e==Self::denied(reason);
    }
    spec fn ancestry<R:Lineage>(io:R,repo:&str,ancestor:&str,target:&str,reason:&str)->(R,Result<(),R::Error>)
        where R::Json:History
    {
        if ancestor@==target@{(io,Ok(()))}
        else{
            let (next,page)=response(io,repo,R::recent(target));
            match page{
                Err(e)=>(next,Err(e)),
                Ok(history)=>match in_history(&history,ancestor,target){
                    None=>(next,Err(R::denied(WRONG_HISTORY))),
                    Some(true)=>(next,Ok(())),
                    Some(false)=>{
                        let (last,diff)=response(next,repo,R::comparison(ancestor,target));
                        (last,match diff{
                            Err(e)=>Err(e),
                            Ok(v)=>if v.merge_base()==Some(ancestor@){Ok(())}else{Err(R::denied(reason))},
                        })
                    }
                }
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Lineage: Remote {
        fn page(target: &str) -> String;
        fn compare(ancestor: &str, target: &str) -> String;
        fn reject(reason: &'static str) -> Self::Error;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==ancestry(*old(io),repo,ancestor,target,reason),))]
    fn require_ancestor<R: Lineage>(
        io: &mut R,
        repo: &str,
        ancestor: &str,
        target: &str,
        reason: &'static str,
    ) -> Result<(), R::Error>
    where
        R::Json: History,
    {
        if ancestor == target {
            return Ok(());
        }
        let page = R::page(target);
        let history = api(io, repo, page.as_str())?;
        match scan(&history, ancestor, target) {
            None => return Err(R::reject(WRONG_HISTORY)),
            Some(true) => return Ok(()),
            Some(false) => {}
        }
        let path = R::compare(ancestor, target);
        let comparison = api(io, repo, path.as_str())?;
        if !named(comparison.common(), ancestor) {
            return Err(R::reject(reason));
        }
        Ok(())
    }

    #[cfg(not(verus_keep_ghost))]
    impl Lineage for Native {
        // verus-boundary a610b1c3ac89600e3c44e5b52cd22426f8de5babc0fda2df9277864b00359e9b Format the first hundred commits resource for the supplied target.
        fn page(target: &str) -> String {
            format!("commits?sha={target}&per_page=100")
        }
        // verus-boundary 4e199688bcb86abb2f93648a782be27c4f22aada8970702bc8fab08495cb25ff Format the compare resource with the supplied ancestor and target in order.
        fn compare(ancestor: &str, target: &str) -> String {
            format!("compare/{ancestor}...{target}")
        }
        // verus-boundary f70e8992af3008499ac54a811f13ac9a2494c2fba82a6efd973fdcacb1ab54ca Forward the lineage diagnostic to the same boxed native error conversion.
        fn reject(reason: &'static str) -> Self::Error {
            Self::refuse(reason)
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 91037c6c877a211af7805b81771f1cdff025a28d46e25f61969e2a738d97702a Project the optional text and unsigned decimal rendering of the supplied serde value. These variants are disjoint.
    fn identifier(value: &Value) -> Identifier<'_> {
        (value.as_str(), value.as_u64().map(|n| n.to_string()))
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 057040b83d256920d9bb017248da8b394d50cddca5acc521162cd26e2d5ff89e Pass the two representations of this serde scalar to the verified id_matches with the original expected value.
    pub(crate) fn same_id(value: &Value, expected: &str) -> bool {
        let (text, digits) = identifier(value);
        id_matches(text, expected, digits)
    }

    const PR_NUMBER: &str = "source PR identity differs";
    const PR_CHANGED: &str = "PR head or target changed, or PR is no longer open";
    const NO_LABEL: &str = "PR is no longer opted-in for preparation";
    const LABEL: &str = "lean-cache-produce";

    struct Pull<'a, V> {
        number: Option<String>,
        state: Option<&'a str>,
        merged: Option<bool>,
        head: Option<&'a str>,
        branch: Option<&'a str>,
        repository: Option<&'a str>,
        labels: &'a [V],
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    trait PullJson:Sized{
        spec fn fields(&self)->Pull<'_,Self>;
        spec fn label_name(&self)->Option<Seq<char>>;
        fn pull(&self)->(r:Pull<'_,Self>) ensures r==self.fields();
        fn label(&self)->(r:Option<&str>) ensures (match r{Some(s)=>Some(s@),None=>None})==self.label_name();
    }
    spec fn opted<V:PullJson>(labels:&[V])->bool{
        exists|i:int|0<=i<labels@.len() && #[trigger] labels@[i].label_name()==Some(LABEL@)
    }
    spec fn matches_text(value:Option<&str>,expected:&str)->bool{
        value matches Some(s) && s@==expected@
    }
    spec fn pr_result<V:PullJson>(p:Pull<V>,src:&Identity,repo:&str,packing:bool)->Admission{
        if !(p.number matches Some(n) && n@==src.pr@){Err(PR_NUMBER)}
        else if !matches_text(p.head,src.head) || !matches_text(p.branch,src.branch) ||
            !matches_text(p.repository,repo) || !(matches_text(p.state,"open") || (packing && p.merged==Some(true))){Err(PR_CHANGED)}
        else if !packing && !opted(p.labels){Err(NO_LABEL)}
        else{Ok(())}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait PullJson: Sized {
        fn pull(&self) -> Pull<'_, Self>;
        fn label(&self) -> Option<&str>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==opted(labels),))]
    fn opted_in<V: PullJson>(labels: &[V]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=labels.len(),forall|j:int|0<=j<i ==> #[trigger] labels@[j].label_name()!=Some(LABEL@),
            decreases labels.len()-i,
        ))]
        while i < labels.len() {
            if named(labels[i].label(), LABEL) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(opted(labels));}
                return true;
            }
            i += 1;
        }
        false
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==pr_result(value.fields(),src,repo,packing),))]
    fn check_pr<V: PullJson>(value: &V, src: &Identity, repo: &str, packing: bool) -> Admission {
        let p = value.pull();
        // The PR number must be a JSON unsigned integer, even when a string would match.
        require(id_matches(None, src.pr, p.number), PR_NUMBER)?;
        match pr_state(
            named(p.state, "open"),
            matches!(p.merged, Some(true)),
            packing,
            opted_in(p.labels),
            named(p.head, src.head),
            named(p.branch, src.branch),
            named(p.repository, repo),
        ) {
            PrState::Changed => Err(PR_CHANGED),
            PrState::LabelRemoved => Err(NO_LABEL),
            PrState::Eligible => Ok(()),
        }
    }

    #[cfg(not(verus_keep_ghost))]
    impl PullJson for Value {
        // verus-boundary a3c3d2635218ac2ebda0ce33662f1e2440dc815482e1ad7bb30c8fe614d5443d Project the unsigned PR number as decimal, optional typed state and identity fields, and label array or empty slice from serde JSON.
        fn pull(&self) -> Pull<'_, Self> {
            Pull {
                number: self["number"].as_u64().map(|n| n.to_string()),
                state: self["state"].as_str(),
                merged: self["merged"].as_bool(),
                head: self["head"]["sha"].as_str(),
                branch: self["base"]["ref"].as_str(),
                repository: self["base"]["repo"]["full_name"].as_str(),
                labels: self["labels"].as_array().map_or(&[], Vec::as_slice),
            }
        }
        // verus-boundary 27f6ba2613b6e608599db226511a1d6c115c6ff639322694961f7425285d569f Borrow the optional label name string from the serde JSON row.
        fn label(&self) -> Option<&str> {
            self["name"].as_str()
        }
    }

    const UNPROTECTED: &str = "producer target is not protected";
    const NO_COMMIT: &str = "protected target has no commit identity";
    const WRONG_ATTEMPT: &str = "source run does not bind the PR head and workflow";

    type Identifier<'a> = (Option<&'a str>, Option<String>);
    struct Attempt<'a> {
        run: Identifier<'a>,
        attempt: Identifier<'a>,
        event: Option<&'a str>,
        head: Option<&'a str>,
        path: Option<&'a str>,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait DispatchJson{
        spec fn target_fields(&self)->(Option<bool>,Option<&str>);
        spec fn source_job(&self)->Attempt<'_>;
        fn target(&self)->(r:(Option<bool>,Option<&str>)) ensures r==self.target_fields();
        fn job(&self)->(r:Attempt<'_>) ensures r==self.source_job();
    }
    spec fn protected_head(target:(Option<bool>,Option<&str>))->Result<&str,&'static str>{
        if target.0!=Some(true){Err(UNPROTECTED)}
        else{match target.1{
            Some(sha) if revision(sha.spec_bytes())=>Ok(sha),
            _=>Err(NO_COMMIT),
        }}
    }
    spec fn same_number(id:Identifier,expected:&str)->bool{
        (id.0 matches Some(s) && s.spec_bytes()==expected.spec_bytes()) ||
        (id.1 matches Some(n) && n@==expected@)
    }
    spec fn job_result(job:Attempt,src:&Identity)->Admission{
        if same_number(job.run,src.run)&&same_number(job.attempt,src.attempt)&&
            matches_text(job.event,"pull_request")&&matches_text(job.head,src.head)&&matches_text(job.path,WORKFLOW)
        {Ok(())}else{Err(WRONG_ATTEMPT)}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait DispatchJson {
        fn target(&self) -> (Option<bool>, Option<&str>);
        fn job(&self) -> Attempt<'_>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==protected_head(value.target_fields()),))]
    fn check_target<V: DispatchJson>(value: &V) -> Result<&str, &'static str> {
        let (protected, head) = value.target();
        require(matches!(protected, Some(true)), UNPROTECTED)?;
        if let Some(sha) = head {
            if commit_id(sha.as_bytes()) {
                return Ok(sha);
            }
        }
        Err(NO_COMMIT)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==job_result(value.source_job(),src),))]
    fn check_attempt<V: DispatchJson>(value: &V, src: &Identity) -> Admission {
        let job = value.job();
        require(
            source_attempt(
                id_matches(job.run.0, src.run, job.run.1),
                id_matches(job.attempt.0, src.attempt, job.attempt.1),
                named(job.event, "pull_request"),
                named(job.head, src.head),
                named(job.path, WORKFLOW),
            ),
            WRONG_ATTEMPT,
        )
    }

    #[cfg(not(verus_keep_ghost))]
    impl DispatchJson for Value {
        // verus-boundary 648d7fb552b5cf37fdae381452d75c9fec2d04d19bf77669d357b426631282b1 Borrow the optional protected flag and commit SHA string from the branch JSON response.
        fn target(&self) -> (Option<bool>, Option<&str>) {
            (self["protected"].as_bool(), self["commit"]["sha"].as_str())
        }
        // verus-boundary 1a58b866437fd31cbf2756f35b39acb32a096f13def536e5885e480eb29587ee Project source run and attempt identifiers and borrow optional event, head SHA and path strings from the run JSON.
        fn job(&self) -> Attempt<'_> {
            Attempt {
                run: identifier(&self["id"]),
                attempt: identifier(&self["run_attempt"]),
                event: self["event"].as_str(),
                head: self["head_sha"].as_str(),
                path: self["path"].as_str(),
            }
        }
    }

    const BASE_HISTORY: &str = "B is not in the target history";
    const RUNTIME_HISTORY: &str = "workflow runtime is outside target history";
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Routes:Lineage{
        spec fn branch_path(name:&str)->Seq<char>;
        spec fn pull_path(number:&str)->Seq<char>;
        spec fn run_path(run:&str,attempt:&str)->Seq<char>;
        fn branch(name:&str)->(s:String) ensures s@==Self::branch_path(name);
        fn request(number:&str)->(s:String) ensures s@==Self::pull_path(number);
        fn run(run:&str,attempt:&str)->(s:String) ensures s@==Self::run_path(run,attempt);
    }

    spec fn origin<R:Routes>(io:R,src:&Identity,repo:&str,packing:bool,sha:&str)->(R,Result<(),R::Error>)
        where R::Json:History+PullJson+DispatchJson
    {
        let (b,target)=response(io,repo,R::branch_path(src.branch));
        match target{
            Err(e)=>(b,Err(e)),
            Ok(t)=>match protected_head(t.target_fields()){
                Err(m)=>(b,Err(R::denied(m))),
                Ok(head)=>{
                    let (h,base)=ancestry(b,repo,src.base,head,BASE_HISTORY);
                    match base{
                        Err(e)=>(h,Err(e)),
                        Ok(())=>{
                            let (p,pr)=response(h,repo,R::pull_path(src.pr));
                            match pr{
                                Err(e)=>(p,Err(e)),
                                Ok(v)=>match pr_result(v.fields(),src,repo,packing){
                                    Err(m)=>(p,Err(R::denied(m))),
                                    Ok(())=>{
                                        let (r,attempt)=response(p,repo,R::run_path(src.run,src.attempt));
                                        match attempt{
                                            Err(e)=>(r,Err(e)),
                                            Ok(job)=>match job_result(job.source_job(),src){
                                                Err(m)=>(r,Err(R::denied(m))),
                                                Ok(())=>ancestry(r,repo,sha,head,RUNTIME_HISTORY),
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Routes: Lineage {
        fn branch(name: &str) -> String;
        fn request(number: &str) -> String;
        fn run(run: &str, attempt: &str) -> String;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==origin(*old(io),src,repo,packing,sha),))]
    fn verify_origin<R: Routes>(
        io: &mut R,
        src: &Identity,
        repo: &str,
        packing: bool,
        sha: &str,
    ) -> Result<(), R::Error>
    where
        R::Json: History + PullJson + DispatchJson,
    {
        let target = api(io, repo, R::branch(src.branch).as_str())?;
        let head = match check_target(&target) {
            Err(m) => return Err(R::reject(m)),
            Ok(h) => h,
        };
        require_ancestor(io, repo, src.base, head, BASE_HISTORY)?;
        let pr = api(io, repo, R::request(src.pr).as_str())?;
        if let Err(m) = check_pr(&pr, src, repo, packing) {
            return Err(R::reject(m));
        }
        let attempt = api(io, repo, R::run(src.run, src.attempt).as_str())?;
        if let Err(m) = check_attempt(&attempt, src) {
            return Err(R::reject(m));
        }
        require_ancestor(io, repo, sha, head, RUNTIME_HISTORY)
    }

    #[cfg(not(verus_keep_ghost))]
    impl Routes for Native {
        // verus-boundary d65f693a7acad8954e2d8873b71139b04b579c607233de4f8ce493c89284fb77 Format the branch resource with each literal slash in the branch replaced by %2F.
        fn branch(name: &str) -> String {
            format!("branches/{}", name.replace('/', "%2F"))
        }
        // verus-boundary c9921b932c862a3640da74d1d00b73ba8579155f7a39ef43a66d43610f2413c3 Format the pulls resource from the source PR number.
        fn request(number: &str) -> String {
            format!("pulls/{number}")
        }
        // verus-boundary be9b1829c8f377fab1f17ab85ac7d83182daccb708d5593e6db5eb8a353aee44 Format the attempts resource from the supplied run and attempt strings.
        fn run(run: &str, attempt: &str) -> String {
            format!("actions/runs/{run}/attempts/{attempt}")
        }
    }
    const SCOPE: &str = "producer is outside the target dispatch scope";
    const INPUTS: &str = "dispatch inputs differ from PR source";
    const RUNTIME: &str = "invalid workflow runtime SHA";
    const PIN: &str = "workflow is not the pinned target runtime";

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Environment:Lineage{
        spec fn variable(self,key:&str)->(Self,Result<String,Self::Error>);
        spec fn pinned(repo:&str,path:&str,reference:&str)->Seq<char>;
        spec fn borrowed(value:&String)->&str;
        fn var(&mut self,key:&str)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).variable(key);
        fn workflow(repo:&str,path:&str,reference:&str)->(s:String) ensures s@==Self::pinned(repo,path,reference);
        fn borrow(value:&String)->(s:&str) ensures s==Self::borrowed(value),s@==value@;
    }
    spec fn compared<E:Environment>(io:E,key:&str,expected:Seq<char>,reason:&str)->(E,Result<String,E::Error>){
        let (next,r)=io.variable(key);
        (next,match r{
            Err(e)=>Err(e),
            Ok(s)=>if s@==expected{Ok(s)}else{Err(E::denied(reason))},
        })
    }
    spec fn runtime<E:Environment>(io:E,repo:&str,reference:&str)->(E,Result<(String,String),E::Error>){
        match io.variable("GITHUB_SHA"){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(sha))=>if !nonzero(E::borrowed(&sha).spec_bytes()){(a,Err(E::denied(RUNTIME)))}
            else{
                match compared(a,"GITHUB_WORKFLOW_REF",E::pinned(repo,WORKFLOW,reference),PIN){
                    (b,Err(e))=>(b,Err(e)),
                    (b,Ok(workflow))=>match compared(b,"GITHUB_WORKFLOW_SHA",sha@,PIN){
                        (c,Err(e))=>(c,Err(e)),
                        (c,Ok(_))=>(c,Ok((sha,workflow))),
                    }
                }
            }
        }
    }
    spec fn dispatched<E:Environment>(io:E,src:&Identity,repo:&str)->(E,Result<(String,String),E::Error>){
        match compared(io,"GITHUB_EVENT_NAME","workflow_dispatch"@,SCOPE){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(_))=>match compared(a,"GITHUB_REF",src.reference@,SCOPE){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(_))=>match compared(b,"SOURCE_REF",src.reference@,INPUTS){
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(_))=>match compared(c,"SOURCE_SHA",src.merge@,INPUTS){
                        (d,Err(e))=>(d,Err(e)),
                        (d,Ok(_))=>runtime(d,repo,src.reference),
                    }
                }
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Environment: Lineage {
        fn var(&mut self, key: &str) -> Result<String, Self::Error>;
        fn workflow(repo: &str, path: &str, reference: &str) -> String;
        fn borrow(value: &String) -> &str;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==compared(*old(io),key,expected@,reason),))]
    fn expect_var<E: Environment>(
        io: &mut E,
        key: &str,
        expected: &str,
        reason: &'static str,
    ) -> Result<String, E::Error> {
        let value = io.var(key)?;
        if value.as_str() != expected {
            return Err(E::reject(reason));
        }
        Ok(value)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==dispatched(*old(io),src,repo),))]
    fn dispatch<E: Environment>(
        io: &mut E,
        src: &Identity,
        repo: &str,
    ) -> Result<(String, String), E::Error> {
        expect_var(io, "GITHUB_EVENT_NAME", "workflow_dispatch", SCOPE)?;
        expect_var(io, "GITHUB_REF", src.reference, SCOPE)?;
        expect_var(io, "SOURCE_REF", src.reference, INPUTS)?;
        expect_var(io, "SOURCE_SHA", src.merge, INPUTS)?;
        let sha = io.var("GITHUB_SHA")?;
        if !nonzero_oid(E::borrow(&sha)) {
            return Err(E::reject(RUNTIME));
        }
        let path = E::workflow(repo, WORKFLOW, src.reference);
        let workflow = expect_var(io, "GITHUB_WORKFLOW_REF", path.as_str(), PIN)?;
        expect_var(io, "GITHUB_WORKFLOW_SHA", sha.as_str(), PIN)?;
        Ok((sha, workflow))
    }

    #[cfg(not(verus_keep_ghost))]
    impl Environment for Native {
        // verus-boundary 4c16bd1e9f4bb64a2d56df844cd76e284e86fbba04ff83d6cbee3a165ffafb4e Read the selected native environment variable and forward its Unicode or missing-variable error.
        fn var(&mut self, key: &str) -> Outcome<String> {
            Ok(env::var(key)?)
        }
        // verus-boundary cb2cbb9e6311c4bc9e345e690af07b4068ce5efa3513f4becaee623881fd91b6 Format the supplied repository, workflow path and reference with their literal slash and at sign.
        fn workflow(repo: &str, path: &str, reference: &str) -> String {
            format!("{repo}/{path}@{reference}")
        }
        // verus-boundary acd5153d7e896b3e3791b1ea85e5bfada600b219c8dbf91e1e30c4fc9771b713 Borrow the native string as an unchanged slice.
        fn borrow(value: &String) -> &str {
            value
        }
    }
    const NOT_MERGE: &str = "checkout is not source merge M";
    const NOT_PARENTS: &str = "source M parents are not B,H";
    const FOREIGN: &str = "foreign source repository";
    type Words<'a> = (Option<&'a str>, Option<&'a str>, Option<&'a str>);
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Checkout:Environment{
        type Root;
        spec fn observed_git(self,root:&Self::Root,args:Seq<&str>)->(Self,Result<String,Self::Error>);
        spec fn words(value:&str)->Words<'_>;
        fn observe(&mut self,root:&Self::Root,args:&[&str])->(r:Result<String,Self::Error>)
            ensures (*final(self),r)==old(self).observed_git(root,args@);
        fn parents(value:&str)->(r:Words<'_>) ensures r==Self::words(value);
    }

    spec fn local<C:Checkout>(io:C,root:&C::Root,src:&Identity,repo:&str)->(C,Result<(),C::Error>){
        match io.observed_git(root,seq!["rev-parse","HEAD"]){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(merge))=>if merge@!=src.merge@{(a,Err(C::denied(NOT_MERGE)))}
            else{match a.observed_git(root,seq!["show","-s","--format=%P","HEAD"]){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(line))=>{
                    let (base,head,more)=C::words(C::borrowed(&line));
                    if !matches_text(base,src.base)||!matches_text(head,src.head)||more.is_some(){(b,Err(C::denied(NOT_PARENTS)))}
                    else{match compared(b,"GITHUB_REPOSITORY",repo@,FOREIGN){
                        (c,Err(e))=>(c,Err(e)),
                        (c,Ok(_))=>(c,Ok(())),
                    }}
                }
            }}
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Checkout: Environment {
        type Root: ?Sized;
        fn observe(&mut self, root: &Self::Root, args: &[&str]) -> Result<String, Self::Error>;
        fn parents(value: &str) -> Words<'_>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==local(*old(io),root,src,repo),))]
    fn checkout<C: Checkout>(
        io: &mut C,
        root: &C::Root,
        src: &Identity,
        repo: &str,
    ) -> Result<(), C::Error> {
        let merge = io.observe(root, &["rev-parse", "HEAD"])?;
        if merge.as_str() != src.merge {
            return Err(C::reject(NOT_MERGE));
        }
        let line = io.observe(root, &["show", "-s", "--format=%P", "HEAD"])?;
        let (base, head, more) = C::parents(C::borrow(&line));
        if !named(base, src.base) || !named(head, src.head) || more.is_some() {
            return Err(C::reject(NOT_PARENTS));
        }
        expect_var(io, "GITHUB_REPOSITORY", repo, FOREIGN)?;
        Ok(())
    }

    #[cfg(not(verus_keep_ghost))]
    impl Checkout for Native {
        type Root = Path;
        // verus-boundary ababc3db67abeb900d88e480d6990e590e591744851bb96b7ae399205ff73efa Forward the checkout root and arguments to the existing git adapter with no extra environment, preserving Refused and Unsupported errors.
        fn observe(&mut self, root: &Path, args: &[&str]) -> Outcome<String> {
            git(root, args, &[]).map_err(|error| match error {
                crate::Failure::Refused(reason) => reason,
                crate::Failure::Unsupported(reason) => reason.into(),
            })
        }
        // verus-boundary 14e7c9c626f74500fd6ac43a592ad9d747558642a29cb1cec3e0884de8441cef Borrow the first three native whitespace-delimited words. Their values and exact two-parent count are checked in checkout.
        fn parents(value: &str) -> Words<'_> {
            let mut tokens = value.split_whitespace();
            (tokens.next(), tokens.next(), tokens.next())
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Output:Environment{
        spec fn result(source:&Self::Json,reference:&str,sha:&String,workflow:&String,run:String,attempt:String)->Self::Json;
        fn record(source:&Self::Json,reference:&str,sha:&String,workflow:&String,run:String,attempt:String)->(v:Self::Json)
            ensures v==Self::result(source,reference,sha,workflow,run,attempt);
    }
    spec fn recorded<O:Output>(io:O,source:&O::Json,reference:&str,sha:&String,workflow:&String)->(O,Result<O::Json,O::Error>){
        match io.variable("GITHUB_RUN_ID"){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(run))=>match a.variable("GITHUB_RUN_ATTEMPT"){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(attempt))=>(b,Ok(O::result(source,reference,sha,workflow,run,attempt))),
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Output: Environment {
        fn record(
            source: &Self::Json,
            reference: &str,
            sha: &String,
            workflow: &String,
            run: String,
            attempt: String,
        ) -> Self::Json;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==recorded(*old(io),source,reference,sha,workflow),))]
    fn finish<O: Output>(
        io: &mut O,
        source: &O::Json,
        reference: &str,
        sha: &String,
        workflow: &String,
    ) -> Result<O::Json, O::Error> {
        let run = io.var("GITHUB_RUN_ID")?;
        let attempt = io.var("GITHUB_RUN_ATTEMPT")?;
        Ok(O::record(source, reference, sha, workflow, run, attempt))
    }
    #[cfg(not(verus_keep_ghost))]
    impl Output for Native {
        // verus-boundary d8ca17e1a379f00075c3b5b34dfb42ea92cc9cd5abe1a4a729d8c686ab304936 Encode the supplied source and runtime fields into the native JSON object, projecting the same SHA to sha and workflow_sha.
        fn record(
            source: &Value,
            reference: &str,
            sha: &String,
            workflow: &String,
            run: String,
            attempt: String,
        ) -> Value {
            json!({"source":source,"runtime":{"ref":reference,"sha":sha,"workflow_ref":workflow,
                "workflow_sha":sha,"run":run,"attempt":attempt}})
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn bound<C:Checkout+Routes+Output>(io:C,root:&C::Root,source:&C::Json,src:&Identity,repo:&str,packing:bool)
        ->(C,Result<C::Json,C::Error>) where C::Json:History+PullJson+DispatchJson
    {
        match dispatched(io,src,repo){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok((sha,workflow)))=>match local(a,root,src,repo){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(()))=>match origin(b,src,repo,packing,C::borrowed(&sha)){
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(()))=>recorded(c,source,src.reference,&sha,&workflow),
                }
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==bound(*old(io),root,source,src,repo,packing),))]
    fn bind<C: Checkout + Routes + Output>(
        io: &mut C,
        root: &C::Root,
        source: &C::Json,
        src: &Identity,
        repo: &str,
        packing: bool,
    ) -> Result<C::Json, C::Error>
    where
        C::Json: History + PullJson + DispatchJson,
    {
        let (sha, workflow) = dispatch(io, src, repo)?;
        checkout(io, root, src, repo)?;
        verify_origin(io, src, repo, packing, C::borrow(&sha))?;
        finish(io, source, src.reference, &sha, &workflow)
    }

    const WRONG_MODE: &str = "expected prepare or pack";
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Source:Checkout+Routes+Output{
        spec fn input(raw:&String)->Result<Self::Json,Self::Error>;
        spec fn projected(value:&Self::Json)->Identity<'_>;
        fn parse(raw:&String)->(r:Result<Self::Json,Self::Error>) ensures r==Self::input(raw);
        fn project(value:&Self::Json)->(r:Identity<'_>) ensures r==Self::projected(value);
    }

    spec fn prepared<C:Source+Reference<Error=<C as Remote>::Error>>(io:C,root:&C::Root,mode:Option<&str>,protected:&str)
        ->(C,Result<C::Json,<C as Remote>::Error>) where C::Json:History+PullJson+DispatchJson
    {
        let packing=matches_text(mode,"pack");
        if !packing && !matches_text(mode,"prepare"){(io,Err(C::denied(WRONG_MODE)))}
        else{match io.variable("PR_SOURCE"){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(raw))=>match C::input(&raw){
                Err(e)=>(a,Err(e)),
                Ok(source)=>{
                    let src=C::projected(&source);
                    match admitted(a,&src,protected){
                        (b,Err(e))=>(b,Err(e)),
                        (b,Ok(()))=>bound(b,root,&source,&src,src.repo,packing),
                    }
                }
            }
        }}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Source: Checkout + Routes + Output {
        fn parse(raw: &String) -> Result<Self::Json, Self::Error>;
        fn project(value: &Self::Json) -> Identity<'_>;
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==prepared(*old(io),root,mode,protected),))]
    fn prepare<C: Source + Reference<Error = <C as Remote>::Error>>(
        io: &mut C,
        root: &C::Root,
        mode: Option<&str>,
        protected: &str,
    ) -> Result<C::Json, <C as Remote>::Error>
    where
        C::Json: History + PullJson + DispatchJson,
    {
        let packing = named(mode, "pack");
        if !packing && !named(mode, "prepare") {
            return Err(C::reject(WRONG_MODE));
        }
        let raw = io.var("PR_SOURCE")?;
        let source = C::parse(&raw)?;
        let src = C::project(&source);
        admit(io, &src, protected)?;
        bind(io, root, &source, &src, src.repo, packing)
    }

    #[cfg(not(verus_keep_ghost))]
    impl Source for Native {
        // verus-boundary 5e6d94845545374e93477204a3a793bec8f12e98228685763e2843a17aa4d294 Decode PR_SOURCE with the original serde string decoder and preserve its error.
        fn parse(raw: &String) -> Outcome<Value> {
            Ok(serde_json::from_str(raw)?)
        }
        // verus-boundary 835ec553b1924ec353fcb77cd58596ff419331f61b94bcbe1684185d7bfd28d5 Borrow the source fields through the same identity projection used by check_source.
        fn project(value: &Value) -> Identity<'_> {
            identity(value)
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary b57cab24e879e4f3e1082fee2c98f099f2fefbd7bfc5853ff89c30286c1cf854 Pass the root, UTF-8 view of the native mode and trusted build branch to prepare with native I/O. Only ASCII mode names can match.
    pub fn context(root: &Path, mode: &OsStr) -> Outcome<Value> {
        prepare(
            &mut Native,
            root,
            mode.to_str(),
            crate::publication_policy::BRANCH,
        )
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn commit_names_require_exactly_forty_lowercase_hex_digits_and_a_nonzero_byte() {
            for i in 0..40 {
                let mut v = "0".repeat(40);
                v.replace_range(i..i + 1, "f");
                assert!(nonzero_oid(&v));
                v.replace_range(i..i + 1, "F");
                assert!(!nonzero_oid(&v));
            }
            for s in [
                "0".repeat(40),
                "9".repeat(39),
                "1".repeat(41),
                "g".repeat(40),
                "λ".repeat(20),
            ] {
                assert!(!nonzero_oid(&s));
            }
        }
        #[test]
        fn identity_accepts_literal_strings_or_the_exact_unsigned_decimal_representation() {
            for (value, expected, ok) in [
                (json!("01"), "01", true),
                (json!(""), "", true),
                (json!("α"), "α", true),
                (json!("001"), "1", false),
                (json!(1), "01", false),
                (json!(1), "1", true),
                (json!(u64::MAX), "18446744073709551615", true),
                (json!(0), "0", true),
                (json!(1.0), "1", false),
                (json!(-1), "-1", false),
                (Value::Null, "", false),
                (json!(true), "true", false),
                (json!([1]), "1", false),
            ] {
                assert_eq!(same_id(&value, expected), ok, "{value}");
            }
        }
        #[test]
        fn owner_project_and_integration_suffix_have_distinct_ascii_rules() {
            use Component::*;
            for value in ["A", "9", "x-Y", "Z-"] {
                assert!(
                    component(Owner, value)
                        && component(Project, value)
                        && component(Integration, value)
                );
            }
            for value in ["", "a+", "a ", "aé", "a\n"] {
                assert!(
                    !component(Owner, value)
                        && !component(Project, value)
                        && !component(Integration, value)
                );
            }
            for value in ["-", "-a", "a_b", ".a", "..."] {
                assert!(
                    !component(Owner, value)
                        && component(Project, value)
                        && component(Integration, value)
                );
            }
            for value in [".", "..", "a/b", "/", "a//b"] {
                assert!(
                    !component(Owner, value)
                        && !component(Project, value)
                        && component(Integration, value)
                );
            }
        }
        #[test]
        fn source_numbers_are_nonzero_ascii_text_without_a_machine_word_limit() {
            for value in ["1", "10", "18446744073709551616", &"9".repeat(100)] {
                assert!(component(Component::Number, value));
            }
            for value in ["", "0", "00", "09", "1β", "9 ", "+1", "3.0", "٥"] {
                assert!(!component(Component::Number, value));
            }
        }
        fn source() -> Value {
            json!({"repository":"A-b/._P","pr":"1","source_run":"42","source_attempt":"2",
                "head":"a".repeat(40),"merge":"b".repeat(40),"base":"c".repeat(40),
                "target_ref":"refs/heads/integration-q/s"})
        }

        #[test]
        fn all_eight_names_are_required_before_repository_or_value_checks() {
            for v in [Value::Null, json!([]), json!("")] {
                assert_eq!(
                    validate(&identity(&v), "dev"),
                    Err("invalid source identity fields")
                );
            }
            for name in SOURCE_FIELDS {
                let mut v = source();
                v["pr"] = json!("-1");
                v.as_object_mut().unwrap().remove(name);
                v["extra"] = Value::Null;
                assert_eq!(
                    validate(&identity(&v), "dev"),
                    Err("invalid source identity fields"),
                    "{name}"
                );
            }
            let mut v = source();
            v["extra"] = Value::Null;
            assert_eq!(
                validate(&identity(&v), "dev"),
                Err("invalid source identity fields")
            );
            for name in ["org", "a/b/c", "a/..", "-/x", "a/", "/x", "a+/x"] {
                let mut v = source();
                v["repository"] = json!(name);
                v["pr"] = json!(1);
                assert_eq!(validate(&identity(&v), "dev"), Err("invalid repository"));
            }
        }
        #[test]
        fn pr_run_and_attempt_precede_head_merge_base_and_protected_reference() {
            let good = source();
            let mut v = good.clone();
            for k in SOURCE_FIELDS {
                v[k] = Value::Null;
            }
            for k in [
                "repository",
                "pr",
                "source_run",
                "source_attempt",
                "head",
                "merge",
                "base",
            ] {
                assert_eq!(
                    validate(&identity(&v), "dev").unwrap_err(),
                    format!("invalid {k}")
                );
                v[k] = good[k].clone();
            }
            for reference in [
                "",
                "refs/heads/dev",
                "refs/heads/integration-",
                "integration-x",
                "refs/heads/integration-a%",
            ] {
                v["target_ref"] = json!(reference);
                assert_eq!(
                    validate(&identity(&v), "main"),
                    Err("target outside protected dev/integration scope")
                );
            }
            for reference in [
                "refs/heads/integration-a/b",
                "refs/heads/main",
                "refs/heads/integration-..",
            ] {
                v["target_ref"] = json!(reference);
                assert_eq!(validate(&identity(&v), "main"), Ok(()));
            }
            v["pr"] = json!(1);
            assert_eq!(validate(&identity(&v), "main"), Err("invalid pr"));
        }
        struct RefCheck {
            log: Vec<[String; 3]>,
            reply: Result<bool, &'static str>,
        }
        impl Reference for RefCheck {
            type Error = &'static str;
            fn refuse(message: &'static str) -> Self::Error {
                message
            }
            fn check(
                &mut self,
                program: &str,
                operation: &str,
                target: &str,
            ) -> Result<bool, Self::Error> {
                self.log
                    .push([program.into(), operation.into(), target.into()]);
                self.reply
            }
        }
        #[test]
        fn invalid_source_and_out_of_scope_targets_never_start_git() {
            let mut io = RefCheck {
                log: vec![],
                reply: Err("launch"),
            };
            let mut v = source();
            v["target_ref"] = json!("refs/heads/release");
            assert_eq!(
                admit(&mut io, &identity(&v), "dev"),
                Err("target outside protected dev/integration scope")
            );
            v["merge"] = json!("0".repeat(40));
            assert_eq!(admit(&mut io, &identity(&v), "dev"), Err("invalid merge"));
            assert!(io.log.is_empty());
        }
        #[test]
        fn git_checks_the_original_ref_once_and_distinguishes_rejection_from_launch_failure() {
            for (target, reply, expected) in [
                ("refs/heads/integration-x/y", Ok(true), Ok(())),
                (
                    "refs/heads/integration-..",
                    Ok(false),
                    Err("invalid target ref"),
                ),
                ("refs/heads/main", Err("launch"), Err("launch")),
            ] {
                let mut v = source();
                v["target_ref"] = json!(target);
                let mut io = RefCheck { log: vec![], reply };
                assert_eq!(admit(&mut io, &identity(&v), "main"), expected);
                assert_eq!(io.log, [["git", "check-ref-format", target]]);
            }
        }
        #[derive(Default)]
        struct Service {
            reference: Option<Outcome<bool>>,
            git: std::collections::VecDeque<Outcome<String>>,
            variables: std::collections::VecDeque<(&'static str, Outcome<String>)>,
            received: Vec<String>,
            replies: std::collections::VecDeque<Outcome<Reply>>,
        }
        impl Remote for Service {
            type Json = Value;
            type Error = Box<dyn Error>;
            fn url(repo: &str, path: &str) -> String {
                Native::url(repo, path)
            }
            fn execute(&mut self, program: &str, args: [&str; 6]) -> Outcome<Reply> {
                assert_eq!(program, "python3");
                assert_eq!(
                    args[..5],
                    [
                        "-I",
                        "-c",
                        "import subprocess,sys; sys.exit(subprocess.run(sys.argv[1:], timeout=60).returncode)",
                        "gh",
                        "api"
                    ]
                );
                self.received.push(args[5].into());
                self.replies.pop_front().expect("unexpected metadata read")
            }
            fn failure(bytes: &[u8]) -> Self::Error {
                Native::failure(bytes)
            }
            fn decode(bytes: &[u8]) -> Outcome<Value> {
                Native::decode(bytes)
            }
        }
        impl Service {
            fn new(values: &[Value]) -> Self {
                Self {
                    received: vec![],
                    reference: None,
                    git: Default::default(),
                    variables: Default::default(),
                    replies: values
                        .iter()
                        .map(|v| {
                            Ok(Reply {
                                success: true,
                                stdout: serde_json::to_vec(v).unwrap(),
                                stderr: b"ignored".to_vec(),
                            })
                        })
                        .collect(),
                }
            }
        }
        #[test]
        fn metadata_supervises_each_read_for_sixty_seconds_and_decodes_only_successful_stdout() {
            let mut io = Service::new(&[json!({"n":7}), Value::Null]);
            io.replies.push_back(Ok(Reply {
                success: true,
                stdout: b"{} []".to_vec(),
                stderr: b"later".to_vec(),
            }));
            assert_eq!(api(&mut io, "Org/P", "pulls/7").unwrap(), json!({"n":7}));
            assert_eq!(
                api(&mut io, "Org/P", "branches/x%2Fy").unwrap(),
                Value::Null
            );
            assert!(
                api(&mut io, "R/Q", "commits?sha=x&per_page=100")
                    .unwrap_err()
                    .to_string()
                    .contains("trailing characters")
            );
            assert_eq!(
                io.received,
                [
                    "repos/Org/P/pulls/7",
                    "repos/Org/P/branches/x%2Fy",
                    "repos/R/Q/commits?sha=x&per_page=100"
                ]
            );
        }
        #[test]
        fn launch_and_timeout_failures_precede_decoding_and_keep_lossy_trimmed_stderr() {
            let mut io = Service::default();
            io.replies.push_back(Err("cannot start".into()));
            io.replies.push_back(Ok(Reply {
                success: false,
                stdout: b"{".to_vec(),
                stderr: b"\r\nTimed out \xff \t".to_vec(),
            }));
            for msg in ["cannot start", "Timed out �"] {
                assert_eq!(api(&mut io, "R/P", "path").unwrap_err().to_string(), msg);
            }
            assert_eq!(io.received, ["repos/R/P/path"; 2]);
        }
        #[test]
        fn history_requires_the_first_commit_to_be_the_protected_target_even_when_ancestor_is_present()
         {
            for page in [
                json!({}),
                json!([]),
                json!([{"sha":"base"},{"sha":"target"}]),
                json!([{"sha":42},{"sha":"base"}]),
            ] {
                assert_eq!(scan(&page, "base", "target"), None);
            }
        }
        #[test]
        fn history_distinguishes_a_late_match_from_a_bound_page_requiring_comparison() {
            let mut page = json!([{"sha":"target"},null,{},{"sha":"Base"}]);
            assert_eq!(scan(&page, "target", "target"), Some(true));
            assert_eq!(scan(&page, "base", "target"), Some(false));
            page.as_array_mut().unwrap().push(json!({"sha":"base"}));
            assert_eq!(scan(&page, "base", "target"), Some(true));
            assert!(!named(json!({"merge_base_commit":{"sha":2}}).common(), "2"));
            assert!(named(
                json!({"merge_base_commit":{"sha":"a"}}).common(),
                "a"
            ));
        }
        impl Lineage for Service {
            fn page(target: &str) -> String {
                Native::page(target)
            }
            fn compare(ancestor: &str, target: &str) -> String {
                Native::compare(ancestor, target)
            }
            fn reject(reason: &'static str) -> Self::Error {
                Native::reject(reason)
            }
        }
        #[test]
        fn equal_commits_skip_all_reads_and_a_bound_hit_needs_only_one_page() {
            let mut io = Service::new(&[json!([{"sha":"T"},{"sha":"B"}])]);
            require_ancestor(&mut io, "A/P", "T", "T", "outside").unwrap();
            assert!(io.received.is_empty());
            require_ancestor(&mut io, "A/P", "B", "T", "outside").unwrap();
            assert_eq!(io.received, ["repos/A/P/commits?sha=T&per_page=100"]);
        }
        #[test]
        fn a_mismatched_head_or_a_read_error_cannot_be_overridden_by_compare() {
            let mut io = Service::new(&[json!([{"sha":"B"},{"sha":"T"}])]);
            io.replies.push_back(Err("history unavailable".into()));
            for msg in [
                "commit history does not bind the protected target",
                "history unavailable",
            ] {
                assert_eq!(
                    require_ancestor(&mut io, "A/P", "B", "T", "outside")
                        .unwrap_err()
                        .to_string(),
                    msg
                );
            }
            assert_eq!(io.received, ["repos/A/P/commits?sha=T&per_page=100"; 2]);
        }
        #[test]
        fn a_bound_miss_compares_in_ancestor_target_order_and_preserves_the_first_failure() {
            for (comparison, error) in [
                (Some(json!({"merge_base_commit":{"sha":"B"}})), None),
                (
                    Some(json!({"merge_base_commit":{"sha":"T"}})),
                    Some("outside"),
                ),
                (Some(Value::Null), Some("outside")),
                (None, Some("cannot compare")),
            ] {
                let mut io = Service::new(&[json!([{"sha":"T"}])]);
                io.replies.push_back(match comparison {
                    Some(v) => Ok(Reply {
                        success: true,
                        stdout: serde_json::to_vec(&v).unwrap(),
                        stderr: vec![],
                    }),
                    None => Err("cannot compare".into()),
                });
                assert_eq!(
                    require_ancestor(&mut io, "A/P", "B", "T", "outside")
                        .err()
                        .map(|e| e.to_string())
                        .as_deref(),
                    error
                );
                assert_eq!(
                    io.received,
                    [
                        "repos/A/P/commits?sha=T&per_page=100",
                        "repos/A/P/compare/B...T"
                    ]
                );
            }
        }
        fn pull() -> Value {
            json!({"number":1,"state":"open","merged":false,"head":{"sha":"a".repeat(40)},
                "base":{"ref":"integration-q/s","repo":{"full_name":"A-b/._P"}},
                "labels":[null,{"name":"Lean-cache-produce"},{"name":"lean-cache-produce"}]})
        }
        #[test]
        fn pr_number_must_be_an_unsigned_json_number_before_head_or_state_checks() {
            let s = source();
            let src = identity(&s);
            let mut pr = pull();
            assert_eq!(check_pr(&pr, &src, "A-b/._P", false), Ok(()));
            pr["head"] = Value::Null;
            for number in [
                json!("1"),
                json!(1.0),
                json!(-1),
                json!(true),
                json!(2),
                Value::Null,
            ] {
                pr["number"] = number;
                assert_eq!(
                    check_pr(&pr, &src, "A-b/._P", true),
                    Err("source PR identity differs")
                );
            }
            pr["number"] = json!(1);
            assert_eq!(check_pr(&pr, &src, "A-b/._P", true), Err(PR_CHANGED));
        }
        #[test]
        fn only_prepare_requires_an_exact_label_and_only_pack_accepts_a_merged_closed_pr() {
            let s = source();
            let src = identity(&s);
            let mut pr = pull();
            for labels in [
                Value::Null,
                json!({"name":"lean-cache-produce"}),
                json!([{},null,{"name":"Lean-cache-produce"}]),
            ] {
                pr["labels"] = labels;
                assert_eq!(
                    check_pr(&pr, &src, "A-b/._P", false),
                    Err("PR is no longer opted-in for preparation")
                );
                assert_eq!(check_pr(&pr, &src, "A-b/._P", true), Ok(()));
            }
            pr["state"] = json!("closed");
            for merged in [json!(false), json!("true"), json!(1), Value::Null] {
                pr["merged"] = merged;
                assert_eq!(check_pr(&pr, &src, "A-b/._P", true), Err(PR_CHANGED));
            }
            pr["merged"] = json!(true);
            assert_eq!(check_pr(&pr, &src, "A-b/._P", false), Err(PR_CHANGED));
            assert_eq!(check_pr(&pr, &src, "A-b/._P", true), Ok(()));
        }
        #[test]
        fn changed_head_branch_or_repository_precedes_label_removal_in_both_modes() {
            let s = source();
            let src = identity(&s);
            for pointer in ["/head/sha", "/base/ref", "/base/repo/full_name"] {
                let mut pr = pull();
                pr["labels"] = Value::Null;
                *pr.pointer_mut(pointer).unwrap() = json!("mismatch");
                for packing in [false, true] {
                    assert_eq!(
                        check_pr(&pr, &src, "A-b/._P", packing),
                        Err("PR head or target changed, or PR is no longer open")
                    );
                }
            }
        }
        #[test]
        fn protection_is_checked_before_the_commit_and_a_protected_zero_commit_keeps_its_shape() {
            for flag in [Value::Null, json!(false), json!(1), json!("true")] {
                assert_eq!(
                    check_target(&json!({"protected":flag})),
                    Err("producer target is not protected")
                );
            }
            for sha in [
                Value::Null,
                json!(4),
                json!("f".repeat(39)),
                json!("A".repeat(40)),
            ] {
                assert_eq!(
                    check_target(&json!({"protected":true,"commit":{"sha":sha}})),
                    Err("protected target has no commit identity")
                );
            }
            for sha in ["0".repeat(40), "e".repeat(40)] {
                assert_eq!(
                    check_target(&json!({"protected":true,"commit":{"sha":sha}})),
                    Ok(sha.as_str())
                );
            }
        }
        fn attempt() -> Value {
            json!({"id":42,"run_attempt":2,"event":"pull_request","head_sha":"a".repeat(40),"path":".github/workflows/lean-cache-publish.yml"})
        }
        #[test]
        fn attempt_ids_allow_strings_or_unsigned_numbers_but_bind_the_exact_event_head_and_path() {
            let s = source();
            let src = identity(&s);
            for run in [json!(42), json!("42")] {
                for number in [json!(2), json!("2")] {
                    let mut a = attempt();
                    a["id"] = run.clone();
                    a["run_attempt"] = number;
                    assert_eq!(check_attempt(&a, &src), Ok(()));
                }
            }
            for (k, bad) in [
                ("id", json!("042")),
                ("id", json!(42.0)),
                ("run_attempt", json!(-2)),
                ("run_attempt", json!("02")),
                ("event", json!("pull_request_target")),
                ("head_sha", json!("b".repeat(40))),
                ("path", json!("lean-cache-publish.yml")),
            ] {
                for v in [bad, Value::Null] {
                    let mut a = attempt();
                    a[k] = v;
                    assert_eq!(
                        check_attempt(&a, &src),
                        Err("source run does not bind the PR head and workflow")
                    );
                }
            }
        }
        impl Routes for Service {
            fn branch(name: &str) -> String {
                Native::branch(name)
            }
            fn request(number: &str) -> String {
                Native::request(number)
            }
            fn run(run: &str, attempt: &str) -> String {
                Native::run(run, attempt)
            }
        }

        fn chain() -> [Value; 7] {
            let t = "d".repeat(40);
            [
                json!({"protected":true,"commit":{"sha":t}}),
                json!([{"sha":t}]),
                json!({"merge_base_commit":{"sha":"c".repeat(40)}}),
                pull(),
                attempt(),
                json!([{"sha":t}]),
                json!({"merge_base_commit":{"sha":"e".repeat(40)}}),
            ]
        }
        fn observe(io: &mut Service, packing: bool) -> Outcome<()> {
            verify_origin(
                io,
                &identity(&source()),
                "A-b/._P",
                packing,
                &"e".repeat(40),
            )
        }
        #[test]
        fn branch_base_pr_attempt_and_runtime_use_the_original_paths_in_order() {
            let mut io = Service::new(&chain());
            observe(&mut io, false).unwrap();
            let head = "d".repeat(40);
            let page = format!("repos/A-b/._P/commits?sha={head}&per_page=100");
            assert_eq!(
                io.received,
                [
                    "repos/A-b/._P/branches/integration-q%2Fs".to_owned(),
                    page.clone(),
                    format!("repos/A-b/._P/compare/{}...{head}", "c".repeat(40)),
                    "repos/A-b/._P/pulls/1".to_owned(),
                    "repos/A-b/._P/actions/runs/42/attempts/2".to_owned(),
                    page,
                    format!("repos/A-b/._P/compare/{}...{head}", "e".repeat(40))
                ]
            );
        }
        #[test]
        fn each_remote_failure_or_mismatch_suppresses_all_following_requests() {
            for (i, error) in [
                UNPROTECTED,
                WRONG_HISTORY,
                "B is not in the target history",
                PR_NUMBER,
                WRONG_ATTEMPT,
                WRONG_HISTORY,
                "workflow runtime is outside target history",
            ]
            .iter()
            .enumerate()
            {
                let mut responses = chain();
                responses[i] = Value::Null;
                let mut io = Service::new(&responses);
                assert_eq!(observe(&mut io, false).unwrap_err().to_string(), *error);
                assert_eq!(io.received.len(), i + 1);
                let mut io = Service::new(&responses);
                io.replies[i] = Err("offline".into());
                assert_eq!(observe(&mut io, false).unwrap_err().to_string(), "offline");
                assert_eq!(io.received.len(), i + 1);
            }
        }
        #[test]
        fn packing_passes_the_merged_pr_and_skips_both_equal_ancestry_reads() {
            let mut p = pull();
            p["labels"] = Value::Null;
            p["state"] = json!("closed");
            p["merged"] = json!(true);
            let base = "c".repeat(40);
            for packing in [false, true] {
                let mut io = Service::new(&[
                    json!({"protected":true,"commit":{"sha":base}}),
                    p.clone(),
                    attempt(),
                ]);
                let r = verify_origin(&mut io, &identity(&source()), "A-b/._P", packing, &base);
                if packing {
                    r.unwrap();
                    assert_eq!(io.received.len(), 3);
                } else {
                    assert_eq!(r.unwrap_err().to_string(), PR_CHANGED);
                    assert_eq!(io.received.len(), 2);
                }
            }
        }
        impl Environment for Service {
            fn var(&mut self, key: &str) -> Outcome<String> {
                self.received.push(key.into());
                let (expected, value) = self
                    .variables
                    .pop_front()
                    .expect("unexpected environment read");
                assert_eq!(key, expected);
                value
            }
            fn workflow(repo: &str, path: &str, reference: &str) -> String {
                Native::workflow(repo, path, reference)
            }
            fn borrow(value: &String) -> &str {
                Native::borrow(value)
            }
        }
        fn dispatch_inputs() -> [(&'static str, String); 7] {
            [
                ("GITHUB_EVENT_NAME", "workflow_dispatch".into()),
                ("GITHUB_REF", "refs/heads/integration-q/s".into()),
                ("SOURCE_REF", "refs/heads/integration-q/s".into()),
                ("SOURCE_SHA", "b".repeat(40)),
                ("GITHUB_SHA", "e".repeat(40)),
                (
                    "GITHUB_WORKFLOW_REF",
                    "A-b/._P/.github/workflows/lean-cache-publish.yml@refs/heads/integration-q/s"
                        .into(),
                ),
                ("GITHUB_WORKFLOW_SHA", "e".repeat(40)),
            ]
        }
        fn dispatched_service() -> Service {
            let mut io = Service::default();
            io.variables
                .extend(dispatch_inputs().map(|(k, v)| (k, Ok(v))));
            io
        }
        #[test]
        fn workflow_dispatch_binds_the_merge_input_and_distinct_target_runtime() {
            let mut io = dispatched_service();
            let (sha, path) = dispatch(&mut io, &identity(&source()), "A-b/._P").unwrap();
            assert_eq!(sha, "e".repeat(40));
            assert_eq!(path, dispatch_inputs()[5].1);
            assert_eq!(io.received, dispatch_inputs().map(|(k, _)| k));
        }
        #[test]
        fn dispatch_stops_before_reading_the_second_half_of_a_failed_pair() {
            for (i, expected) in [SCOPE, SCOPE, INPUTS, INPUTS, RUNTIME, PIN, PIN]
                .iter()
                .enumerate()
            {
                for (answer, error) in [
                    (Ok("0".repeat(40)), *expected),
                    (Err("variable unavailable".into()), "variable unavailable"),
                ] {
                    let mut io = dispatched_service();
                    io.variables[i].1 = answer;
                    assert_eq!(
                        dispatch(&mut io, &identity(&source()), "A-b/._P")
                            .unwrap_err()
                            .to_string(),
                        error
                    );
                    assert_eq!(io.received.len(), i + 1);
                }
            }
        }
        impl Checkout for Service {
            type Root = Path;
            fn observe(&mut self, root: &Path, args: &[&str]) -> Outcome<String> {
                assert_eq!(root, Path::new("/mock"));
                self.received.push(args.join(" "));
                self.git.pop_front().expect("unexpected git command")
            }
            fn parents(value: &str) -> Words<'_> {
                Native::parents(value)
            }
        }
        fn checkout_service() -> Service {
            let mut io = Service::default();
            io.git.extend([
                Ok("b".repeat(40)),
                Ok(format!(
                    " \t{}\u{2003}{}\r\n",
                    "c".repeat(40),
                    "a".repeat(40)
                )),
            ]);
            io.variables
                .push_back(("GITHUB_REPOSITORY", Ok("A-b/._P".into())));
            io
        }
        fn check_local(io: &mut Service) -> Outcome<()> {
            checkout(io, Path::new("/mock"), &identity(&source()), "A-b/._P")
        }

        #[test]
        fn checkout_requires_exactly_base_then_head_before_reading_the_repository() {
            let mut io = checkout_service();
            check_local(&mut io).unwrap();
            assert_eq!(
                io.received,
                [
                    "rev-parse HEAD",
                    "show -s --format=%P HEAD",
                    "GITHUB_REPOSITORY"
                ]
            );
            let b = "c".repeat(40);
            let h = "a".repeat(40);
            for line in [
                String::new(),
                b.clone(),
                format!("{h} {b}"),
                format!("{b} {b}"),
                format!("{b} {h} {b}"),
            ] {
                let mut io = checkout_service();
                io.git[1] = Ok(line);
                assert_eq!(
                    check_local(&mut io).unwrap_err().to_string(),
                    "source M parents are not B,H"
                );
                assert_eq!(io.received.len(), 2);
            }
        }
        #[test]
        fn checkout_preserves_git_failures_and_first_merge_or_repository_mismatch() {
            for i in 0..2 {
                let mut io = checkout_service();
                io.git[i] = Err("git refused".into());
                assert_eq!(check_local(&mut io).unwrap_err().to_string(), "git refused");
                assert_eq!(io.received.len(), i + 1);
            }
            let mut io = checkout_service();
            io.git[0] = Ok("a".repeat(40));
            assert_eq!(
                check_local(&mut io).unwrap_err().to_string(),
                "checkout is not source merge M"
            );
            assert_eq!(io.received.len(), 1);
            for (value, msg) in [
                (Ok("a-b/._P".into()), "foreign source repository"),
                (Err("variable missing".into()), "variable missing"),
            ] {
                let mut io = checkout_service();
                io.variables[0].1 = value;
                assert_eq!(check_local(&mut io).unwrap_err().to_string(), msg);
                assert_eq!(io.received.len(), 3);
            }
        }
        impl Output for Service {
            fn record(
                source: &Value,
                reference: &str,
                sha: &String,
                workflow: &String,
                run: String,
                attempt: String,
            ) -> Value {
                Native::record(source, reference, sha, workflow, run, attempt)
            }
        }
        fn recorded_service() -> Service {
            let mut io = Service::default();
            io.variables.extend([
                ("GITHUB_RUN_ID", Ok("001".into())),
                ("GITHUB_RUN_ATTEMPT", Ok("2 ".into())),
            ]);
            io
        }
        #[test]
        fn record_keeps_runtime_run_and_attempt_as_supplied_and_repeats_the_pinned_sha() {
            let mut io = recorded_service();
            let out = finish(&mut io, &source(), "ref", &"sha".into(), &"workflow".into()).unwrap();
            assert_eq!(
                out,
                json!({"source":source(),"runtime":{"ref":"ref","sha":"sha","workflow_sha":"sha","workflow_ref":"workflow","run":"001","attempt":"2 "}})
            );
            assert_eq!(io.received, ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"]);
        }
        #[test]
        fn missing_run_stops_before_the_attempt_and_neither_failure_produces_a_record() {
            for i in 0..2 {
                let mut io = recorded_service();
                io.variables[i].1 = Err("variable unavailable".into());
                assert_eq!(
                    finish(&mut io, &source(), "ref", &"sha".into(), &"workflow".into())
                        .unwrap_err()
                        .to_string(),
                    "variable unavailable"
                );
                assert_eq!(io.received.len(), i + 1);
            }
        }
        fn binding_service() -> Service {
            let mut io = Service::new(&chain());
            let mut local = checkout_service();
            io.variables = dispatched_service().variables;
            io.git = local.git;
            io.variables.append(&mut local.variables);
            io.variables.append(&mut recorded_service().variables);
            io
        }
        fn binding(io: &mut Service, packing: bool) -> Outcome<Value> {
            let s = source();
            bind(
                io,
                Path::new("/mock"),
                &s,
                &identity(&s),
                "A-b/._P",
                packing,
            )
        }

        #[test]
        fn runtime_metadata_follows_dispatch_checkout_and_the_last_ancestry_response() {
            let mut io = binding_service();
            let record = binding(&mut io, false).unwrap();
            assert_eq!(
                record,
                json!({"source":source(),"runtime":{
                    "ref":"refs/heads/integration-q/s","sha":"e".repeat(40),"workflow_sha":"e".repeat(40),
                    "workflow_ref":"A-b/._P/.github/workflows/lean-cache-publish.yml@refs/heads/integration-q/s",
                    "run":"001","attempt":"2 "
                }})
            );
            assert_eq!(io.received.len(), 19);
            assert_eq!(
                &io.received[7..11],
                [
                    "rev-parse HEAD",
                    "show -s --format=%P HEAD",
                    "GITHUB_REPOSITORY",
                    "repos/A-b/._P/branches/integration-q%2Fs"
                ]
            );
            assert_eq!(&io.received[17..], ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"]);
        }

        #[test]
        fn earlier_failures_prevent_later_checkout_remote_or_runtime_reads() {
            for (stage, n, msg) in [
                (0, 1, SCOPE),
                (1, 8, "git error"),
                (2, 17, "last comparison"),
                (3, 18, "runtime run"),
            ] {
                let mut io = binding_service();
                io.variables[8].1 = Err("runtime run".into());
                if stage < 3 {
                    io.replies[6] = Err("last comparison".into());
                }
                if stage < 2 {
                    io.git[0] = Err("git error".into());
                }
                if stage == 0 {
                    io.variables[0].1 = Ok("push".into());
                }
                assert_eq!(binding(&mut io, true).unwrap_err().to_string(), msg);
                assert_eq!(io.received.len(), n);
            }
        }
        impl Reference for Service {
            type Error = Box<dyn Error>;
            fn refuse(message: &'static str) -> Self::Error {
                message.into()
            }
            fn check(&mut self, program: &str, operation: &str, target: &str) -> Outcome<bool> {
                self.received
                    .push(format!("{program} {operation} {target}"));
                self.reference.take().expect("unexpected reference check")
            }
        }
        impl Source for Service {
            fn parse(raw: &String) -> Outcome<Value> {
                Native::parse(raw)
            }
            fn project(value: &Value) -> Identity<'_> {
                Native::project(value)
            }
        }
        fn preparation() -> Service {
            let mut io = binding_service();
            io.reference = Some(Ok(true));
            io.variables
                .push_front(("PR_SOURCE", Ok(source().to_string())));
            io
        }
        fn request(io: &mut Service, mode: Option<&str>) -> Outcome<Value> {
            prepare(io, Path::new("/mock"), mode, "main")
        }
        #[test]
        fn preparation_mode_precedes_source_loading_and_only_pack_allows_merged_without_opt_in() {
            let mut io = Service::default();
            for bad in [None, Some(""), Some("pack "), Some("Prepare")] {
                assert_eq!(
                    request(&mut io, bad).unwrap_err().to_string(),
                    "expected prepare or pack"
                );
            }
            assert!(io.received.is_empty());
            for mode in ["prepare", "pack"] {
                let mut io = preparation();
                let mut p = pull();
                p["state"] = json!("closed");
                p["merged"] = json!(true);
                p["labels"] = json!([]);
                io.replies[3].as_mut().unwrap().stdout = serde_json::to_vec(&p).unwrap();
                let outcome = request(&mut io, Some(mode));
                if mode == "prepare" {
                    assert_eq!(outcome.unwrap_err().to_string(), PR_CHANGED);
                    assert_eq!(io.received.len(), 16);
                } else {
                    assert_eq!(outcome.unwrap()["source"], source());
                    assert_eq!(io.received.len(), 21);
                }
                assert_eq!(
                    &io.received[..3],
                    [
                        "PR_SOURCE",
                        "git check-ref-format refs/heads/integration-q/s",
                        "GITHUB_EVENT_NAME"
                    ]
                );
            }
        }
        #[test]
        fn source_read_decode_validation_and_ref_failures_prevent_dispatch_reads() {
            let mut io = preparation();
            io.variables[0].1 = Err("missing source".into());
            assert_eq!(
                request(&mut io, Some("pack")).unwrap_err().to_string(),
                "missing source"
            );
            assert_eq!(io.received, ["PR_SOURCE"]);
            for (v, error) in [
                ("{", "EOF while parsing an object"),
                ("null", "invalid source identity fields"),
            ] {
                let mut io = preparation();
                io.variables[0].1 = Ok(v.into());
                assert!(
                    request(&mut io, Some("prepare"))
                        .unwrap_err()
                        .to_string()
                        .starts_with(error)
                );
                assert_eq!(io.received, ["PR_SOURCE"]);
            }
            for (status, error) in [
                (Ok(false), "invalid target ref"),
                (Err("no git".into()), "no git"),
            ] {
                let mut io = preparation();
                io.reference = Some(status);
                assert_eq!(
                    request(&mut io, Some("prepare")).unwrap_err().to_string(),
                    error
                );
                assert_eq!(io.received.len(), 2);
            }
        }
        #[test]
        fn complete_prepare_preserves_the_source_and_reaches_the_same_runtime_as_pack() {
            let prep = request(&mut preparation(), Some("prepare")).unwrap();
            assert_eq!(prep, request(&mut preparation(), Some("pack")).unwrap());
            assert_eq!(prep["source"], source());
            assert_eq!(prep["runtime"]["run"], "001");
        }
    }
}
