#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const CURRENT: &str = "3965a19507e1736dfd1a6239cd9b0d0b4c12df32";
const HISTORICAL: &str = "2357651bf339ec2e691a62f4a8dc8445a09276d4";

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Issuer {
    Current,
    Historical,
    Installed,
    Unsupported,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Issuer::Current) <==> current,
    (result == Issuer::Historical) <==> !current && historical,
    (result == Issuer::Installed) <==> !current && !historical && installed,
    (result == Issuer::Unsupported) <==> !current && !historical && !installed,
))]
fn select_issuer(current: bool, historical: bool, installed: bool) -> Issuer {
    if current {
        Issuer::Current
    } else if historical {
        Issuer::Historical
    } else if installed {
        Issuer::Installed
    } else {
        Issuer::Unsupported
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> !installed && inspector_member,
))]
fn use_packaged_input(installed: bool, inspector_member: bool) -> bool {
    !installed && inspector_member
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> explicit_issuer && host_file,
))]
fn use_ignored_host_copy(explicit_issuer: bool, host_file: bool) -> bool {
    explicit_issuer && host_file
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
verus! {type Text=Seq<char>;}
#[cfg(verus_keep_ghost)]
verus! {
trait Seed:Sized {
type Path;
type Arg;
type Fault;
fn join(p:&Self::Path,s:&str)->(r:Self::Path) ensures r==Self::joined(*p,s@);
fn normal(s:&str)->(r:bool) ensures r==Self::normal_parts(s@);
fn under(s:&str,dir:&str)->(r:bool) ensures r==Self::starts(s@,dir@);
fn reason(msg:&'static str)->(r:Self::Fault) ensures r==Self::message(msg@);
fn bad_path(s:&str)->(r:Self::Fault) ensures r==Self::invalid(s@);
fn not_file(p:&Self::Path)->(r:Self::Fault) ensures r==Self::irregular(*p);
fn equal(a:&str,b:&str)->(r:bool) ensures r==(a@==b@);
fn sha(b:&[u8])->(r:String) ensures r@==Self::digest(b@);
fn text(&mut self,p:&Self::Path)->(r:Result<String,Self::Fault>) ensures (*final(self),r)==old(self).read_text(*p);
fn regular(&mut self,p:&Self::Path)->(r:Result<bool,Self::Fault>) ensures (*final(self),r)==old(self).metadata(*p);
fn bytes(&mut self,p:&Self::Path)->(r:Result<Vec<u8>,Self::Fault>) ensures (*final(self),r)==old(self).read(*p);
fn split<'b>(s:&'b str)->(r:Option<(&'b str,&'b str)>) ensures r==Self::pair(s);
spec fn joined(p:Self::Path,s:Text)->Self::Path;
spec fn normal_parts(s:Text)->bool;
spec fn starts(s:Text,d:Text)->bool;
spec fn message(s:Text)->Self::Fault;
spec fn invalid(s:Text)->Self::Fault;
spec fn irregular(p:Self::Path)->Self::Fault;
spec fn digest(b:Seq<u8>)->Text;
spec fn read_text(self,p:Self::Path)->(Self,Result<String,Self::Fault>);
spec fn metadata(self,p:Self::Path)->(Self,Result<bool,Self::Fault>);
spec fn read(self,p:Self::Path)->(Self,Result<Vec<u8>,Self::Fault>);
spec fn pair(s:&str)->Option<(&str,&str)>;
}
}
#[cfg(not(verus_keep_ghost))]
trait Seed: Sized {
    type Path;
    type Arg;
    type Fault;
    fn join(p: &Self::Path, s: &str) -> Self::Path;
    fn normal(s: &str) -> bool;
    fn under(s: &str, dir: &str) -> bool;
    fn reason(msg: &'static str) -> Self::Fault;
    fn bad_path(s: &str) -> Self::Fault;
    fn not_file(p: &Self::Path) -> Self::Fault;
    fn equal(a: &str, b: &str) -> bool;
    fn sha(b: &[u8]) -> String;
    fn text(&mut self, p: &Self::Path) -> Result<String, Self::Fault>;
    fn regular(&mut self, p: &Self::Path) -> Result<bool, Self::Fault>;
    fn bytes(&mut self, p: &Self::Path) -> Result<Vec<u8>, Self::Fault>;
    fn split<'b>(s: &'b str) -> Option<(&'b str, &'b str)>;
}
#[cfg(verus_keep_ghost)]
verus! {
trait Rows<'a> {
type Iter;
fn lines(s:&'a str)->(r:Self::Iter) ensures Self::left(&r)==Self::rows(s@);
fn line(it:&mut Self::Iter)->(r:Option<&'a str>) ensures match r{None=>Self::left(old(it)).len()==0,Some(s)=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==s && Self::left(final(it))==Self::left(old(it)).drop_first()};
spec fn rows(s:Text)->Seq<&'a str>;
spec fn left(it:&Self::Iter)->Seq<&'a str>;
}
}
#[cfg(not(verus_keep_ghost))]
trait Rows<'a> {
    type Iter;
    fn lines(s: &'a str) -> Self::Iter;
    fn line(it: &mut Self::Iter) -> Option<&'a str>;
}
#[cfg(verus_keep_ghost)]
verus! {
trait Build:Seed {
type Status;
fn directory(&mut self)->(r:Result<Self::Path,Self::Fault>) ensures (*final(self),r)==old(self).project();
fn cwd(&mut self)->(r:Result<Self::Path,Self::Fault>) ensures (*final(self),r)==old(self).working();
fn destination(cwd:&Self::Path,arg:&Self::Arg)->(r:Self::Path) ensures r==Self::output(*cwd,*arg);
fn original(arg:&Self::Arg,name:&str)->(r:Self::Path) ensures r==Self::source(*arg,name@);
fn parent(file:&Self::Path)->(r:Option<Self::Path>) ensures r==Self::folder(*file);
fn mkdir(&mut self,p:&Self::Path)->(r:Result<(),Self::Fault>) ensures (*final(self),r)==old(self).created(*p);
fn write(&mut self,p:&Self::Path,b:&[u8])->(r:Result<(),Self::Fault>) ensures (*final(self),r)==old(self).written(*p,b@);
fn patch(&mut self,dir:&Self::Path,program:&str,args:&[&str],file:&Self::Path)->(r:Result<Self::Status,Self::Fault>) ensures (*final(self),r)==old(self).patched(*dir,program@,args.deep_view(),*file);
fn success(status:&Self::Status)->(r:bool) ensures r==Self::passed(*status);
fn bad_patch(issuer:&str,status:Self::Status)->(r:Self::Fault) ensures r==Self::rejected(issuer@,status);
fn changed(issuer:&str,name:&str)->(r:Self::Fault) ensures r==Self::mismatch(issuer@,name@);
spec fn project(self)->(Self,Result<Self::Path,Self::Fault>);
spec fn working(self)->(Self,Result<Self::Path,Self::Fault>);
spec fn output(cwd:Self::Path,arg:Self::Arg)->Self::Path;
spec fn source(arg:Self::Arg,n:Text)->Self::Path;
spec fn folder(file:Self::Path)->Option<Self::Path>;
spec fn created(self,p:Self::Path)->(Self,Result<(),Self::Fault>);
spec fn written(self,p:Self::Path,b:Seq<u8>)->(Self,Result<(),Self::Fault>);
spec fn patched(self,dir:Self::Path,program:Text,args:Seq<Text>,file:Self::Path)->(Self,Result<Self::Status,Self::Fault>);
spec fn passed(status:Self::Status)->bool;
spec fn rejected(issuer:Text,status:Self::Status)->Self::Fault;
spec fn mismatch(issuer:Text,name:Text)->Self::Fault;
}
}
#[cfg(not(verus_keep_ghost))]
trait Build: Seed {
    type Status;
    fn directory(&mut self) -> Result<Self::Path, Self::Fault>;
    fn cwd(&mut self) -> Result<Self::Path, Self::Fault>;
    fn destination(cwd: &Self::Path, arg: &Self::Arg) -> Self::Path;
    fn original(arg: &Self::Arg, name: &str) -> Self::Path;
    fn parent(file: &Self::Path) -> Option<Self::Path>;
    fn mkdir(&mut self, p: &Self::Path) -> Result<(), Self::Fault>;
    fn write(&mut self, p: &Self::Path, b: &[u8]) -> Result<(), Self::Fault>;
    fn patch(
        &mut self,
        dir: &Self::Path,
        program: &str,
        args: &[&str],
        file: &Self::Path,
    ) -> Result<Self::Status, Self::Fault>;
    fn success(status: &Self::Status) -> bool;
    fn bad_patch(issuer: &str, status: Self::Status) -> Self::Fault;
    fn changed(issuer: &str, name: &str) -> Self::Fault;
}

const BAD_ROW: &str = "invalid reader manifest row";
const NO_PARENT: &str = "missing package directory";
const ARITY: &str = "expected current source, historical source, and package directory";
const COPY: &str = "INPUTS.sha256";
const MARKER: &str = "current-issuer";
const DEFAULT_LIST: &str = "lake-seed-inputs.sha256";
const DEFAULT_PATCH: &str = "lake-seed-inputs.patch";
const OLD_LIST: &str = "lake-seed-historical.sha256";
const OLD_PATCH: &str = "lake-seed-historical.patch";

#[cfg(verus_keep_ghost)]
verus! {
type Done<S>=(S,Result<(),<S as Seed>::Fault>);
spec fn parsed<S:Seed>(line:&str,tools:bool)->Result<(&str,&str),S::Fault>{
    match S::pair(line){
        None=>Err(S::message(BAD_ROW@)),Some((d,n))=>if (!tools || S::starts(n@,"tools"@)) && S::normal_parts(n@){
            Ok((d,n))
        }else{Err(S::invalid(n@))}
    }
}
spec fn checked<S:Seed>(s:S,p:S::Path)->(S,Result<Vec<u8>,S::Fault>){
    let (s,r)=s.metadata(p);
    match r{Err(e)=>(s,Err(e)),Ok(false)=>(s,Err(S::irregular(p))),Ok(true)=>s.read(p)}
}
spec fn copied<S:Build>(s:S,source:S::Arg,target:S::Path,issuer:Text,line:&str)->Done<S>{
    match parsed::<S>(line,true){
        Err(e)=>(s,Err(e)),Ok((digest,name))=>{
            let (s,r)=checked(s,S::source(source,name@));
            match r{
                Err(e)=>(s,Err(e)),Ok(b)=>if S::digest(b@)!=digest@{(s,Err(S::mismatch(issuer,name@)))}else{
                    let file=S::joined(target,name@);
                    match S::folder(file){
                        None=>(s,Err(S::message(NO_PARENT@))),Some(parent)=>{
                            let (s,r)=s.created(parent);
                            match r{Err(e)=>(s,Err(e)),Ok(())=>s.written(file,b@)}
                        }
                    }
                }
            }
        }
    }
}
spec fn copies<S:Build>(s:S,src:S::Arg,dir:S::Path,issuer:Text,rows:Seq<&str>)->Done<S>
    decreases rows.len()
{
    if rows.len()==0{(s,Ok(()))}else{
        let (s,r)=copied(s,src,dir,issuer,rows[0]);
        match r{Err(e)=>(s,Err(e)),Ok(())=>copies(s,src,dir,issuer,rows.drop_first())}
    }
}
spec fn adapted<S:Build>(s:S,dir:S::Path,issuer:Text,patch:S::Path)->Done<S>{
    let (s,r)=s.patched(dir,"patch"@,seq!["-p1"@,"-F"@,"0"@,"-i"@],patch);
    match r{
        Err(e)=>(s,Err(e)),Ok(status)=>if S::passed(status){(s,Ok(()))}else{(s,Err(S::rejected(issuer,status)))}
    }
}
spec fn packaged<S:Build+for<'a> Rows<'a>>(s:S,directory:S::Path,output:S::Path,source:S::Arg,issuer:Text,list:Text,patch:Text)->Done<S>{
    let target=S::joined(output,issuer);
    let (s,r)=s.read_text(S::joined(directory,list));
    match r{
        Err(e)=>(s,Err(e)),Ok(manifest)=>{
            let (s,r)=copies(s,source,target,issuer,S::rows(manifest@));
            match r{Err(e)=>(s,Err(e)),Ok(())=>{
                let (s,r)=s.written(S::joined(target,COPY@),vstd::utf8::encode_utf8(manifest@));
                match r{Err(e)=>(s,Err(e)),Ok(())=>adapted(s,target,issuer,S::joined(directory,patch))}
            }}
        }
    }
}
spec fn both<S:Build+for<'a> Rows<'a>>(s:S,dir:S::Path,out:S::Path,current:S::Arg,historical:S::Arg)->Done<S>{
    let (s,r)=s.created(out);
    match r{Err(e)=>(s,Err(e)),Ok(())=>{
        let (s,r)=s.written(S::joined(out,MARKER@),CURRENT.spec_bytes());
        match r{Err(e)=>(s,Err(e)),Ok(())=>{
            let (s,r)=packaged(s,dir,out,current,CURRENT@,DEFAULT_LIST@,DEFAULT_PATCH@);
            match r{Err(e)=>(s,Err(e)),Ok(())=>packaged(s,dir,out,historical,HISTORICAL@,OLD_LIST@,OLD_PATCH@)}
        }}
    }}
}
spec fn distribution<S:Build+for<'a> Rows<'a>>(s:S,args:Seq<S::Arg>)->Done<S>{
    if args.len()!=3{(s,Err(S::message(ARITY@)))}else{
        let (s,r)=s.project();
        match r{Err(e)=>(s,Err(e)),Ok(dir)=>{
            let (s,r)=s.working();
            match r{Err(e)=>(s,Err(e)),Ok(cwd)=>both(s,dir,S::output(cwd,args[2]),args[0],args[1])}
        }}
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==parsed::<S>(line,tools)))]
fn parse_row<S: Seed>(line: &str, tools: bool) -> Result<(&str, &str), S::Fault> {
    let Some((digest, name)) = S::split(line) else {
        return Err(S::reason(BAD_ROW));
    };
    if (tools && !S::under(name, "tools")) || !S::normal(name) {
        return Err(S::bad_path(name));
    }
    Ok((digest, name))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==checked(*old(s),*p)))]
fn checked_bytes<S: Seed>(s: &mut S, p: &S::Path) -> Result<Vec<u8>, S::Fault> {
    if !s.regular(p)? {
        return Err(S::not_file(p));
    }
    s.bytes(p)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==copied(*old(s),*source,*target,issuer@,line)))]
fn copy_row<S: Build>(
    s: &mut S,
    source: &S::Arg,
    target: &S::Path,
    issuer: &str,
    line: &str,
) -> Result<(), S::Fault> {
    let (digest, name) = parse_row::<S>(line, true)?;
    let original = S::original(source, name);
    let bytes = checked_bytes(s, &original)?;
    if !S::equal(S::sha(&bytes).as_str(), digest) {
        return Err(S::changed(issuer, name));
    }
    let file = S::join(target, name);
    let Some(parent) = S::parent(&file) else {
        return Err(S::reason(NO_PARENT));
    };
    s.mkdir(&parent)?;
    s.write(&file, &bytes)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==copies(*old(s),*source,*target,issuer@,S::rows(manifest@))))]
fn copy_manifest<'a, S: Build + Rows<'a>>(
    s: &mut S,
    source: &S::Arg,
    target: &S::Path,
    issuer: &str,
    manifest: &'a str,
) -> Result<(), S::Fault> {
    let mut it = S::lines(manifest);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant copies(*s,*source,*target,issuer@,S::left(&it))==copies(*old(s),*source,*target,issuer@,S::rows(manifest@)),
        decreases S::left(&it).len(),
    ))]
    loop {
        let Some(line) = S::line(&mut it) else {
            return Ok(());
        };
        copy_row(s, source, target, issuer, line)?;
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==adapted(*old(s),*dir,issuer@,*file)))]
fn adapt<S: Build>(s: &mut S, dir: &S::Path, issuer: &str, file: &S::Path) -> Result<(), S::Fault> {
    let args: &[&str] = &["-p1", "-F", "0", "-i"];
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(args.deep_view(),seq!["-p1"@,"-F"@,"0"@,"-i"@]);}
    let status = s.patch(dir, "patch", args, file)?;
    if !S::success(&status) {
        return Err(S::bad_patch(issuer, status));
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==packaged(*old(s),*directory,*output,*source,issuer@,list@,patch@)))]
fn package_reader<S: Build + for<'a> Rows<'a>>(
    s: &mut S,
    directory: &S::Path,
    output: &S::Path,
    source: &S::Arg,
    issuer: &str,
    list: &str,
    patch: &str,
) -> Result<(), S::Fault> {
    let target = S::join(output, issuer);
    let manifest = s.text(&S::join(directory, list))?;
    copy_manifest(s, source, &target, issuer, manifest.as_str())?;
    s.write(&S::join(&target, COPY), manifest.as_str().as_bytes())?;
    adapt(s, &target, issuer, &S::join(directory, patch))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==distribution(*old(s),args@)))]
fn package<S: Build + for<'a> Rows<'a>>(s: &mut S, args: &[S::Arg]) -> Result<(), S::Fault> {
    if args.len() != 3 {
        return Err(S::reason(ARITY));
    }
    let dir = s.directory()?;
    let cwd = s.cwd()?;
    let out = S::destination(&cwd, &args[2]);
    s.mkdir(&out)?;
    s.write(&S::join(&out, MARKER), CURRENT.as_bytes())?;
    package_reader(
        s,
        &dir,
        &out,
        &args[0],
        CURRENT,
        DEFAULT_LIST,
        DEFAULT_PATCH,
    )?;
    package_reader(s, &dir, &out, &args[1], HISTORICAL, OLD_LIST, OLD_PATCH)
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Pin {
    source_sha: String,
    sha256: String,
}
const PIN: &str = "Meta/tools-release.json";
const STAMP: &str = "tools/.release-sha256";
const STALE: &str = "installed tools stamp differs from its issuer pin";
#[cfg(verus_keep_ghost)]
verus! {
trait Installed:Seed {
type Io;
fn read_pin(&mut self,p:&Self::Path)->(r:Result<Vec<u8>,Self::Io>) ensures (*final(self),r)==old(self).observed(*p);
fn missing(e:&Self::Io)->(r:bool) ensures r==Self::absent(*e);
fn boxed(e:Self::Io)->(r:Self::Fault) ensures r==Self::converted(e);
fn decode_pin(b:&[u8])->(r:Result<Pin,Self::Fault>) ensures r==Self::decoded(b@);
fn different(seen:&str,issuer:&str)->(r:Self::Fault) ensures r==Self::conflict(seen@,issuer@);
fn trim(s:&str)->(r:&str) ensures r@==Self::trimmed(s@);
spec fn observed(self,p:Self::Path)->(Self,Result<Vec<u8>,Self::Io>);
spec fn absent(e:Self::Io)->bool;
spec fn converted(e:Self::Io)->Self::Fault;
spec fn decoded(b:Seq<u8>)->Result<Pin,Self::Fault>;
spec fn conflict(seen:Text,issuer:Text)->Self::Fault;
spec fn trimmed(s:Text)->Text;
}
}
#[cfg(not(verus_keep_ghost))]
trait Installed: Seed {
    type Io;
    fn read_pin(&mut self, p: &Self::Path) -> Result<Vec<u8>, Self::Io>;
    fn missing(e: &Self::Io) -> bool;
    fn boxed(e: Self::Io) -> Self::Fault;
    fn decode_pin(b: &[u8]) -> Result<Pin, Self::Fault>;
    fn different(seen: &str, issuer: &str) -> Self::Fault;
    fn trim(s: &str) -> &str;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn pin_result<S:Installed>(s:S,root:S::Path,issuer:Text)->(S,Result<Option<Pin>,S::Fault>){
    let (s,r)=s.observed(S::joined(root,PIN@));
    match r{
        Err(e)=>if S::absent(e){(s,Ok(None))}else{(s,Err(S::converted(e)))},
        Ok(b)=>match S::decoded(b@){
            Err(e)=>(s,Err(e)),Ok(p)=>if p.source_sha@!=issuer{(s,Err(S::conflict(p.source_sha@,issuer)))}else{
                let (s,r)=s.read_text(S::joined(root,STAMP@));
                match r{Err(e)=>(s,Err(e)),Ok(stamp)=>if S::trimmed(stamp@)!=p.sha256@{(s,Err(S::message(STALE@)))}else{(s,Ok(Some(p)))}}
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==pin_result(*old(s),*root,issuer@)))]
fn source_pin<S: Installed>(
    s: &mut S,
    root: &S::Path,
    issuer: &str,
) -> Result<Option<Pin>, S::Fault> {
    let b = match s.read_pin(&S::join(root, PIN)) {
        Err(e) => {
            if S::missing(&e) {
                return Ok(None);
            }
            return Err(S::boxed(e));
        }
        Ok(bytes) => bytes,
    };
    let pin = S::decode_pin(&b)?;
    if !S::equal(pin.source_sha.as_str(), issuer) {
        return Err(S::different(pin.source_sha.as_str(), issuer));
    }
    let stamp = s.text(&S::join(root, STAMP))?;
    if !S::equal(S::trim(stamp.as_str()), pin.sha256.as_str()) {
        return Err(S::reason(STALE));
    }
    Ok(Some(pin))
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    impl<T: Disk> Installed for T {
        type Io = io::Error;
        // verus-boundary 8c7adfc22a318de9c040da9d37bdedb4f35816eda98e6054ba8f89d384c6e151 Read native bytes while keeping the original io::Error.
        fn read_pin(&mut self, p: &Self::Path) -> Result<Vec<u8>, Self::Io> {
            self.load(p)
        }
        // verus-boundary 97652d1d427fa9815ca9ee02b2504fec94e9d34968754a40532d15ed982b74a3 Observe exactly io::ErrorKind::NotFound.
        fn missing(e: &Self::Io) -> bool {
            e.kind() == io::ErrorKind::NotFound
        }
        // verus-boundary b0115ac1778be433578c6f96c692d6d22d821ec98936e7a12397161335c94084 Preserve the original file error in a boxed error.
        fn boxed(e: Self::Io) -> Self::Fault {
            e.into()
        }
        // verus-boundary e711e8394e7d0b2439d1a6a869612a653e40f2c5dd90829ce8ce53a73ff2cea8 Decode the original source_sha and sha256 with serde_json.
        fn decode_pin(b: &[u8]) -> Result<Pin, Self::Fault> {
            Ok(serde_json::from_slice(b)?)
        }
        // verus-boundary 9cac42c6cd21e5b6b23430aeccc8991607fa2bdd787fe315fdf49625f0a72945 Interpolate both issuer IDs in their original order.
        fn different(seen: &str, issuer: &str) -> Self::Fault {
            format!("installed tools issuer {seen} differs from requested {issuer}").into()
        }
        // verus-boundary a06d2a096edc4451a11e7cf63a16b5d8a1c69db72a389134a779581268e973b2 Borrow the stamp after standard Rust whitespace trimming.
        fn trim(s: &str) -> &str {
            s.trim()
        }
    }

    use super::*;
    type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;
    trait Disk {
        fn manifest_dir(&mut self) -> Result<PathBuf>;
        fn current_dir(&mut self) -> Result<PathBuf>;
        fn create(&mut self, p: &Path) -> Result<()>;
        fn save(&mut self, p: &Path, b: &[u8]) -> Result<()>;
        fn read_text_file(&mut self, p: &Path) -> Result<String>;
        fn plain(&mut self, p: &Path) -> io::Result<bool>;
        fn load(&mut self, p: &Path) -> io::Result<Vec<u8>>;
        fn status(&mut self, cmd: &mut Command) -> Result<std::process::ExitStatus>;
    }
    struct Native;
    impl Disk for Native {
        // verus-boundary 78c29a1b55353f642015b2b56485a9e64beb74060ada65a3043ac28bd1396cd9 Canonicalize the original crate manifest directory.
        fn manifest_dir(&mut self) -> Result<PathBuf> {
            Ok(Path::new(env!("CARGO_MANIFEST_DIR")).canonicalize()?)
        }
        // verus-boundary 53d8238e70170f9bb19e3cb7a2a171f7f912e180f7591310b18adeff6d7c0608 Read the process working directory.
        fn current_dir(&mut self) -> Result<PathBuf> {
            Ok(env::current_dir()?)
        }
        // verus-boundary 4d45d0b5a35169e85a5f6b14d413377818a99609dd1b45129edb59a02e666f9e Create the directory and ancestors with std::fs.
        fn create(&mut self, p: &Path) -> Result<()> {
            Ok(fs::create_dir_all(p)?)
        }
        // verus-boundary 03ac56b9daba2dea059a0167343c370f94136a5364fd712892ab3fa350cab5e8 Write supplied bytes to the specified native file.
        fn save(&mut self, p: &Path, b: &[u8]) -> Result<()> {
            Ok(fs::write(p, b)?)
        }
        // verus-boundary 6e556f07c157bff822180cbdd7f718dc6df26661b6d78407b6a97734966cc663 Read the UTF-8 file using std::fs.
        fn read_text_file(&mut self, p: &Path) -> Result<String> {
            Ok(fs::read_to_string(p)?)
        }
        // verus-boundary 4acb99c0e19097642c866a8d28cc43685be3a7dea752a98f7ce4593e713cb8de Observe the regular-file bit on symlink_metadata without following the final link.
        fn plain(&mut self, p: &Path) -> io::Result<bool> {
            Ok(fs::symlink_metadata(p)?.is_file())
        }
        // verus-boundary b86d633b154d637215940d8531c08717aec8f6dec39aab9792a2b4bec26a57be Read native file bytes using std::fs.
        fn load(&mut self, p: &Path) -> io::Result<Vec<u8>> {
            fs::read(p)
        }
        // verus-boundary 01d568a9c2e9dbc44d251c97521b5d25219c692288dcd271081c8a30801a7b72 Run the prepared command with the original inherited standard streams.
        fn status(&mut self, cmd: &mut Command) -> Result<std::process::ExitStatus> {
            Ok(cmd.status()?)
        }
    }
    impl<T: Disk> Seed for T {
        type Path = PathBuf;
        type Arg = OsString;
        type Fault = Box<dyn std::error::Error>;
        // verus-boundary c44ec7681035149b2e5bbacfe6b94af84d3f33a8a295c06ceb89adeeab9ba372 Join a path using the native relative component.
        fn join(p: &Self::Path, s: &str) -> Self::Path {
            p.join(s)
        }
        // verus-boundary 2ca11e82fce6508823a726d083c2d8979b862a5dfcbed10eb0be34a7c9410356 Observe whether all native path components have the Normal variant.
        fn normal(s: &str) -> bool {
            Path::new(s)
                .components()
                .all(|part| matches!(part, Component::Normal(_)))
        }
        // verus-boundary 9a51fc73b541dfa9bbef332f28cd76efcc8ddd264e34e07368fca0a3b355654b Compare path components with Path::starts_with.
        fn under(s: &str, dir: &str) -> bool {
            Path::new(s).starts_with(dir)
        }
        // verus-boundary e26220fdba09f4d1dfb051df07828fe0d3994e8ebb500e2fcc7fb07fda8d2be9 Preserve the supplied error string.
        fn reason(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary a894cc2ddee2c69ba23a20c24360c8fe8f9990c51e40285cf6b984e4e108ec73 Interpolate the original invalid path diagnostic.
        fn bad_path(s: &str) -> Self::Fault {
            format!("invalid reader input path: {s}").into()
        }
        // verus-boundary 90d530ec87050fef4112a2ebb686ccf8a2e6b226b575b7b0c653cc1623dbb39d Format the original nonregular file diagnostic.
        fn not_file(p: &Self::Path) -> Self::Fault {
            format!("reader input must be a regular file: {}", p.display()).into()
        }
        // verus-boundary d4f939dd75fa291fd24df64af8f3abcc5f7295cf5fa117ed2100654e539cfba5 Compare Rust text without normalization.
        fn equal(a: &str, b: &str) -> bool {
            a == b
        }
        // verus-boundary b775f73a2f4df21971fb60beae8df38879c4e4f132c3c4251111f8f084264cd6 Use the original sha2 digest and lower hexadecimal formatter.
        fn sha(b: &[u8]) -> String {
            format!("{:x}", Sha256::digest(b))
        }
        // verus-boundary 0c8765bce517595535df71199e1b0ce17ddb8c53a3cc575584c5486d56b7a435 Forward a UTF-8 file read.
        fn text(&mut self, p: &Self::Path) -> Result<String, Self::Fault> {
            self.read_text_file(p)
        }
        // verus-boundary 0a058e2bff93c62a21c87984d03be4450da7cf80c0360e3b1c571a150dc85569 Forward a non-following native file-type observation.
        fn regular(&mut self, p: &Self::Path) -> Result<bool, Self::Fault> {
            Ok(self.plain(p)?)
        }
        // verus-boundary da4b69b58d2a743fd9509d153c979c9700d85af1cb0369609fa4bf267f29a8d2 Forward a file read without changing its bytes.
        fn bytes(&mut self, p: &Self::Path) -> Result<Vec<u8>, Self::Fault> {
            Ok(self.load(p)?)
        }
        // verus-boundary fcadc6221b34d977356f23b5a914c9fa24d3f834a0f334e458983b9737571729 Split once at the first two-space delimiter.
        fn split<'b>(s: &'b str) -> Option<(&'b str, &'b str)> {
            s.split_once("  ")
        }
    }
    impl<'a, T: Disk> Rows<'a> for T {
        type Iter = std::str::Lines<'a>;
        // verus-boundary 43767c68fd34ad8117a7a4454c06ff612119f9ebb9a145582453c92de4573798 Iterate Rust string lines in their original order.
        fn lines(s: &'a str) -> Self::Iter {
            s.lines()
        }
        // verus-boundary 79b20211d63a7c21d5eb8fc52df620a726ea6133cfeeb7c10b074fcc79688c0d Forward str::Lines::next without skipping rows.
        fn line(it: &mut Self::Iter) -> Option<&'a str> {
            it.next()
        }
    }
    impl<T: Disk> Build for T {
        type Status = std::process::ExitStatus;
        // verus-boundary e633c142b6abdc6288298f12f7052b6c41fb408b1e454b60ce76439584c93d29 Forward the canonical crate directory lookup.
        fn directory(&mut self) -> Result<Self::Path, Self::Fault> {
            self.manifest_dir()
        }
        // verus-boundary 7d4dc85956b52cbbb7120d792d08c8a0d0ec556692d2448ac3fa169e905a95d6 Forward the current directory lookup.
        fn cwd(&mut self) -> Result<Self::Path, Self::Fault> {
            self.current_dir()
        }
        // verus-boundary c394a31b3ca5d5c27ca6616520e41116d7c215bb74d68b331aacbcca94000309 Join the output argument without UTF-8 conversion.
        fn destination(cwd: &Self::Path, arg: &Self::Arg) -> Self::Path {
            cwd.join(arg)
        }
        // verus-boundary 4677ca308b804d5e236a71c6679c0eb1e56cc7161a577bd8b796c4dafb4a3c31 Join the relative name to the original native source argument.
        fn original(arg: &Self::Arg, name: &str) -> Self::Path {
            Path::new(arg).join(name)
        }
        // verus-boundary 56ee2c7a76a4c1a3d47f83728ee7de5d6fbf68b4aa69d10f31d475a0a822d764 Project the native parent directory.
        fn parent(file: &Self::Path) -> Option<Self::Path> {
            file.parent().map(Path::to_path_buf)
        }
        // verus-boundary c005570e373515071fcb830ba8f3b700fabb6b2e22719e37d5f01ff72b116405 Forward create_dir_all.
        fn mkdir(&mut self, p: &Self::Path) -> Result<(), Self::Fault> {
            self.create(p)
        }
        // verus-boundary 029d9383007a4f9a3c8d04c2afa809aa42ed66ed747bca1666b9cc8074e9328f Write the supplied bytes without adding a newline.
        fn write(&mut self, p: &Self::Path, b: &[u8]) -> Result<(), Self::Fault> {
            self.save(p, b)
        }
        // verus-boundary e48cec9ecaf7851c46791f7273981f41865bcdb318c5a75c3b8cc6b0a0a346c7 Build the original command in its supplied working directory and delegate status to the process boundary.
        fn patch(
            &mut self,
            dir: &Self::Path,
            program: &str,
            args: &[&str],
            file: &Self::Path,
        ) -> Result<Self::Status, Self::Fault> {
            self.status(Command::new(program).current_dir(dir).args(args).arg(file))
        }
        // verus-boundary 64fef21b7be616e7bd2e4d5325966c6d5d903b2029a80b22a5951348191a41f3 Observe ExitStatus::success.
        fn success(status: &Self::Status) -> bool {
            status.success()
        }
        // verus-boundary 1f6bc995b2779e51257aaf44fa97ca4a3c73277bb83a5d24199eff22d6a67352 Display the issuer and original patch status.
        fn bad_patch(issuer: &str, status: Self::Status) -> Self::Fault {
            format!("adaptation failed for issuer {issuer}: {status}").into()
        }
        // verus-boundary 86bcddd704638a3108399819379c1567641a17309ad9d964b819e819f4754a1e Display the issuer and mismatched input.
        fn changed(issuer: &str, name: &str) -> Self::Fault {
            format!("issuer {issuer} reader input differs from its pin: {name}").into()
        }
    }

    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io;
    use std::os::unix::process::CommandExt;
    use std::path::{Component, Path, PathBuf};
    use std::process::{Command, ExitCode};

    const INSPECTOR: &[&str] = &[
        "tools/lean-inspector",
        "tools/lean-inspector-reg",
        "tools/lean-inspector-interface",
    ];

    fn inputs(
        root: &Path,
        package: &Path,
        issuer: &str,
        installed: bool,
        explicit_issuer: bool,
    ) -> Result<BTreeMap<String, PathBuf>, Box<dyn std::error::Error>> {
        let mut inputs = BTreeMap::new();
        if installed {
            return Ok(inputs);
        }
        let git = Command::new("git")
            .current_dir(root)
            .args([
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
            ])
            .args(INSPECTOR)
            .output()?;
        if !git.status.success() {
            return Err(format!(
                "Git Inspector inventory failed: {}",
                String::from_utf8_lossy(&git.stderr)
            )
            .into());
        }
        let sources: BTreeSet<_> = git.stdout.split(|&byte| byte == 0).collect();
        // When the independent interface is configured, the issuer's own
        // interface inventory selects its manifest and config paths.
        let standalone_interface = issuer == CURRENT
            && root
                .join(".config/mise/conf.d/reg-interface.toml")
                .is_file();
        for row in fs::read_to_string(package.join("INPUTS.sha256"))?.lines() {
            let (digest, name) = row.split_once("  ").ok_or("invalid reader manifest row")?;
            let path = Path::new(name);
            if !path
                .components()
                .all(|part| matches!(part, Component::Normal(_)))
            {
                return Err(format!("invalid reader input path: {name}").into());
            }
            let inspector_member = INSPECTOR
                .iter()
                .any(|directory| path.starts_with(directory))
                && !(standalone_interface && path.starts_with(INSPECTOR[2]));
            if use_packaged_input(installed, inspector_member) {
                let host = root.join(path);
                if sources.contains(name.as_bytes()) && host.is_file() {
                    // The original Git query already lists this workspace input.
                    continue;
                }
                // The default reader owns extra inputs outside the Git inventory.
                // An explicit issuer can also use its matching installed copy.
                let file = if use_ignored_host_copy(explicit_issuer, host.is_file()) {
                    host
                } else {
                    package.join(path)
                };
                if !fs::symlink_metadata(&file)?.is_file() {
                    return Err(
                        format!("reader input must be a regular file: {}", file.display()).into(),
                    );
                }
                if format!("{:x}", Sha256::digest(fs::read(&file)?)) != digest {
                    return Err(
                        format!("Inspector file differs from reader manifest: {name}").into(),
                    );
                }
                inputs.insert(name.to_owned(), file);
            }
        }
        Ok(inputs)
    }

    // verus-boundary 3e0fa0364d6dcfaa11dc5e42a8d2691588f5696e0ef1e39e947aa1a8199828b8 Bind native operations to the verified packaging entry with the original arguments.
    pub fn package(args: &[OsString]) -> Result<()> {
        super::package(&mut Native, args)
    }
    pub fn run(args: &[OsString]) -> ExitCode {
        let [repo_option, root, targets_option, targets, options @ ..] = args else {
            return usage();
        };
        if repo_option != "--repository" || targets_option != "--targets-file" {
            return usage();
        }
        let mut issuer = None;
        let mut utility = None;
        let mut version = None;
        let mut options = options.chunks_exact(2);
        for pair in &mut options {
            match pair[0].to_str() {
                Some("--issuer") if issuer.is_none() => issuer = Some(pair[1].as_os_str()),
                Some("--utility-reader") if utility.is_none() => {
                    utility = Some(pair[1].as_os_str())
                }
                Some("--version") if version.is_none() => version = Some(pair[1].as_os_str()),
                _ => return usage(),
            }
        }
        if !options.remainder().is_empty() {
            return usage();
        }
        match restore(root, targets, issuer, utility, version) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("Lake seed restore: {error}");
                ExitCode::FAILURE
            }
        }
    }

    fn usage() -> ExitCode {
        eprintln!(
            "usage: trureturing-compiler-publication restore-lake-seed --repository PATH --targets-file FILE [--issuer SHA] [--utility-reader DLL] [--version RELEASE]"
        );
        ExitCode::from(2)
    }

    fn restore(
        root: &OsStr,
        targets: &OsStr,
        requested_issuer: Option<&OsStr>,
        utility: Option<&OsStr>,
        version: Option<&OsStr>,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let issuer = requested_issuer
            .unwrap_or_else(|| OsStr::new(CURRENT))
            .to_str()
            .filter(|sha| {
                sha.len() == 40
                    && sha
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })
            .ok_or("expected a full tools issuer SHA")?;
        let repository = Path::new(root).canonicalize()?;
        // An explicit issuer identifies the selected tools checkout. The default
        // uses this release's reader even when measuring a different historical tree.
        let installed =
            requested_issuer.is_some() && source_pin(&mut Native, &repository, issuer)?.is_some();
        let source = select_issuer(issuer == CURRENT, issuer == HISTORICAL, installed);
        let entry = Path::new("tools/scripts/worktree/lean_module_cache.py");
        let (entry, projected_inputs) = match source {
            Issuer::Unsupported => {
                return Err(
                    "unsupported Lake seed reader issuer without an installed archive".into(),
                );
            }
            Issuer::Installed => (repository.join(entry), BTreeMap::new()),
            Issuer::Current | Issuer::Historical => {
                let binary = env::current_exe()?.canonicalize()?;
                let package = binary
                    .parent()
                    .ok_or("missing binary directory")?
                    .join("../lib/lake-seed")
                    .join(issuer)
                    .canonicalize()?;
                let inputs = inputs(
                    &repository,
                    &package,
                    issuer,
                    installed,
                    requested_issuer.is_some(),
                )?;
                (package.join(entry), inputs)
            }
        };
        let mut command = Command::new("python3");
        command
            .args(["-I", "-B", "-c", "import pathlib, runpy, sys; sys.argv.pop(0); sys.path.insert(0, str(pathlib.Path(sys.argv[0]).parent)); runpy.run_path(sys.argv[0], run_name='__main__')"])
            .arg(entry)
            .arg("--repository")
            .arg(&repository)
            .args(["restore", "--lake-seed", "--targets-file"])
            .arg(targets)
            .env("COMPILER_CACHE_INSPECTOR_INPUTS", serde_json::to_string(&projected_inputs)?)
            .env_remove("COMPILER_CACHE_UTILITY_READER");
        if source != Issuer::Installed {
            command.env_remove("TRURETURING_COMPILER_CACHE_COMPONENT");
        }
        if let Some(version) = version {
            command.arg("--version").arg(version);
        }
        if let Some(utility) = utility {
            let utility = Path::new(utility).canonicalize()?;
            if !utility.is_file() {
                return Err("utility reader must be a regular file".into());
            }
            command.env("COMPILER_CACHE_UTILITY_READER", utility);
        }
        Err(command.exec().into())
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::process::ExitStatusExt;
        use std::process::ExitStatus;
        #[derive(Default)]
        struct Mock {
            manifests: BTreeMap<PathBuf, String>,
            files: BTreeMap<PathBuf, Vec<u8>>,
            actions: Vec<String>,
            stop: Option<usize>,
            status: i32,
        }
        impl Mock {
            fn log(&mut self, op: String) -> io::Result<()> {
                self.actions.push(op);
                if self.stop == Some(self.actions.len()) {
                    return Err(io::Error::other("injected"));
                }
                Ok(())
            }
            fn input() -> Self {
                let mut m = Self::default();
                for (stem, dir) in [("inputs", "one"), ("historical", "two")] {
                    let bytes = dir.as_bytes().to_vec();
                    m.manifests.insert(
                        format!("/manifest/lake-seed-{stem}.sha256").into(),
                        format!("{:x}  tools/bin\n", Sha256::digest(&bytes)),
                    );
                    m.files.insert(format!("{dir}/tools/bin").into(), bytes);
                }
                m
            }
            fn build(&mut self) -> Result<()> {
                super::super::package(self, &["one".into(), "two".into(), "out".into()])
            }
        }
        impl Disk for Mock {
            fn manifest_dir(&mut self) -> Result<PathBuf> {
                self.log("dir".into())?;
                Ok("/manifest".into())
            }
            fn current_dir(&mut self) -> Result<PathBuf> {
                self.log("cwd".into())?;
                Ok("/work".into())
            }
            fn create(&mut self, p: &Path) -> Result<()> {
                Ok(self.log(format!("mkdir {}", p.display()))?)
            }
            fn save(&mut self, p: &Path, b: &[u8]) -> Result<()> {
                self.log(format!("write {}", p.display()))?;
                self.files.insert(p.into(), b.into());
                Ok(())
            }
            fn read_text_file(&mut self, p: &Path) -> Result<String> {
                self.log(format!("text {}", p.display()))?;
                Ok(self.manifests[p].clone())
            }
            fn plain(&mut self, p: &Path) -> io::Result<bool> {
                self.log(format!("type {}", p.display()))?;
                Ok(self.files.contains_key(p))
            }
            fn load(&mut self, p: &Path) -> io::Result<Vec<u8>> {
                self.log(format!("read {}", p.display()))?;
                self.files
                    .get(p)
                    .cloned()
                    .ok_or_else(|| io::ErrorKind::NotFound.into())
            }
            fn status(&mut self, c: &mut Command) -> Result<ExitStatus> {
                assert_eq!(c.get_program(), "patch");
                let dir = c.get_current_dir().unwrap();
                let path = if dir.ends_with(CURRENT) {
                    "/manifest/lake-seed-inputs.patch"
                } else {
                    "/manifest/lake-seed-historical.patch"
                };
                assert!(
                    c.get_args()
                        .eq(["-p1", "-F", "0", "-i", path].map(OsStr::new))
                );
                self.log(format!("patch {}", dir.display()))?;
                Ok(ExitStatus::from_raw(self.status << 8))
            }
        }
        #[test]
        fn package_copies_bytes_and_patches_current_before_historical() {
            let mut m = Mock::input();
            m.build().unwrap();
            let root = Path::new("/work/out");
            assert_eq!(m.files[&root.join("current-issuer")], CURRENT.as_bytes());
            let mut expected = vec![
                "dir".to_string(),
                "cwd".into(),
                "mkdir /work/out".into(),
                "write /work/out/current-issuer".into(),
            ];
            for (issuer, stem, dir) in [
                (CURRENT, "inputs", "one"),
                (HISTORICAL, "historical", "two"),
            ] {
                let folder = root.join(issuer);
                assert_eq!(m.files[&folder.join("tools/bin")], dir.as_bytes());
                assert_eq!(
                    m.files[&folder.join("INPUTS.sha256")],
                    m.manifests[&PathBuf::from(format!("/manifest/lake-seed-{stem}.sha256"))]
                        .as_bytes()
                );
                expected.extend([
                    format!("text /manifest/lake-seed-{stem}.sha256"),
                    format!("type {dir}/tools/bin"),
                    format!("read {dir}/tools/bin"),
                    format!("mkdir /work/out/{issuer}/tools"),
                    format!("write /work/out/{issuer}/tools/bin"),
                    format!("write /work/out/{issuer}/INPUTS.sha256"),
                    format!("patch /work/out/{issuer}"),
                ]);
            }
            assert_eq!(m.actions, expected);
            for i in 1..=expected.len() {
                let mut fail = Mock::input();
                fail.stop = Some(i);
                assert_eq!(fail.build().unwrap_err().to_string(), "injected");
                assert_eq!(fail.actions, expected[..i]);
            }
        }
        #[test]
        fn package_rejects_arity_paths_file_type_and_digest_before_writing() {
            let mut m = Mock::input();
            for n in [0, 1, 2, 4] {
                assert_eq!(
                    super::super::package(&mut m, &vec![OsString::new(); n])
                        .unwrap_err()
                        .to_string(),
                    "expected current source, historical source, and package directory"
                );
            }
            assert!(m.actions.is_empty());
            for (row, msg) in [
                ("xx", "invalid reader manifest row"),
                ("xx  elsewhere", "invalid reader input path: elsewhere"),
                ("xx  tools/../x", "invalid reader input path: tools/../x"),
                (
                    "xx  tools/link",
                    "reader input must be a regular file: one/tools/link",
                ),
                (
                    "xx  tools/bin",
                    &format!("issuer {CURRENT} reader input differs from its pin: tools/bin"),
                ),
            ] {
                let mut m = Mock::input();
                m.manifests.insert(
                    "/manifest/lake-seed-inputs.sha256".into(),
                    format!("{row}\nbad\n"),
                );
                assert_eq!(m.build().unwrap_err().to_string(), msg);
                assert_eq!(m.files.len(), 3);
                assert!(!m.actions.iter().any(|a| a.starts_with("patch")));
            }
        }
        #[test]
        fn failed_current_patch_stops_before_historical_manifest() {
            let mut m = Mock::input();
            m.status = 7;
            assert_eq!(
                m.build().unwrap_err().to_string(),
                format!(
                    "adaptation failed for issuer {CURRENT}: {}",
                    ExitStatus::from_raw(7 << 8)
                )
            );
            assert_eq!(
                m.actions.last().unwrap(),
                &format!("patch /work/out/{CURRENT}")
            );
        }
        #[test]
        fn explicit_pin_only_treats_not_found_as_absent() {
            let path = PathBuf::from("root/Meta/tools-release.json");
            let mut m = Mock::default();
            let root = PathBuf::from("root");
            assert!(source_pin(&mut m, &root, CURRENT).unwrap().is_none());
            m.stop = Some(2);
            assert_eq!(
                source_pin(&mut m, &root, CURRENT)
                    .err()
                    .unwrap()
                    .to_string(),
                "injected"
            );
            m.files.insert(path, b"{".to_vec());
            assert!(
                source_pin(&mut m, &root, CURRENT)
                    .err()
                    .unwrap()
                    .to_string()
                    .contains("EOF")
            );
            assert_eq!(m.actions, vec!["read root/Meta/tools-release.json"; 3]);
        }
        #[test]
        fn issuer_mismatch_stops_before_stamp_and_matching_stamp_is_trimmed() {
            let mut m = Mock::default();
            let root = PathBuf::from("root");
            m.files.insert(
                root.join("Meta/tools-release.json"),
                serde_json::to_vec(&serde_json::json!({"source_sha":CURRENT,"sha256":"x"}))
                    .unwrap(),
            );
            assert_eq!(
                source_pin(&mut m, &root, HISTORICAL)
                    .err()
                    .unwrap()
                    .to_string(),
                format!("installed tools issuer {CURRENT} differs from requested {HISTORICAL}")
            );
            assert_eq!(m.actions.len(), 1);
            let stamp = root.join("tools/.release-sha256");
            m.manifests.insert(stamp.clone(), "x\n".into());
            m.stop = Some(3);
            assert_eq!(
                source_pin(&mut m, &root, CURRENT)
                    .err()
                    .unwrap()
                    .to_string(),
                "injected"
            );
            m.manifests.insert(stamp.clone(), "x-extra".into());
            assert_eq!(
                source_pin(&mut m, &root, CURRENT)
                    .err()
                    .unwrap()
                    .to_string(),
                "installed tools stamp differs from its issuer pin"
            );
            m.manifests.insert(stamp, " \nx\t".into());
            let p = source_pin(&mut m, &root, CURRENT).unwrap().unwrap();
            assert_eq!(
                (p.source_sha, p.sha256),
                (CURRENT.to_owned(), "x".to_owned())
            );
        }
    }
}
