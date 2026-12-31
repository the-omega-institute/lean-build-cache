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

const INSPECT: &str = "tools/lean-inspector";
const REGISTRY: &str = "tools/lean-inspector-reg";
const INTERFACE: &str = "tools/lean-inspector-interface";
const CONFIG: &str = ".config/mise/conf.d/reg-interface.toml";
struct Reply {
    ok: bool,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}
struct Location<'a, S: Seed> {
    root: &'a S::Path,
    package: &'a S::Path,
    standalone: bool,
    explicit: bool,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Inventory:Seed {
type Files;
fn git(&mut self,program:&str,dir:&Self::Path,args:&[&str])->(r:Result<Reply,Self::Fault>) ensures (*final(self),r)==old(self).inventory(program@,*dir,args.deep_view());
fn git_error(err:&[u8])->(r:Self::Fault) ensures r==Self::failed(err@);
fn exists(&mut self,p:&Self::Path)->(r:bool) ensures (*final(self),r)==old(self).inspected(*p);
fn empty_files()->(r:Self::Files) ensures Self::entries(&r)==Map::empty();
fn insert_file(m:&mut Self::Files,k:&str,p:Self::Path) ensures Self::entries(final(m))==Self::entries(old(m)).insert(k@,p);
fn bad_input(k:&str)->(r:Self::Fault) ensures r==Self::damaged(k@);
spec fn inventory(self,program:Text,dir:Self::Path,args:Seq<Text>)->(Self,Result<Reply,Self::Fault>);
spec fn failed(b:Seq<u8>)->Self::Fault;
spec fn inspected(self,p:Self::Path)->(Self,bool);
spec fn entries(m:&Self::Files)->Map<Text,Self::Path>;
spec fn damaged(k:Text)->Self::Fault;
}
}
#[cfg(not(verus_keep_ghost))]
trait Inventory: Seed {
    type Files;
    fn git(&mut self, program: &str, dir: &Self::Path, args: &[&str])
    -> Result<Reply, Self::Fault>;
    fn git_error(err: &[u8]) -> Self::Fault;
    fn exists(&mut self, p: &Self::Path) -> bool;
    fn empty_files() -> Self::Files;
    fn insert_file(m: &mut Self::Files, k: &str, p: Self::Path);
    fn bad_input(k: &str) -> Self::Fault;
}
#[cfg(verus_keep_ghost)]
verus! {
trait Names<'a> {
type Set;
fn names(out:&'a [u8])->(r:Self::Set) ensures Self::listed(&r)==Self::separated(out@);
fn contains(names:&Self::Set,name:&[u8])->(r:bool) ensures r==Self::listed(names).contains(name@);
spec fn listed(names:&Self::Set)->Set<Seq<u8>>;
spec fn separated(out:Seq<u8>)->Set<Seq<u8>>;
}
}
#[cfg(not(verus_keep_ghost))]
trait Names<'a> {
    type Set;
    fn names(out: &'a [u8]) -> Self::Set;
    fn contains(names: &Self::Set, name: &[u8]) -> bool;
}

#[cfg(verus_keep_ghost)]
verus! {
type Nameset=Set<Seq<u8>>;
type Files<S>=Map<Text,<S as Seed>::Path>;
type Projected<S>=(S,Result<Files<S>,<S as Seed>::Fault>);
spec fn inventory_args()->Seq<Text>{
    seq!["ls-files"@,"-z"@,"--cached"@,"--others"@,"--exclude-standard"@,"--"@,INSPECT@,REGISTRY@,INTERFACE@]
}
spec fn member<S:Seed>(name:Text,standalone:bool)->bool{
    (S::starts(name,INSPECT@) || S::starts(name,REGISTRY@) || S::starts(name,INTERFACE@))
        && !(standalone && S::starts(name,INTERFACE@))
}
spec fn choice<S:Inventory>(s:S,loc:&Location<S>,k:Text,listed:bool)->(S,Option<S::Path>){
    let host=S::joined(*loc.root,k);
    let (s,skip)=if listed{s.inspected(host)}else{(s,false)};
    if skip{(s,None)}else{
        let (s,exists)=s.inspected(host);
        (s,Some(if loc.explicit && exists{host}else{S::joined(*loc.package,k)}))
    }
}
spec fn projected_row<S:Inventory>(s:S,loc:&Location<S>,git:Nameset,row:&str,m:Files<S>)->Projected<S>{
    match parsed::<S>(row,false){
        Err(e)=>(s,Err(e)),Ok((d,n))=>if !member::<S>(n@,loc.standalone){(s,Ok(m))}else{
            let (s,p)=choice(s,loc,n@,git.contains(n.spec_bytes()));
            match p{None=>(s,Ok(m)),Some(file)=>{
                let (s,r)=checked(s,file);
                match r{Err(e)=>(s,Err(e)),Ok(b)=>if S::digest(b@)==d@{(s,Ok(m.insert(n@,file)))}else{(s,Err(S::damaged(n@)))}}
            }}
        }
    }
}
spec fn projected<S:Inventory>(s:S,loc:&Location<S>,git:Nameset,rows:Seq<&str>,m:Files<S>)->Projected<S>
    decreases rows.len()
{
    if rows.len()==0{(s,Ok(m))}else{
        let (s,r)=projected_row(s,loc,git,rows[0],m);
        match r{Err(e)=>(s,Err(e)),Ok(next)=>projected(s,loc,git,rows.drop_first(),next)}
    }
}
spec fn project_result<S:Inventory+for<'a> Rows<'a>+for<'b> Names<'b>>(s:S,root:&S::Path,package:&S::Path,issuer:Text,installed:bool,explicit:bool)->Projected<S>{
    if installed{(s,Ok(Map::empty()))}else{
        let (s,r)=s.inventory("git"@,*root,inventory_args());
        match r{Err(e)=>(s,Err(e)),Ok(reply)=>if !reply.ok{(s,Err(S::failed(reply.stderr@)))}else{
            let (s,standalone)=if issuer==CURRENT@{s.inspected(S::joined(*root,CONFIG@))}else{(s,false)};
            let (s,r)=s.read_text(S::joined(*package,COPY@));
            match r{Err(e)=>(s,Err(e)),Ok(text)=>projected(s,&Location{root,package,standalone,explicit},S::separated(reply.stdout@),S::rows(text@),Map::empty())}
        }}
    }
}
spec fn projection<S:Inventory>(s:S,r:Result<S::Files,S::Fault>)->Projected<S>{
    (s,match r{Err(e)=>Err(e),Ok(m)=>Ok(S::entries(&m))})
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==member::<S>(name@,standalone)))]
fn inspector<S: Seed>(name: &str, standalone: bool) -> bool {
    (S::under(name, INSPECT) || S::under(name, REGISTRY) || S::under(name, INTERFACE))
        && !(standalone && S::under(name, INTERFACE))
}
// A listed file can disappear between the two native observations.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==choice(*old(s),loc,name@,listed)))]
fn input_file<S: Inventory>(
    s: &mut S,
    loc: &Location<S>,
    name: &str,
    listed: bool,
) -> Option<S::Path> {
    let host = S::join(loc.root, name);
    if listed && s.exists(&host) {
        return None;
    }
    if use_ignored_host_copy(loc.explicit, s.exists(&host)) {
        Some(host)
    } else {
        Some(S::join(loc.package, name))
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    projected_row(*old(s),loc,S::listed(git),line,S::entries(old(m)))==
        (*final(s),match r{Err(e)=>Err(e),Ok(())=>Ok(S::entries(final(m)))}),
))]
fn inspect_row<'a, S: Inventory + Names<'a>>(
    s: &mut S,
    loc: &Location<S>,
    git: &S::Set,
    line: &str,
    m: &mut S::Files,
) -> Result<(), S::Fault> {
    let (d, name) = parse_row::<S>(line, false)?;
    if use_packaged_input(false, inspector::<S>(name, loc.standalone)) {
        let Some(file) = input_file(s, loc, name, S::contains(git, name.as_bytes())) else {
            return Ok(());
        };
        let bytes = checked_bytes(s, &file)?;
        if !S::equal(S::sha(&bytes).as_str(), d) {
            return Err(S::bad_input(name));
        }
        S::insert_file(m, name, file);
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    projection(*final(s),r)==projected(*old(s),loc,S::listed(git),S::rows(text@),S::entries(&files)),
))]
fn inspect_rows<'a, 'b, S: Inventory + Names<'a> + Rows<'b>>(
    s: &mut S,
    loc: &Location<S>,
    git: &S::Set,
    text: &'b str,
    files: S::Files,
) -> Result<S::Files, S::Fault> {
    let mut it = S::lines(text);
    let mut m = files;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant projected(*s,loc,S::listed(git),S::left(&it),S::entries(&m))
            ==projected(*old(s),loc,S::listed(git),S::rows(text@),S::entries(&files)),
        decreases S::left(&it).len(),
    ))]
    loop {
        let Some(row) = S::line(&mut it) else {
            return Ok(m);
        };
        inspect_row(s, loc, git, row, &mut m)?;
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    projection(*final(s),r)==project_result(*old(s),root,package,issuer@,installed,explicit),
))]
fn inputs<S: Inventory + for<'a> Rows<'a> + for<'b> Names<'b>>(
    s: &mut S,
    root: &S::Path,
    package: &S::Path,
    issuer: &str,
    installed: bool,
    explicit: bool,
) -> Result<S::Files, S::Fault> {
    let files = S::empty_files();
    if installed {
        return Ok(files);
    }
    let args: &[&str] = &[
        "ls-files",
        "-z",
        "--cached",
        "--others",
        "--exclude-standard",
        "--",
        INSPECT,
        REGISTRY,
        INTERFACE,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(args.deep_view(),inventory_args());}
    let git = s.git("git", root, args)?;
    if !git.ok {
        return Err(S::git_error(&git.stderr));
    }
    let sources = S::names(&git.stdout);
    let standalone = S::equal(issuer, CURRENT) && s.exists(&S::join(root, CONFIG));
    let manifest = s.text(&S::join(package, COPY))?;
    inspect_rows(
        s,
        &Location {
            root,
            package,
            standalone,
            explicit,
        },
        &sources,
        manifest.as_str(),
        files,
    )
}

const READER: &str = "import pathlib, runpy, sys; sys.argv.pop(0); sys.path.insert(0, str(pathlib.Path(sys.argv[0]).parent)); runpy.run_path(sys.argv[0], run_name='__main__')";
const ENTRY: &str = "tools/scripts/worktree/lean_module_cache.py";
const PACKAGES: &str = "../lib/lake-seed";
const BAD_ISSUER: &str = "expected a full tools issuer SHA";
const NO_READER: &str = "unsupported Lake seed reader issuer without an installed archive";
const NO_BINARY: &str = "missing binary directory";
const NOT_UTILITY: &str = "utility reader must be a regular file";
const ENV_INPUTS: &str = "COMPILER_CACHE_INSPECTOR_INPUTS";
const ENV_HELPER: &str = "COMPILER_CACHE_UTILITY_READER";
const ENV_COMPONENT: &str = "TRURETURING_COMPILER_CACHE_COMPONENT";
#[cfg(verus_keep_ghost)]
verus! {
trait Launch:Build+Inventory+Installed {
type Cmd;
fn argument(arg:&Self::Arg)->(r:Option<&str>) ensures r==Self::utf(arg);
fn canonical(&mut self,arg:&Self::Arg)->(r:Result<Self::Path,Self::Fault>) ensures (*final(self),r)==old(self).absolute(*arg);
fn binary(&mut self)->(r:Result<Self::Path,Self::Fault>) ensures (*final(self),r)==old(self).executable();
fn resolve_dir(&mut self,p:&Self::Path)->(r:Result<Self::Path,Self::Fault>) ensures (*final(self),r)==old(self).resolved(*p);
fn json(m:&Self::Files)->(r:Result<String,Self::Fault>) ensures r==Self::serialized(Self::entries(m));
fn command(program:&str,flags:&[&str],entry:&Self::Path,option:&str,repo:&Self::Path,action:&[&str],targets:&Self::Arg)->(r:Self::Cmd) ensures r==Self::built(program@,flags.deep_view(),*entry,option@,*repo,action.deep_view(),*targets);
fn variable(c:&mut Self::Cmd,name:&str,value:String) ensures *final(c)==Self::assigned(*old(c),name@,value@);
fn remove(c:&mut Self::Cmd,name:&str) ensures *final(c)==Self::removed(*old(c),name@);
fn version(c:&mut Self::Cmd,name:&str,value:&Self::Arg) ensures *final(c)==Self::appended(*old(c),name@,*value);
fn utility(c:&mut Self::Cmd,name:&str,value:Self::Path) ensures *final(c)==Self::utility_path(*old(c),name@,value);
fn execute(&mut self,c:Self::Cmd)->(r:Self::Fault) ensures (*final(self),r)==old(self).executed(c);
spec fn utf(arg:&Self::Arg)->Option<&str>;
spec fn absolute(self,arg:Self::Arg)->(Self,Result<Self::Path,Self::Fault>);
spec fn resolved(self,p:Self::Path)->(Self,Result<Self::Path,Self::Fault>);
spec fn executable(self)->(Self,Result<Self::Path,Self::Fault>);
spec fn serialized(m:Files<Self>)->Result<String,Self::Fault>;
spec fn built(program:Text,flags:Seq<Text>,entry:Self::Path,option:Text,repo:Self::Path,action:Seq<Text>,targets:Self::Arg)->Self::Cmd;
spec fn assigned(c:Self::Cmd,name:Text,v:Text)->Self::Cmd;
spec fn removed(c:Self::Cmd,name:Text)->Self::Cmd;
spec fn appended(c:Self::Cmd,name:Text,v:Self::Arg)->Self::Cmd;
spec fn utility_path(c:Self::Cmd,name:Text,p:Self::Path)->Self::Cmd;
spec fn executed(self,c:Self::Cmd)->(Self,Self::Fault);
}
}
#[cfg(not(verus_keep_ghost))]
trait Launch: Build + Inventory + Installed {
    type Cmd;
    fn argument(arg: &Self::Arg) -> Option<&str>;
    fn canonical(&mut self, arg: &Self::Arg) -> Result<Self::Path, Self::Fault>;
    fn binary(&mut self) -> Result<Self::Path, Self::Fault>;
    fn resolve_dir(&mut self, p: &Self::Path) -> Result<Self::Path, Self::Fault>;
    fn json(m: &Self::Files) -> Result<String, Self::Fault>;
    fn command(
        program: &str,
        flags: &[&str],
        entry: &Self::Path,
        option: &str,
        repo: &Self::Path,
        action: &[&str],
        targets: &Self::Arg,
    ) -> Self::Cmd;
    fn variable(c: &mut Self::Cmd, name: &str, value: String);
    fn remove(c: &mut Self::Cmd, name: &str);
    fn version(c: &mut Self::Cmd, name: &str, value: &Self::Arg);
    fn utility(c: &mut Self::Cmd, name: &str, value: Self::Path);
    fn execute(&mut self, c: Self::Cmd) -> Self::Fault;
}

struct Reader<S: Launch> {
    entry: S::Path,
    files: S::Files,
    packaged: bool,
}
#[cfg(verus_keep_ghost)]
verus! {
type Plan<S>=(<S as Seed>::Path,Files<S>,bool);
type Choice<S>=(S,Result<Plan<S>,<S as Seed>::Fault>);
spec fn valid_issuer(t:&str)->bool{
    t.spec_bytes().len()==40 && forall|i:int|0<=i<40 ==> (48<=#[trigger] t.spec_bytes()[i]<=57 || 97<=t.spec_bytes()[i]<=102)
}
spec fn requested<S:Launch>(arg:Option<&S::Arg>)->Result<&str,S::Fault>{
    match (match arg{None=>Some(CURRENT),Some(a)=>S::utf(a)}){
        Some(t) if valid_issuer(t)=>Ok(t),_=>Err(S::message(BAD_ISSUER@)),
    }
}
spec fn planned<S:Launch>(s:S,r:Result<Reader<S>,S::Fault>)->Choice<S>{
    (s,match r{Err(e)=>Err(e),Ok(reader)=>Ok((reader.entry,S::entries(&reader.files),reader.packaged))})
}
spec fn reader_package<S:Launch>(s:S,issuer:Text)->(S,Result<S::Path,S::Fault>){
    let (s,r)=s.executable();
    match r{Err(e)=>(s,Err(e)),Ok(bin)=>match S::folder(bin){
        None=>(s,Err(S::message(NO_BINARY@))),Some(p)=>s.resolved(S::joined(S::joined(p,PACKAGES@),issuer)),
    }}
}
spec fn chosen<S:Launch+for<'a> Rows<'a>+for<'b> Names<'b>>(s:S,root:&S::Path,issuer:Text,explicit:bool)->Choice<S>{
    let (s,r)=if explicit{pin_result(s,*root,issuer)}else{(s,Ok(None))};
    match r{
        Err(e)=>(s,Err(e)),
        Ok(pin)=>if issuer==CURRENT@ || issuer==HISTORICAL@{
            let (s,r)=reader_package(s,issuer);
            match r{Err(e)=>(s,Err(e)),Ok(pkg)=>{
                let (s,r)=project_result(s,root,&pkg,issuer,pin.is_some(),explicit);
                match r{Err(e)=>(s,Err(e)),Ok(m)=>(s,Ok((S::joined(pkg,ENTRY@),m,true)))}
            }}
        }else if pin.is_some(){(s,Ok((S::joined(*root,ENTRY@),Map::empty(),false)))}
        else{(s,Err(S::message(NO_READER@)))}
    }
}
spec fn flags()->Seq<Text>{seq!["-I"@,"-B"@,"-c"@,READER@]}
spec fn action()->Seq<Text>{seq!["restore"@,"--lake-seed"@,"--targets-file"@]}
spec fn configured<S:Launch>(reader:Plan<S>,root:S::Path,targets:S::Arg,version:Option<&S::Arg>)->Result<S::Cmd,S::Fault>{
    let c=S::built("python3"@,flags(),reader.0,"--repository"@,root,action(),targets);
    match S::serialized(reader.1){
        Err(e)=>Err(e),
        Ok(json)=>{
            let c=S::removed(S::assigned(c,ENV_INPUTS@,json@),ENV_HELPER@);
            let c=if reader.2{S::removed(c,ENV_COMPONENT@)}else{c};
            Ok(match version{Some(v)=>S::appended(c,"--version"@,*v),None=>c})
        }
    }
}
spec fn launched<S:Launch>(s:S,c:S::Cmd,utility:Option<&S::Arg>)->Done<S>{
    let (s,r)=match utility{
        None=>(s,Ok(c)),Some(u)=>{
            let (s,r)=s.absolute(*u);
            match r{
                Err(e)=>(s,Err(e)),Ok(p)=>{
                    let (s,regular)=s.inspected(p);
                    if regular{(s,Ok(S::utility_path(c,ENV_HELPER@,p)))}else{(s,Err(S::message(NOT_UTILITY@)))}
                }
            }
        }
    };
    match r{Err(e)=>(s,Err(e)),Ok(cmd)=>{let (s,e)=s.executed(cmd);(s,Err(e))}}
}
spec fn restored<S:Launch+for<'a> Rows<'a>+for<'b> Names<'b>>(s:S,root:&S::Arg,targets:&S::Arg,req:Option<&S::Arg>,u:Option<&S::Arg>,v:Option<&S::Arg>)->Done<S>{
    match requested::<S>(req){
        Err(e)=>(s,Err(e)),Ok(issuer)=>{
            let (s,r)=s.absolute(*root);
            match r{Err(e)=>(s,Err(e)),Ok(repo)=>{
                let (s,r)=chosen(s,&repo,issuer@,req.is_some());
                match r{Err(e)=>(s,Err(e)),Ok(reader)=>match configured::<S>(reader,repo,*targets,v){
                    Err(e)=>(s,Err(e)),Ok(c)=>launched(s,c,u),
                }}
            }}
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==requested::<S>(arg)))]
fn issuer<S: Launch>(arg: Option<&S::Arg>) -> Result<&str, S::Fault> {
    let raw = match arg {
        Some(v) => S::argument(v),
        None => Some(CURRENT),
    };
    if let Some(t) = raw {
        if crate::publication_policy::commit_id(t.as_bytes()) {
            return Ok(t);
        }
    }
    Err(S::reason(BAD_ISSUER))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==reader_package(*old(s),issuer@)))]
fn packaged_directory<S: Launch>(s: &mut S, issuer: &str) -> Result<S::Path, S::Fault> {
    let binary = s.binary()?;
    let Some(dir) = S::parent(&binary) else {
        return Err(S::reason(NO_BINARY));
    };
    s.resolve_dir(&S::join(&S::join(&dir, PACKAGES), issuer))
}
// A pinned built-in reader keeps the packaged entry but needs no projected files.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures planned(*final(s),r)==chosen(*old(s),root,issuer@,explicit)))]
fn reader<S: Launch + for<'a> Rows<'a> + for<'b> Names<'b>>(
    s: &mut S,
    root: &S::Path,
    issuer: &str,
    explicit: bool,
) -> Result<Reader<S>, S::Fault> {
    let installed = explicit && source_pin(s, root, issuer)?.is_some();
    match select_issuer(
        S::equal(issuer, CURRENT),
        S::equal(issuer, HISTORICAL),
        installed,
    ) {
        Issuer::Unsupported => Err(S::reason(NO_READER)),
        Issuer::Installed => Ok(Reader {
            entry: S::join(root, ENTRY),
            files: S::empty_files(),
            packaged: false,
        }),
        Issuer::Current | Issuer::Historical => {
            let package = packaged_directory(s, issuer)?;
            let files = inputs(s, root, &package, issuer, installed, explicit)?;
            Ok(Reader {
                entry: S::join(&package, ENTRY),
                files,
                packaged: true,
            })
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    r==configured::<S>((reader.entry,S::entries(&reader.files),reader.packaged),*repo,*targets,version),
))]
fn configure<S: Launch>(
    reader: Reader<S>,
    repo: &S::Path,
    targets: &S::Arg,
    version: Option<&S::Arg>,
) -> Result<S::Cmd, S::Fault> {
    let args: &[&str] = &["-I", "-B", "-c", READER];
    let options: &[&str] = &["restore", "--lake-seed", "--targets-file"];
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(args.deep_view(),flags());vstd::assert_seqs_equal!(options.deep_view(),action());}
    let mut c = S::command(
        "python3",
        args,
        &reader.entry,
        "--repository",
        repo,
        options,
        targets,
    );
    S::variable(&mut c, ENV_INPUTS, S::json(&reader.files)?);
    S::remove(&mut c, ENV_HELPER);
    if reader.packaged {
        S::remove(&mut c, ENV_COMPONENT);
    }
    if let Some(v) = version {
        S::version(&mut c, "--version", v);
    }
    Ok(c)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==launched(*old(s),command,utility)))]
fn launch<S: Launch>(s: &mut S, command: S::Cmd, utility: Option<&S::Arg>) -> Result<(), S::Fault> {
    let mut c = command;
    if let Some(u) = utility {
        let file = s.canonical(u)?;
        if !s.exists(&file) {
            return Err(S::reason(NOT_UTILITY));
        }
        S::utility(&mut c, ENV_HELPER, file);
    }
    Err(s.execute(c))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==restored(*old(s),root,targets,requested_issuer,utility,version),
))]
fn restore<S: Launch + for<'a> Rows<'a> + for<'b> Names<'b>>(
    s: &mut S,
    root: &S::Arg,
    targets: &S::Arg,
    requested_issuer: Option<&S::Arg>,
    utility: Option<&S::Arg>,
    version: Option<&S::Arg>,
) -> Result<(), S::Fault> {
    let id = issuer::<S>(requested_issuer)?;
    let repo = s.canonical(root)?;
    let choice = reader(s, &repo, id, requested_issuer.is_some())?;
    let command = configure(choice, &repo, targets, version)?;
    launch(s, command, utility)
}

const USAGE: &str = "usage: trureturing-compiler-publication restore-lake-seed --repository PATH --targets-file FILE [--issuer SHA] [--utility-reader DLL] [--version RELEASE]";
const DIAGNOSTIC: &str = "Lake seed restore: ";
const REPO_OPT: &str = "--repository";
const TARGET_OPT: &str = "--targets-file";
const ISSUER_OPT: &str = "--issuer";
const UTILITY_OPT: &str = "--utility-reader";
const VERSION_OPT: &str = "--version";
type Options<'a, A> = (Option<&'a A>, Option<&'a A>, Option<&'a A>);
#[cfg(verus_keep_ghost)]
verus! {
trait Console:Launch{
    spec fn help(self,msg:Text)->Self;
    spec fn report(self,prefix:Text,e:Self::Fault)->Self;
    fn hint(&mut self,msg:&str) ensures *final(self)==old(self).help(msg@);
    fn diagnostic(&mut self,prefix:&str,e:Self::Fault) ensures *final(self)==old(self).report(prefix@,e);
}
spec fn named<S:Launch>(arg:&S::Arg,opt:Text)->bool{
    match S::utf(arg){Some(t)=>t@==opt,None=>false}
}
spec fn parsed_options<'a,S:Launch>(args:Seq<S::Arg>,i:int,opts:Options<'a,S::Arg>)->Option<Options<'a,S::Arg>>
    decreases args.len()-i
{
    if i>=args.len(){Some(opts)}else if i+1>=args.len(){None}else{
        let (a,b,c)=opts;
        let value=Some(&args[i+1]);
        if named::<S>(&args[i],ISSUER_OPT@) && a.is_none(){parsed_options::<S>(args,i+2,(value,b,c))}
        else if named::<S>(&args[i],UTILITY_OPT@) && b.is_none(){parsed_options::<S>(args,i+2,(a,value,c))}
        else if named::<S>(&args[i],VERSION_OPT@) && c.is_none(){parsed_options::<S>(args,i+2,(a,b,value))}
        else{None}
    }
}
spec fn invocation<S:Console+for<'a> Rows<'a>+for<'b> Names<'b>>(s:S,args:Seq<S::Arg>)->(S,u8){
    if args.len()<4 || !named::<S>(&args[0],REPO_OPT@) || !named::<S>(&args[2],TARGET_OPT@){(s.help(USAGE@),2u8)}else{
        match parsed_options::<S>(args,4,(None,None,None)){
            None=>(s.help(USAGE@),2u8),
            Some((issuer,utility,version))=>{
                let (s,r)=restored(s,&args[1],&args[3],issuer,utility,version);
                match r{Ok(())=>(s,0u8),Err(e)=>(s.report(DIAGNOSTIC@,e),1u8)}
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Console: Launch {
    fn hint(&mut self, msg: &str);
    fn diagnostic(&mut self, prefix: &str, e: Self::Fault);
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==named::<S>(arg,opt@)))]
fn is_option<S: Launch>(arg: &S::Arg, opt: &str) -> bool {
    match S::argument(arg) {
        Some(v) => S::equal(v, opt),
        None => false,
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>requires args.len()>=4,ensures r==parsed_options::<S>(args@,4,(None,None,None))))]
fn options<S: Launch>(args: &[S::Arg]) -> Option<Options<'_, S::Arg>> {
    let mut i = 4;
    let mut issuer = None;
    let mut utility = None;
    let mut version = None;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 4<=i<=args.len(),
            parsed_options::<S>(args@,i as int,(issuer,utility,version))==parsed_options::<S>(args@,4,(None,None,None)),
        decreases args.len()-i,
    ))]
    while i < args.len() {
        if args.len() - i < 2 {
            return None;
        }
        let value = Some(&args[i + 1]);
        if is_option::<S>(&args[i], ISSUER_OPT) && issuer.is_none() {
            issuer = value;
        } else if is_option::<S>(&args[i], UTILITY_OPT) && utility.is_none() {
            utility = value;
        } else if is_option::<S>(&args[i], VERSION_OPT) && version.is_none() {
            version = value;
        } else {
            return None;
        }
        i += 2;
    }
    Some((issuer, utility, version))
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures *final(s)==old(s).help(USAGE@),code==2))]
fn usage<S: Console>(s: &mut S) -> u8 {
    s.hint(USAGE);
    2
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures (*final(s),code)==invocation(*old(s),args@)))]
fn run<S: Console + for<'a> Rows<'a> + for<'b> Names<'b>>(s: &mut S, args: &[S::Arg]) -> u8 {
    if args.len() < 4
        || !is_option::<S>(&args[0], REPO_OPT)
        || !is_option::<S>(&args[2], TARGET_OPT)
    {
        return usage(s);
    }
    let Some((issuer, utility, version)) = options::<S>(args) else {
        return usage(s);
    };
    match restore(s, &args[1], &args[3], issuer, utility, version) {
        Ok(()) => 0,
        Err(e) => {
            s.diagnostic(DIAGNOSTIC, e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {

    impl<T: Disk> Launch for T {
        type Cmd = Command;
        // verus-boundary a65a6f4cdbfb36d91344b8c408068a1e6cc023263578bb74284531a6c0d971a5 Borrow native argument text only when valid UTF-8.
        fn argument(arg: &Self::Arg) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary 1baa6369e74d5e1d53a1f0ed2d919cf879e6f1a256ee9cc994f2b390ef3d8816 Canonicalize the original native argument.
        fn canonical(&mut self, arg: &Self::Arg) -> Result<Self::Path, Self::Fault> {
            self.resolve(Path::new(arg))
        }
        // verus-boundary f8d19d28e99110d18f7bf21619986c9eed466b316346457fcacd53fe9d557827 Read and canonicalize the native current executable.
        fn binary(&mut self) -> Result<Self::Path, Self::Fault> {
            let p = self.executable_file()?;
            self.resolve(&p)
        }
        // verus-boundary 5aaccb7e0eac7d3688396fd58757222fbfac6fd02b2ae6c7510d0e628f7d5527 Canonicalize the joined reader package location.
        fn resolve_dir(&mut self, p: &Self::Path) -> Result<Self::Path, Self::Fault> {
            self.resolve(p)
        }
        // verus-boundary 6766ca6adbf449700279cb4ea366baf5dc4694c423bf34fb35dd91a516061cf0 Serialize the BTreeMap of selected paths with serde_json and preserve failures.
        fn json(m: &Self::Files) -> Result<String, Self::Fault> {
            Ok(serde_json::to_string(m)?)
        }
        // verus-boundary c87534144189403a5324caeb71018366d2c8510960d84cecdb9b7b26b7a7951b Bind the supplied process name and append arguments in native order without interpreting the reader.
        fn command(
            program: &str,
            flags: &[&str],
            entry: &Self::Path,
            option: &str,
            repo: &Self::Path,
            action: &[&str],
            targets: &Self::Arg,
        ) -> Self::Cmd {
            let mut c = Command::new(program);
            c.args(flags)
                .arg(entry)
                .arg(option)
                .arg(repo)
                .args(action)
                .arg(targets);
            c
        }
        // verus-boundary 6f31eb37ab9489def0c20e99048b377c0449db6d83f395a003e3efe2857729ce Set the supplied command environment entry.
        fn variable(c: &mut Self::Cmd, name: &str, value: String) {
            c.env(name, value);
        }
        // verus-boundary 95de87d4b34a8ef06cdf5e7d3d3ff76aa2345ab2b2ca70c73190eff27d1b5f6c Remove the supplied command environment entry.
        fn remove(c: &mut Self::Cmd, name: &str) {
            c.env_remove(name);
        }
        // verus-boundary f019d3c117d056c52632348c62c86eea82099c9e1f53fdf30d3640a47d41f0ed Append a native argument pair without UTF-8 conversion.
        fn version(c: &mut Self::Cmd, name: &str, value: &Self::Arg) {
            c.arg(name).arg(value);
        }
        // verus-boundary 0cf1637c96e41f81b7bdf79733a9409f610dcf554d23b94073934a85609603ee Set the utility path in the supplied command environment.
        fn utility(c: &mut Self::Cmd, name: &str, value: Self::Path) {
            c.env(name, value);
        }
        // verus-boundary 3337dc7949d0f8c4c7efdc0e36217d025ff375e4b698077b5c8af81d8baf9f18 Forward exec and preserve the returned I/O error. Success replaces the process.
        fn execute(&mut self, c: Self::Cmd) -> Self::Fault {
            self.replace(c).into()
        }
    }

    impl<T: Disk> Inventory for T {
        type Files = BTreeMap<String, PathBuf>;
        // verus-boundary 764385777bbc7ca01788246e3f9bdfb2685d02fd5ebef10603c54be330b6ecca Capture process status and both streams for the supplied inventory command.
        fn git(
            &mut self,
            program: &str,
            dir: &Self::Path,
            args: &[&str],
        ) -> Result<Reply, Self::Fault> {
            let o = self.output_of(Command::new(program).current_dir(dir).args(args))?;
            Ok(Reply {
                ok: o.status.success(),
                stdout: o.stdout,
                stderr: o.stderr,
            })
        }
        // verus-boundary 3a197f2fcaeed8ab35fb6c2c2fc91a78e9f310c6b129c18ae15a9b32129bb7a1 Decode native stderr with the original lossy conversion.
        fn git_error(err: &[u8]) -> Self::Fault {
            format!(
                "Git Inspector inventory failed: {}",
                String::from_utf8_lossy(err)
            )
            .into()
        }
        // verus-boundary cfd49cad7d190dba72cf2fd4d78b28b40d6d7a420e9af073efbae9a69bad28ca Observe Path::is_file, including symlink following and error semantics.
        fn exists(&mut self, p: &Self::Path) -> bool {
            self.is_file(p)
        }
        // verus-boundary 68719371b311e25d7efd3c9b9de4076758206d3f3b56f7e7f26899d8d6dad574 Start with an empty native path map.
        fn empty_files() -> Self::Files {
            BTreeMap::new()
        }
        // verus-boundary 02cb7cdaf8eca8ac88391e529a5839a639cacf2b5a50d5c0f372d316040f7424 Replace the native path for the supplied manifest name.
        fn insert_file(m: &mut Self::Files, k: &str, p: Self::Path) {
            m.insert(k.to_owned(), p);
        }
        // verus-boundary cb36be43e1af65474b03372a8e3335a37a711c3150d9090c8f0c3627f3b007f0 Format the original Inspector digest failure.
        fn bad_input(k: &str) -> Self::Fault {
            format!("Inspector file differs from reader manifest: {k}").into()
        }
    }
    impl<'a, T: Disk> Names<'a> for T {
        type Set = BTreeSet<&'a [u8]>;
        // verus-boundary 7fc6f61d175df4a0084e9b3e02ca93f4ffd7f795dd3fd991716a25f0fb41311e Collect NUL-separated Git stdout into the original borrowed set without UTF-8 conversion.
        fn names(out: &'a [u8]) -> Self::Set {
            out.split(|&b| b == 0).collect()
        }
        // verus-boundary 5fda406758dad3b9ae04c0b358f52bbfcc1e14eca98828acda347845498ca0c4 Observe exact byte membership without path normalization.
        fn contains(names: &Self::Set, name: &[u8]) -> bool {
            names.contains(name)
        }
    }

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
        fn resolve(&mut self, p: &Path) -> Result<PathBuf>;
        fn executable_file(&mut self) -> Result<PathBuf>;
        fn replace(&mut self, c: Command) -> io::Error;
        fn is_file(&mut self, p: &Path) -> bool;
        fn output_of(&mut self, c: &mut Command) -> io::Result<std::process::Output>;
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
        // verus-boundary e24c7c181989e50cdf836d6204ed03f6c8aef54f9aaca0c745f2a918fa272f21 Canonicalize the given native path.
        fn resolve(&mut self, p: &Path) -> Result<PathBuf> {
            Ok(p.canonicalize()?)
        }
        // verus-boundary 6b816b261736e14fd6d21689227ec954c414b0a66ee4a86d717e08f0ba8d8697 Read the original executable file path.
        fn executable_file(&mut self) -> Result<PathBuf> {
            Ok(env::current_exe()?)
        }
        // verus-boundary 226f5c19e313253679a9ce446924a76105d02d1ac1b516366fd4e954b63cf430 Replace this process and return the native error only on failure.
        fn replace(&mut self, mut c: Command) -> io::Error {
            c.exec()
        }
        // verus-boundary eea6d3b00322fc549104462ce6e3b88abf08ce15bb3ee8da7aa647acddbad36b Observe the native following file test on the supplied path.
        fn is_file(&mut self, p: &Path) -> bool {
            p.is_file()
        }
        // verus-boundary 11750b45e51c0a0606b293a3bbb672fadcd78018e5c914abd3f8805481917309 Capture the command output with stdin closed by std::process.
        fn output_of(&mut self, c: &mut Command) -> io::Result<std::process::Output> {
            c.output()
        }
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
    #[cfg(test)]
    use std::ffi::OsStr;
    use std::ffi::OsString;
    use std::fs;
    use std::io;
    use std::os::unix::process::CommandExt;
    use std::path::{Component, Path, PathBuf};
    use std::process::{Command, ExitCode};

    // verus-boundary 3e0fa0364d6dcfaa11dc5e42a8d2691588f5696e0ef1e39e947aa1a8199828b8 Bind native operations to the verified packaging entry with the original arguments.
    pub fn package(args: &[OsString]) -> Result<()> {
        super::package(&mut Native, args)
    }
    impl Console for Native {
        // verus-boundary b5584509a5333a294e70f7ba47529e59efac8530b5f9a45694842884f347917f Write the original usage string and newline to stderr.
        fn hint(&mut self, msg: &str) {
            eprintln!("{msg}");
        }
        // verus-boundary ee7672f7b8fd501f0d476b3c7d1f07d961d4dcd153959ebd766cbc928ee342e9 Display the supplied prefix and first native error on stderr.
        fn diagnostic(&mut self, prefix: &str, e: Box<dyn std::error::Error>) {
            eprintln!("{prefix}{e}");
        }
    }
    // verus-boundary d222eda69b5245708980bee66ede6d6e01883876c85bb66a0c3f476e25b2f73d Bind the original argument slice to the verified command and return its ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(super::run(&mut Native, args))
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::process::ExitStatusExt;
        use std::process::ExitStatus;
        #[derive(Default)]
        struct Mock {
            stderr: String,
            command: Option<Command>,
            git_out: Vec<u8>,
            probes: std::collections::VecDeque<bool>,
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
        impl Console for Mock {
            fn hint(&mut self, msg: &str) {
                self.stderr.push_str(&format!("{msg}\n"));
            }
            fn diagnostic(&mut self, prefix: &str, e: Box<dyn std::error::Error>) {
                self.stderr.push_str(&format!("{prefix}{e}\n"));
            }
        }
        impl Disk for Mock {
            fn resolve(&mut self, p: &Path) -> Result<PathBuf> {
                self.log(format!("resolve {}", p.display()))?;
                Ok(p.into())
            }
            fn executable_file(&mut self) -> Result<PathBuf> {
                self.log("binary".to_owned())?;
                Ok("/bin/cache".into())
            }
            fn replace(&mut self, c: Command) -> io::Error {
                self.actions.push("exec".into());
                assert!(self.command.replace(c).is_none());
                io::Error::other("exec error")
            }
            fn is_file(&mut self, p: &Path) -> bool {
                self.actions.push(format!("probe {}", p.display()));
                self.probes
                    .pop_front()
                    .unwrap_or_else(|| self.files.contains_key(p))
            }
            fn output_of(&mut self, c: &mut Command) -> io::Result<std::process::Output> {
                assert_eq!(c.get_program(), "git");
                assert_eq!(c.get_current_dir(), Some(Path::new("root")));
                assert!(
                    c.get_args().eq([
                        "ls-files",
                        "-z",
                        "--cached",
                        "--others",
                        "--exclude-standard",
                        "--",
                        "tools/lean-inspector",
                        "tools/lean-inspector-reg",
                        "tools/lean-inspector-interface"
                    ]
                    .map(OsStr::new))
                );
                self.log("git".into())?;
                Ok(std::process::Output {
                    status: ExitStatus::from_raw(self.status << 8),
                    stdout: self.git_out.clone(),
                    stderr: b"bad\xff".to_vec(),
                })
            }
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
        const INS: &str = "tools/lean-inspector/a";
        const REG: &str = "tools/lean-inspector-reg/b";
        const API: &str = "tools/lean-inspector-interface/c";
        impl Mock {
            fn inventory_mock(names: &[&str]) -> Self {
                let mut m = Self::default();
                let mut text = String::new();
                for name in names {
                    text.push_str(&format!("{:x}  {name}\n", Sha256::digest(b"abc")));
                    m.files.insert(Path::new("pkg").join(name), b"abc".to_vec());
                }
                m.manifests.insert("pkg/INPUTS.sha256".into(), text);
                m
            }
            fn projected(
                &mut self,
                issuer: &str,
                installed: bool,
                explicit: bool,
            ) -> Result<BTreeMap<String, PathBuf>> {
                inputs(
                    self,
                    &PathBuf::from("root"),
                    &PathBuf::from("pkg"),
                    issuer,
                    installed,
                    explicit,
                )
            }
        }
        #[test]
        fn installed_skips_git_and_git_errors_precede_manifest_reads() {
            let mut m = Mock::default();
            m.status = 1;
            assert!(m.projected(CURRENT, true, true).unwrap().is_empty());
            assert!(m.actions.is_empty());
            assert_eq!(
                m.projected(CURRENT, false, false).unwrap_err().to_string(),
                "Git Inspector inventory failed: bad�"
            );
            m.stop = Some(2);
            assert_eq!(
                m.projected(CURRENT, false, true).unwrap_err().to_string(),
                "injected"
            );
            assert_eq!(m.actions, ["git", "git"]);
        }
        #[test]
        fn inspector_projection_preserves_inventory_and_issuer_specific_paths() {
            for issuer in [CURRENT, HISTORICAL] {
                for explicit in [true, false] {
                    let mut m = Mock::inventory_mock(&[
                        INS,
                        REG,
                        API,
                        "tools/lean-inspector-old/d",
                        "lib/x",
                    ]);
                    m.git_out = format!("other\0{INS}\0").into_bytes();
                    m.files
                        .insert("root/.config/mise/conf.d/reg-interface.toml".into(), vec![]);
                    m.files
                        .insert(Path::new("root").join(INS), b"changed".to_vec());
                    m.files.insert(Path::new("root").join(REG), b"abc".to_vec());
                    let r = m.projected(issuer, false, explicit).unwrap();
                    assert_eq!(r.len(), if issuer == CURRENT { 1 } else { 2 });
                    assert_eq!(
                        r[REG],
                        Path::new(if explicit { "root" } else { "pkg" }).join(REG)
                    );
                    assert_eq!(r.contains_key(API), issuer == HISTORICAL);
                    assert!(!r.contains_key(INS));
                    assert_eq!(
                        m.actions.iter().any(|a| a.contains("reg-interface.toml")),
                        issuer == CURRENT
                    );
                }
            }
        }
        #[test]
        fn inspector_rechecks_listed_missing_host_and_stops_at_first_invalid_row() {
            let mut m = Mock::inventory_mock(&[INS, "../x"]);
            m.git_out = INS.as_bytes().to_vec();
            m.probes.extend([false, true]);
            m.files.insert(Path::new("root").join(INS), vec![1]);
            assert_eq!(
                m.projected(HISTORICAL, false, true)
                    .unwrap_err()
                    .to_string(),
                format!("Inspector file differs from reader manifest: {INS}")
            );
            assert_eq!(
                m.actions.iter().filter(|a| a.starts_with("probe")).count(),
                2
            );
            let mut bad = Mock::inventory_mock(&["../x", INS]);
            assert_eq!(
                bad.projected(CURRENT, false, false)
                    .unwrap_err()
                    .to_string(),
                "invalid reader input path: ../x"
            );
            let mut absent = Mock::inventory_mock(&[INS]);
            absent.files.clear();
            assert_eq!(
                absent
                    .projected(HISTORICAL, false, true)
                    .unwrap_err()
                    .to_string(),
                format!("reader input must be a regular file: pkg/{INS}")
            );
        }
        fn restore_mock(
            m: &mut Mock,
            issuer: Option<&str>,
            utility: Option<&str>,
            version: Option<&str>,
        ) -> String {
            restore(
                m,
                &"root".into(),
                &"targets".into(),
                issuer.map(OsString::from).as_ref(),
                utility.map(OsString::from).as_ref(),
                version.map(OsString::from).as_ref(),
            )
            .unwrap_err()
            .to_string()
        }
        impl Mock {
            fn pinned(issuer: &str) -> Self {
                let mut m = Self::default();
                m.files.insert(
                    "root/Meta/tools-release.json".into(),
                    serde_json::to_vec(&serde_json::json!({"source_sha":issuer,"sha256":"abc"}))
                        .unwrap(),
                );
                m.manifests
                    .insert("root/tools/.release-sha256".into(), "abc".into());
                m
            }
        }
        #[test]
        fn restore_rejects_bad_issuer_before_paths_and_unknown_without_pin() {
            for issuer in [
                "x".repeat(40),
                "A".repeat(40),
                "f".repeat(39),
                "f".repeat(41),
            ] {
                let mut m = Mock::default();
                assert_eq!(
                    restore_mock(&mut m, Some(&issuer), None, None),
                    "expected a full tools issuer SHA"
                );
                assert!(m.actions.is_empty());
            }
            let mut m = Mock::default();
            assert_eq!(
                restore_mock(&mut m, Some(&"d".repeat(40)), None, None),
                "unsupported Lake seed reader issuer without an installed archive"
            );
            assert_eq!(
                m.actions,
                ["resolve root", "read root/Meta/tools-release.json"]
            );
            m.stop = Some(3);
            assert_eq!(restore_mock(&mut m, None, None, None), "injected");
        }
        #[test]
        fn pinned_builtin_uses_package_but_installed_issuer_preserves_component() {
            let other = "b".repeat(40);
            for issuer in [CURRENT, HISTORICAL, other.as_str()] {
                let mut m = Mock::pinned(issuer);
                m.files.insert("helper".into(), vec![]);
                assert_eq!(
                    restore_mock(&mut m, Some(issuer), Some("helper"), Some("v7")),
                    "exec error"
                );
                assert!(!m.actions.iter().any(|a| a == "git"));
                let c = m.command.unwrap();
                let expected = if issuer == other {
                    PathBuf::from("root")
                } else {
                    PathBuf::from(format!("/bin/../lib/lake-seed/{issuer}"))
                };
                assert_eq!(c.get_program(), "python3");
                let args = c.get_args().collect::<Vec<_>>();
                assert_eq!(&args[..4], ["-I", "-B", "-c", READER].map(OsStr::new));
                assert_eq!(
                    args[4],
                    expected
                        .join("tools/scripts/worktree/lean_module_cache.py")
                        .as_os_str()
                );
                assert_eq!(
                    &args[5..],
                    [
                        "--repository",
                        "root",
                        "restore",
                        "--lake-seed",
                        "--targets-file",
                        "targets",
                        "--version",
                        "v7"
                    ]
                    .map(OsStr::new)
                );
                let vars: BTreeMap<_, _> = c.get_envs().collect();
                assert_eq!(
                    vars[OsStr::new("COMPILER_CACHE_INSPECTOR_INPUTS")],
                    Some(OsStr::new("{}"))
                );
                assert_eq!(
                    vars[OsStr::new("COMPILER_CACHE_UTILITY_READER")],
                    Some(OsStr::new("helper"))
                );
                assert_eq!(
                    vars.get(OsStr::new("TRURETURING_COMPILER_CACHE_COMPONENT")),
                    if issuer == other { None } else { Some(&None) }
                );
            }
        }
        #[test]
        fn implicit_reader_projects_inputs_before_optional_utility_check() {
            let mut m = Mock::pinned(HISTORICAL);
            let pkg = PathBuf::from(format!("/bin/../lib/lake-seed/{CURRENT}"));
            m.manifests.insert(
                pkg.join("INPUTS.sha256"),
                format!("{:x}  {REG}\n", Sha256::digest(b"r")),
            );
            m.files.insert(pkg.join(REG), b"r".to_vec());
            assert_eq!(
                restore_mock(&mut m, None, Some("missing"), None),
                "utility reader must be a regular file"
            );
            assert!(m.command.is_none());
            assert!(!m.actions.iter().any(|a| a.contains("tools-release.json")));
            assert_eq!(m.actions.last().unwrap(), "probe missing");
            assert_eq!(restore_mock(&mut m, None, None, None), "exec error");
            let c = m.command.unwrap();
            let vars: BTreeMap<_, _> = c.get_envs().collect();
            assert_eq!(vars[OsStr::new("COMPILER_CACHE_UTILITY_READER")], None);
            let actual: serde_json::Value = serde_json::from_str(
                vars[OsStr::new("COMPILER_CACHE_INSPECTOR_INPUTS")]
                    .unwrap()
                    .to_str()
                    .unwrap(),
            )
            .unwrap();
            assert_eq!(actual, serde_json::json!({(REG):pkg.join(REG)}));
            assert_eq!(c.get_args().count(), 11);
        }
        fn invoke(m: &mut Mock, args: &[&str]) -> u8 {
            super::super::run(m, &args.iter().map(OsString::from).collect::<Vec<_>>())
        }
        #[test]
        fn usage_precedes_all_side_effects_for_bad_positions_pairs_and_duplicates() {
            use std::os::unix::ffi::OsStringExt;
            let required = ["--repository", "root", "--targets-file", "file"];
            let mut cases = vec![
                vec![],
                vec!["--repository", "root"],
                vec!["--repo", "root", "--targets-file", "file"],
                vec!["--repository", "root", "--targets", "file"],
            ];
            for option in ["--issuer", "--version", "--utility-reader"] {
                cases.push([required.as_slice(), &[option]].concat());
                cases.push([required.as_slice(), &[option, "a", option, "b"]].concat());
            }
            cases.push([required.as_slice(), &["--other", "x"]].concat());
            for args in cases {
                let mut m = Mock::default();
                assert_eq!(invoke(&mut m, &args), 2);
                assert!(m.actions.is_empty());
                assert_eq!(m.stderr, format!("{USAGE}\n"));
            }
            let mut m = Mock::default();
            let mut args = required.map(OsString::from).to_vec();
            args.extend([OsString::from_vec(vec![255]), "n".into()]);
            assert_eq!(super::super::run(&mut m, &args), 2);
            assert!(m.actions.is_empty());
            args[4] = "--issuer".into();
            args[5] = OsString::from_vec(vec![255]);
            m.stderr.clear();
            assert_eq!(super::super::run(&mut m, &args), 1);
            assert!(m.actions.is_empty());
            assert_eq!(
                m.stderr,
                "Lake seed restore: expected a full tools issuer SHA\n"
            );
        }
        #[test]
        fn command_preserves_native_version_and_exec_failure_with_reordered_options() {
            use std::os::unix::ffi::OsStringExt;
            let mut m = Mock::pinned(CURRENT);
            m.files.insert("reader".into(), vec![]);
            let mut args = [
                "--repository",
                "root",
                "--targets-file",
                "file",
                "--version",
                "raw",
                "--utility-reader",
                "reader",
                "--issuer",
                CURRENT,
            ]
            .map(OsString::from);
            args[5] = OsString::from_vec(vec![255, 1]);
            assert_eq!(super::super::run(&mut m, &args), 1);
            assert_eq!(m.stderr, "Lake seed restore: exec error\n");
            let c = m.command.unwrap();
            assert_eq!(c.get_args().last(), Some(args[5].as_os_str()));
            assert_eq!(
                c.get_envs().collect::<BTreeMap<_, _>>()
                    [OsStr::new("COMPILER_CACHE_UTILITY_READER")],
                Some(OsStr::new("reader"))
            );
        }
    }
}
