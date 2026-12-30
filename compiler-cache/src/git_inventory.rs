//! Enumerate Git paths without consulting installed Tools or opening file bodies.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((regular || (allow_links && link)) && merged && !duplicate)
))]
fn index_entry(
    regular: bool,
    link: bool,
    allow_links: bool,
    merged: bool,
    duplicate: bool,
) -> bool {
    (regular || (allow_links && link)) && merged && !duplicate
}

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Fields:Sized{
    spec fn split(s:Text,sep:char)->Option<(Text,Text)>;
    fn cut(s:&str,sep:char)->(out:Option<(&str,&str)>) ensures match out{
        None=>Self::split(s@,sep)==None && !s@.contains(sep),
        Some((a,b))=>Self::split(s@,sep)==Some((a@,b@)) && s@==a@.push(sep)+b@
            && !a@.contains(sep) && b@.len()<s@.len(),
    };
    fn first(s:&str)->(out:Option<(char,&str)>) ensures match out{
        None=>s@.len()==0,
        Some((c,t))=>s@.len()>0 && c==s@[0] && t@==s@.drop_first(),
    };
    fn control(c:char)->(yes:bool) ensures yes==((c as u32)<32 || 127<=c as u32<=159);
}
spec fn printable(s:Text)->bool decreases s.len(){
    s.len()==0 || (s[0]!='\\' && 32<=s[0] as u32 && !(127<=s[0] as u32<=159) && printable(s.drop_first()))
}
spec fn component(s:Text)->bool{s!=""@ && s!="."@ && s!=".."@}
spec fn components<S:Fields>(s:Text)->bool decreases s.len(){
    match S::split(s,'/'){
        None=>component(s),
        Some((part,tail))=>component(part) && tail.len()<s.len() && components::<S>(tail),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Fields: Sized {
    fn cut(s: &str, sep: char) -> Option<(&str, &str)>;
    fn first(s: &str) -> Option<(char, &str)>;
    fn control(c: char) -> bool;
}
#[cfg(not(verus_keep_ghost))]
struct Native;
#[cfg(not(verus_keep_ghost))]
impl Fields for Native {
    // verus-boundary 49c9a8b0b3a844df2107986d5c5edd0211937b5b5a6458b85267763fd6334809 Borrow the two slices around the first occurrence of the supplied literal separator.
    fn cut(s: &str, sep: char) -> Option<(&str, &str)> {
        s.split_once(sep)
    }
    // verus-boundary 3a6a1b415a7cdba9b5a629f7e7c3cf44441bca35dd5515c11c3d275e1982a0a0 Borrow one Unicode scalar and the remaining UTF-8 slice from the native iterator.
    fn first(s: &str) -> Option<(char, &str)> {
        let mut chars = s.chars();
        Some((chars.next()?, chars.as_str()))
    }
    // verus-boundary 849720439b762b623876dd83f832ffc80b9aade00922483c6a68692ff5b73bc9 Retain the native Unicode Cc classification, including the C1 controls.
    fn control(c: char) -> bool {
        c.is_control()
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==printable(path@)))]
fn valid_chars<S: Fields>(path: &str) -> bool {
    let mut s = path;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant printable(path@)==printable(s@),
        decreases s@.len(),
    ))]
    loop {
        let Some((c, t)) = S::first(s) else {
            return true;
        };
        if c == '\\' || S::control(c) {
            return false;
        }
        s = t;
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==component(s@)))]
fn valid_part(s: &str) -> bool {
    s != "" && s != "." && s != ".."
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(printable(path@) && components::<S>(path@))))]
fn valid_path<S: Fields>(path: &str) -> bool {
    if !valid_chars::<S>(path) {
        return false;
    }
    let mut s = path;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant printable(path@),components::<S>(path@)==components::<S>(s@),
        decreases s@.len(),
    ))]
    loop {
        let Some((part, tail)) = S::cut(s, '/') else {
            return valid_part(s);
        };
        if !valid_part(part) {
            return false;
        }
        s = tail;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn allowed<S:Fields>(meta:Text,links:bool,duplicate:bool)->Option<Text>{
    match S::split(meta,' '){
        None=>None,
        Some((mode,rest))=>{
            let merged=match S::split(rest,' '){None=>false,Some((_,stage))=>stage=="0"@};
            if (mode=="100644"@ || mode=="100755"@ || (links && mode=="120000"@)) && merged && !duplicate{
                Some(mode)
            }else{None}
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.deep_view()==allowed::<S>(meta@,links,duplicate)))]
fn tracked_mode<S: Fields>(meta: &str, links: bool, duplicate: bool) -> Option<&str> {
    let (mode, rest) = S::cut(meta, ' ')?;
    // The middle field is opaque. The last field must be exactly "0", with no trailing fields.
    let (_, stage) = S::cut(rest, ' ')?;
    if index_entry(
        mode == "100644" || mode == "100755",
        mode == "120000",
        links,
        stage == "0",
        duplicate,
    ) {
        Some(mode)
    } else {
        None
    }
}

use std::collections::BTreeMap;
type Paths = BTreeMap<String, Option<String>>;
type Checked<S, T> = Result<T, <S as Entries>::Fault>;
const INVALID_ENTRY: &str = "invalid Git entry";
const INVALID_PATH: &str = "invalid Git path";
#[cfg(verus_keep_ghost)]
verus! {
type Table=Map<Text,Option<Text>>;
trait Entries:Fields{
    type Fault;
    spec fn message(s:Text)->Self::Fault;
    spec fn unsupported(path:Text)->Self::Fault;
    fn error(s:&'static str)->(r:Self::Fault) ensures r==Self::message(s@);
    fn reject(path:&str)->(r:Self::Fault) ensures r==Self::unsupported(path@);
    fn contains(paths:&Paths,path:&str)->(r:bool) ensures r==paths.deep_view().contains_key(path@);
    fn insert(paths:&mut Paths,path:&str,mode:Option<&str>) requires !old(paths).deep_view().contains_key(path@),
        ensures final(paths).deep_view()==old(paths).deep_view().insert(path@,mode.deep_view());
}
spec fn retained<S:Entries>(paths:Table,path:Text,mode:Option<Text>)->(Table,Checked<S,()>){
    if !printable(path)|| !components::<S>(path){(paths,Err(S::message(INVALID_PATH@)))}
    else if paths.contains_key(path){(paths,Ok(()))}
    else{(paths.insert(path,mode),Ok(()))}
}
spec fn recorded<S:Entries>(paths:Table,row:Text,indexed:bool,links:bool)->(Table,Checked<S,()>){
    if !indexed{retained::<S>(paths,row,None)}else{
        match S::split(row,'\t'){
            None=>(paths,Err(S::message(INVALID_ENTRY@))),
            Some((meta,path))=>match allowed::<S>(meta,links,paths.contains_key(path)){
                None=>(paths,Err(S::unsupported(path))),
                Some(mode)=>retained::<S>(paths,path,Some(mode)),
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Entries: Fields {
    type Fault;
    fn error(s: &'static str) -> Self::Fault;
    fn reject(path: &str) -> Self::Fault;
    fn contains(paths: &Paths, path: &str) -> bool;
    fn insert(paths: &mut Paths, path: &str, mode: Option<&str>);
}
#[cfg(not(verus_keep_ghost))]
impl Entries for Native {
    type Fault = Box<dyn std::error::Error>;
    // verus-boundary dfda9fa252e06dafd03178a56ad73123f7e60efbb28c895ce9e039caaa993e3a Box the original static diagnostic using the standard error conversion.
    fn error(s: &'static str) -> Self::Fault {
        s.into()
    }
    // verus-boundary dd5a848c14ebe645802291870df1c93f393de2f28a4969b58c9333cc3ff1d3ff Preserve the original unsupported-entry diagnostic, including its unmodified path.
    fn reject(path: &str) -> Self::Fault {
        format!("unsupported index entry: {path}").into()
    }
    // verus-boundary 8819f88039112a0fddaa90944e84b8e87e28414c8a9302541c05b2743c8a0eeb Query the ordered map using borrowed, case-sensitive Git path text.
    fn contains(paths: &Paths, path: &str) -> bool {
        paths.contains_key(path)
    }
    // verus-boundary 88f285f4b9854e1eefbd701226f5c6203592f76c97fa67fe2cbc20a2bce475f2 Copy a previously absent key and its optional mode into the same native ordered map.
    fn insert(paths: &mut Paths, path: &str, mode: Option<&str>) {
        paths.insert(path.to_owned(), mode.map(str::to_owned));
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (final(paths).deep_view(),r)==recorded::<S>(old(paths).deep_view(),row@,indexed,links)
))]
fn record<S: Entries>(paths: &mut Paths, row: &str, indexed: bool, links: bool) -> Checked<S, ()> {
    let (path, mode) = if indexed {
        let Some((meta, path)) = S::cut(row, '\t') else {
            return Err(S::error(INVALID_ENTRY));
        };
        let Some(mode) = tracked_mode::<S>(meta, links, S::contains(paths, path)) else {
            return Err(S::reject(path));
        };
        (path, Some(mode))
    } else {
        (row, None)
    };
    if !valid_path::<S>(path) {
        return Err(S::error(INVALID_PATH));
    }
    if indexed || !S::contains(paths, path) {
        S::insert(paths, path, mode)
    }
    Ok(())
}

const UNTERMINATED: &str = "git emitted an unterminated entry";
#[cfg(verus_keep_ghost)]
verus! {
spec fn framed(bytes:Seq<u8>)->bool{bytes.len()==0 || bytes.last()==0}
spec fn folded<S:Entries>(paths:Table,s:Text,indexed:bool,links:bool)->(Table,Checked<S,()>)
    decreases s.len(){
    match S::split(s,'\0'){
        Some((row,rest)) if rest.len()<s.len()=>{
            let (next,r)=recorded::<S>(paths,row,indexed,links);
            match r{Err(e)=>(next,Err(e)),Ok(())=>folded::<S>(next,rest,indexed,links)}
        }
        _=>(paths,Ok(()))
    }
}
spec fn parsed<S:Entries>(paths:Table,s:Text,indexed:bool,links:bool)->(Table,Checked<S,()>){
    if framed(vstd::utf8::encode_utf8(s)){folded::<S>(paths,s,indexed,links)}
    else{(paths,Err(S::message(UNTERMINATED@)))}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (final(paths).deep_view(),r)==parsed::<S>(old(paths).deep_view(),rows@,indexed,links)
))]
fn read_rows<S: Entries>(
    paths: &mut Paths,
    rows: &str,
    indexed: bool,
    links: bool,
) -> Checked<S, ()> {
    let bytes = rows.as_bytes();
    if bytes.len() != 0 && bytes[bytes.len() - 1] != 0 {
        return Err(S::error(UNTERMINATED));
    }
    let mut left = rows;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant parsed::<S>(old(paths).deep_view(),rows@,indexed,links)==folded::<S>(paths.deep_view(),left@,indexed,links),
        decreases left@.len(),
    ))]
    loop {
        let Some((row, rest)) = S::cut(left, '\0') else {
            return Ok(());
        };
        record::<S>(paths, row, indexed, links)?;
        left = rest;
    }
}

struct Reply {
    success: bool,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Decoder:Entries{
    spec fn decoded(bytes:Seq<u8>)->Checked<Self,Text>;
    spec fn diagnostic(bytes:Seq<u8>)->Self::Fault;
    fn decode(bytes:&[u8])->(r:Checked<Self,&str>) ensures match r{
        Err(e)=>Self::decoded(bytes@)==Err(e),
        Ok(t)=>Self::decoded(bytes@)==Ok(t@) && bytes@==vstd::utf8::encode_utf8(t@),
    };
    fn stderr(bytes:&[u8])->(e:Self::Fault) ensures e==Self::diagnostic(bytes@);
}
spec fn root(out:&Reply)->bool{out.success && out.stdout@==seq![10u8]}
spec fn received<S:Decoder>(paths:Table,out:&Reply,indexed:bool,links:bool)->(Table,Checked<S,()>){
    if !out.success{(paths,Err(S::diagnostic(out.stderr@)))}
    else{match S::decoded(out.stdout@){
        Err(e)=>(paths,Err(e)),
        Ok(rows)=>parsed::<S>(paths,rows,indexed,links),
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Decoder: Entries {
    fn decode(bytes: &[u8]) -> Checked<Self, &str>;
    fn stderr(bytes: &[u8]) -> Self::Fault;
}
#[cfg(not(verus_keep_ghost))]
impl Decoder for Native {
    // verus-boundary 4e0aa1abf50ca53f8d44299bf9f7dcd33694e22848a4e85e2ebe6bd76eca6d5e Borrow the complete native UTF-8 output or preserve the original Utf8Error.
    fn decode(bytes: &[u8]) -> Checked<Self, &str> {
        std::str::from_utf8(bytes).map_err(Into::into)
    }
    // verus-boundary 0287918d93db00d42355dbba520f70c25243df19f84ba5f37a8507e6800edda7 Retain the native lossy conversion of the complete stderr, including trailing newlines.
    fn stderr(bytes: &[u8]) -> Self::Fault {
        String::from_utf8_lossy(bytes).into_owned().into()
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==root(out)))]
fn checkout_root(out: &Reply) -> bool {
    let ok = out.success && out.stdout.len() == 1 && out.stdout[0] == b'\n';
    #[cfg(verus_keep_ghost)]
    proof! {if ok{vstd::assert_seqs_equal!(out.stdout@,seq![10u8]);}}
    ok
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (final(paths).deep_view(),r)==received::<S>(old(paths).deep_view(),out,indexed,links)))]
fn receive<S: Decoder>(
    paths: &mut Paths,
    out: &Reply,
    indexed: bool,
    links: bool,
) -> Checked<S, ()> {
    if !out.success {
        return Err(S::stderr(out.stderr.as_slice()));
    }
    let rows = S::decode(out.stdout.as_slice())?;
    read_rows::<S>(paths, rows, indexed, links)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ef8671b8dcaa16f8c8f111d6a94b5917508771f3512735fc39a0dd11c808d0a0 Move the original exit status and both byte streams out of the native process output.
fn reply_from(out: std::process::Output) -> Reply {
    Reply {
        success: out.status.success(),
        stdout: out.stdout,
        stderr: out.stderr,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Git<S:Decoder>:Sized{
    spec fn invoked(self,program:Text,args:Seq<Text>,patterns:Seq<Text>)->(Self,Checked<S,Reply>);
    fn output(&mut self,program:&str,args:&[&str],patterns:&[&str])->(r:Checked<S,Reply>)
        ensures (*final(self),r)==old(self).invoked(program@,args.deep_view(),patterns.deep_view());
}
spec fn options(indexed:bool)->Seq<Text>{
    let common=seq!["--no-optional-locks"@,"ls-files"@,"-z"@,"--full-name"@];
    if indexed{common.push("--stage"@).push("--"@)}
    else{common.push("--others"@).push("--exclude-standard"@).push("--"@)}
}
spec fn listed<S:Decoder,G:Git<S>>(git:G,paths:Table,patterns:Seq<Text>,indexed:bool,links:bool)
    ->(G,Table,Checked<S,()>){
    let (g,r)=git.invoked("git"@,options(indexed),patterns);
    match r{
        Err(e)=>(g,paths,Err(e)),
        Ok(out)=>{
            let (next,result)=received::<S>(paths,&out,indexed,links);
            (g,next,result)
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Git<S: Decoder> {
    fn output(&mut self, program: &str, args: &[&str], patterns: &[&str]) -> Checked<S, Reply>;
}
#[cfg(not(verus_keep_ghost))]
impl Git<Native> for Native {
    // verus-boundary 488830ead60a1b2802e0caf22e1e84f38969c7c43d18a5e4e5db1d329fb75e41 Use Command::output with the supplied arguments followed by the original patterns, retaining native spawn errors.
    fn output(
        &mut self,
        program: &str,
        args: &[&str],
        patterns: &[&str],
    ) -> Checked<Native, Reply> {
        std::process::Command::new(program)
            .args(args)
            .args(patterns)
            .output()
            .map(reply_from)
            .map_err(Into::into)
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(git),final(paths).deep_view(),r)==listed::<S,G>(*old(git),old(paths).deep_view(),patterns.deep_view(),indexed,links)
))]
fn list<S: Decoder, G: Git<S>>(
    git: &mut G,
    paths: &mut Paths,
    patterns: &[&str],
    indexed: bool,
    links: bool,
) -> Checked<S, ()> {
    let mut args = vec!["--no-optional-locks", "ls-files", "-z", "--full-name"];
    if indexed {
        args.push("--stage")
    } else {
        args.push("--others");
        args.push("--exclude-standard")
    }
    args.push("--");
    let flags = args.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(args.deep_view(),options(indexed));
        vstd::assert_seqs_equal!(flags.deep_view(),args.deep_view());
    }
    let out = git.output("git", flags, patterns)?;
    receive::<S>(paths, &out, indexed, links)
}

const WRONG_ROOT: &str = "report workspace requires the Git checkout root";
#[cfg(verus_keep_ghost)]
verus! {
spec fn snapshot<S:Entries>(r:Checked<S,Paths>)->Checked<S,Table>{
    match r{Err(e)=>Err(e),Ok(paths)=>Ok(paths.deep_view())}
}
spec fn inventory_result<S:Decoder,G:Git<S>>(g:G,patterns:Seq<Text>,links:bool)->(G,Checked<S,Table>){
    let (g,prefix)=g.invoked("git"@,seq!["rev-parse"@,"--show-prefix"@],seq![]);
    match prefix{
        Err(e)=>(g,Err(e)),
        Ok(out)=>if !root(&out){(g,Err(S::message(WRONG_ROOT@)))}else{
            let (g,index,r)=listed::<S,G>(g,Map::empty(),patterns,true,links);
            match r{
                Err(e)=>(g,Err(e)),
                Ok(())=>{
                    let (g,all,r)=listed::<S,G>(g,index,patterns,false,links);
                    (g,match r{Err(e)=>Err(e),Ok(())=>Ok(all)})
                }
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(git),snapshot::<S>(r))==inventory_result::<S,G>(*old(git),patterns.deep_view(),links)
))]
fn collect_paths<S: Decoder, G: Git<S>>(
    git: &mut G,
    patterns: &[&str],
    links: bool,
) -> Checked<S, Paths> {
    let args = ["rev-parse", "--show-prefix"];
    let flags = args.as_slice();
    let empty: [&str; 0] = [];
    let none = empty.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(flags.deep_view(),seq!["rev-parse"@,"--show-prefix"@]);
        vstd::assert_seqs_equal!(none.deep_view(),Seq::<Text>::empty());
    }
    let prefix = git.output("git", flags, none)?;
    if !checkout_root(&prefix) {
        return Err(S::error(WRONG_ROOT));
    }
    let mut paths = Paths::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(paths);
        vstd::assert_maps_equal!(paths.deep_view(),Table::empty(),key=>{});
    }
    list::<S, _>(git, &mut paths, patterns, true, links)?;
    list::<S, _>(git, &mut paths, patterns, false, links)?;
    Ok(paths)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dd7563ae809a4557df15340956513b8678b71e57049dfe8ebd6ff7bd64e874eb Forward the original patterns and symlink policy to the verified inventory with the native Git command runner.
pub fn inventory(
    patterns: &[&str],
    allow_links: bool,
) -> Result<std::collections::BTreeMap<String, Option<String>>, Box<dyn std::error::Error>> {
    collect_paths::<Native, _>(&mut Native, patterns, allow_links)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn path_rejects_empty_dot_and_parent_segments_without_normalizing_names() {
        for path in [
            "", "/A", "A/", "A//B", ".", "..", "A/./B", "A/..", "../A", r"A\B",
        ] {
            assert!(!valid_path::<Native>(path), "{path:?}");
        }
        for path in [
            ".lean",
            "...",
            "D5/.../A.lean",
            "a/..b",
            ".x/y.",
            " a / b ",
            "a:b",
            "é/路径",
            "💡",
        ] {
            assert!(valid_path::<Native>(path), "{path:?}");
        }
    }
    #[test]
    fn path_checks_unicode_controls_without_rejecting_non_ascii_or_spaces() {
        for code in 0u32..=0xff {
            let c = char::from_u32(code).unwrap();
            let path = format!("A{c}b");
            assert_eq!(
                valid_path::<Native>(&path),
                c != '\\' && !c.is_control(),
                "{code}"
            );
        }
        assert!(valid_path::<Native>("A\u{2028}/B\u{200b}"));
        assert!(!valid_path::<Native>("A/B\u{85}C"));
    }
    #[test]
    fn tracked_mode_requires_exact_stage_zero_but_leaves_the_object_field_opaque() {
        for meta in ["100644 aa 0", "100644  0", "100644 非散列 0"] {
            assert_eq!(tracked_mode::<Native>(meta, false, false), Some("100644"));
        }
        for meta in [
            "",
            "100644",
            "100644 0",
            " 100644 id 0",
            "100644 id",
            "100644 id 0 ",
            "100644 id 00",
            "100644 id 1",
            "100644 id 2",
            "100644 id 3",
            "100644 id  0",
            "100644 id 0 extra",
        ] {
            assert_eq!(tracked_mode::<Native>(meta, true, false), None, "{meta:?}");
        }
    }
    #[test]
    fn tracked_mode_only_allows_regular_modes_or_explicit_links_and_rejects_duplicates() {
        for mode in [
            "100644", "100755", "120000", "160000", "040000", "100600", "120001", "",
        ] {
            let meta = format!("{mode} hash 0");
            for links in [false, true] {
                let expected = matches!(mode, "100644" | "100755") || (links && mode == "120000");
                assert_eq!(
                    tracked_mode::<Native>(&meta, links, false),
                    expected.then_some(mode)
                );
                assert_eq!(tracked_mode::<Native>(&meta, links, true), None);
            }
        }
    }
    #[test]
    fn tracked_metadata_and_duplicates_precede_path_validation_without_replacing_values() {
        let mut paths = Paths::new();
        record::<Native>(&mut paths, "100644 h 0\tA", true, false).unwrap();
        let original = paths.clone();
        for (row, error) in [
            ("x", "invalid Git entry"),
            ("100644 h 0\tA", "unsupported index entry: A"),
            ("100755 h 0\tA", "unsupported index entry: A"),
            ("120000 h 0\t../bad", "unsupported index entry: ../bad"),
            ("100644 h 1\t", "unsupported index entry: "),
            ("100644 h 0\t", "invalid Git path"),
            ("100644 h 0\tA\tB", "invalid Git path"),
            ("100644 h 0\t../bad", "invalid Git path"),
        ] {
            assert_eq!(
                record::<Native>(&mut paths, row, true, false)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(paths, original);
        }
    }
    #[test]
    fn other_entries_preserve_the_first_mode_and_keep_case_sensitive_key_order() {
        let mut paths = Paths::new();
        record::<Native>(&mut paths, "120000 h 0\tz", true, true).unwrap();
        for name in ["z", "a", "A", "a", "B", "z"] {
            record::<Native>(&mut paths, name, false, false).unwrap()
        }
        assert_eq!(paths["z"].as_deref(), Some("120000"));
        assert_eq!(paths.get("a"), Some(&None));
        assert_eq!(
            record::<Native>(&mut paths, "A\tB", false, true)
                .unwrap_err()
                .to_string(),
            "invalid Git path"
        );
        assert_eq!(paths.into_keys().collect::<Vec<_>>(), ["A", "B", "a", "z"]);
    }
    #[test]
    fn rows_validate_the_last_nul_before_parsing_any_record() {
        let mut paths = Paths::new();
        for tracked in [true, false] {
            read_rows::<Native>(&mut paths, "", tracked, false).unwrap();
            for rows in ["bad", "bad\0tail", "100644 h 0\tA\0tail", "é\n"] {
                assert_eq!(
                    read_rows::<Native>(&mut paths, rows, tracked, false)
                        .unwrap_err()
                        .to_string(),
                    "git emitted an unterminated entry"
                );
                assert!(paths.is_empty());
            }
        }
    }
    #[test]
    fn rows_keep_interior_empty_entries_and_only_the_successful_prefix_on_error() {
        let mut paths = Paths::new();
        let error = read_rows::<Native>(
            &mut paths,
            "100644 h 0\tA\0\x00100755 h 0\tB\0",
            true,
            false,
        )
        .unwrap_err();
        assert_eq!(error.to_string(), "invalid Git entry");
        assert_eq!(paths.keys().map(String::as_str).collect::<Vec<_>>(), ["A"]);
        assert_eq!(
            read_rows::<Native>(&mut paths, "中\0\0", false, false)
                .unwrap_err()
                .to_string(),
            "invalid Git path"
        );
        assert!(paths.contains_key("中"));
        read_rows::<Native>(&mut paths, "B\0C\0", false, false).unwrap();
        assert_eq!(paths.into_keys().collect::<Vec<_>>(), ["A", "B", "C", "中"]);
    }
    fn reply(success: bool, stdout: &[u8]) -> Reply {
        Reply {
            success,
            stdout: stdout.to_vec(),
            stderr: b"failure:\xff\n".to_vec(),
        }
    }
    #[test]
    fn checkout_root_accepts_only_success_with_one_lf() {
        assert!(checkout_root(&reply(true, b"\n")));
        assert!(!checkout_root(&reply(false, b"\n")));
        for stdout in [
            b"".as_slice(),
            b"\r\n",
            b"\n\n",
            b" \n",
            b"sub/\n",
            b"\xff",
            b"\0",
        ] {
            assert!(!checkout_root(&reply(true, stdout)), "{stdout:?}");
        }
    }
    #[test]
    fn list_failure_uses_lossy_stderr_before_utf8_and_whole_output_utf8_before_framing() {
        let mut paths = Paths::new();
        let bytes = b"bad\0\xff";
        let failed = receive::<Native>(&mut paths, &reply(false, bytes), true, false).unwrap_err();
        assert_eq!(failed.to_string(), "failure:�\n");
        let invalid = receive::<Native>(&mut paths, &reply(true, bytes), true, false).unwrap_err();
        assert_eq!(
            invalid
                .downcast_ref::<std::str::Utf8Error>()
                .unwrap()
                .valid_up_to(),
            4
        );
        assert!(paths.is_empty());
        receive::<Native>(&mut paths, &reply(true, b"ok\0"), false, false).unwrap();
        assert!(paths.contains_key("ok"));
    }
    #[derive(Default)]
    struct Mock {
        calls: Vec<Vec<String>>,
        replies: std::collections::VecDeque<Checked<Native, Reply>>,
    }
    impl Git<Native> for Mock {
        fn output(
            &mut self,
            program: &str,
            args: &[&str],
            patterns: &[&str],
        ) -> Checked<Native, Reply> {
            assert_eq!(program, "git");
            self.calls
                .push(args.iter().chain(patterns).map(|s| s.to_string()).collect());
            self.replies.pop_front().expect("unexpected Git command")
        }
    }
    #[test]
    fn listing_preserves_mode_specific_flags_and_literal_pattern_order() {
        let mut git = Mock::default();
        git.replies.push_back(Ok(reply(true, b"100755 x 0\tA\0")));
        git.replies.push_back(Ok(reply(true, b"A\0Z\0")));
        let patterns = ["-a", "name with spaces", ":(glob)Meta/*", "-a", ""];
        let mut paths = Paths::new();
        list::<Native, _>(&mut git, &mut paths, &patterns, true, false).unwrap();
        list::<Native, _>(&mut git, &mut paths, &patterns, false, false).unwrap();
        assert_eq!(
            git.calls[0],
            [
                "--no-optional-locks",
                "ls-files",
                "-z",
                "--full-name",
                "--stage",
                "--",
                "-a",
                "name with spaces",
                ":(glob)Meta/*",
                "-a",
                ""
            ]
        );
        assert_eq!(
            git.calls[1],
            [
                "--no-optional-locks",
                "ls-files",
                "-z",
                "--full-name",
                "--others",
                "--exclude-standard",
                "--",
                "-a",
                "name with spaces",
                ":(glob)Meta/*",
                "-a",
                ""
            ]
        );
        assert_eq!(paths["A"].as_deref(), Some("100755"));
        assert_eq!(paths["Z"], None);
    }
    #[test]
    fn listing_keeps_the_separator_for_no_patterns_and_propagates_spawn_errors() {
        let mut git = Mock::default();
        git.replies.push_back(Err(std::io::Error::from(
            std::io::ErrorKind::PermissionDenied,
        )
        .into()));
        let mut paths = Paths::new();
        let e = list::<Native, _>(&mut git, &mut paths, &[], false, false).unwrap_err();
        assert_eq!(
            e.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::PermissionDenied
        );
        assert_eq!(
            git.calls[0],
            [
                "--no-optional-locks",
                "ls-files",
                "-z",
                "--full-name",
                "--others",
                "--exclude-standard",
                "--"
            ]
        );
        assert!(paths.is_empty());
    }
    #[test]
    fn inventory_checks_root_then_index_then_others_and_returns_the_ordered_union() {
        let mut git = Mock::default();
        git.replies.extend([
            Ok(reply(true, b"\n")),
            Ok(reply(true, b"100755 oid 0\tZ\x00100644 id 0\tD5/A.lean\0")),
            Ok(reply(true, b"Z\0A\0A\0a\0")),
        ]);
        let patterns = ["D5", "Trureturing.lean", ":(glob)Meta/*", "Reg"];
        let paths = collect_paths::<Native, _>(&mut git, &patterns, false).unwrap();
        assert_eq!(git.calls.len(), 3);
        assert_eq!(git.calls[0], ["rev-parse", "--show-prefix"]);
        assert_eq!(&git.calls[1][4..6], ["--stage", "--"]);
        assert_eq!(&git.calls[1][6..], patterns);
        assert_eq!(
            &git.calls[2][4..7],
            ["--others", "--exclude-standard", "--"]
        );
        assert_eq!(&git.calls[2][7..], patterns);
        assert_eq!(paths["Z"].as_deref(), Some("100755"));
        assert_eq!(paths["D5/A.lean"].as_deref(), Some("100644"));
        assert_eq!(paths["a"], None);
        assert_eq!(
            paths.into_keys().collect::<Vec<_>>(),
            ["A", "D5/A.lean", "Z", "a"]
        );
    }
    #[test]
    fn inventory_rejects_bad_prefix_or_bad_index_without_another_command() {
        for first in [reply(true, b"sub/\n"), reply(false, b"\n")] {
            let mut git = Mock::default();
            git.replies.push_back(Ok(first));
            let err = collect_paths::<Native, _>(&mut git, &["A"], false).unwrap_err();
            assert_eq!(
                err.to_string(),
                "report workspace requires the Git checkout root"
            );
            assert_eq!(git.calls.len(), 1);
        }
        for (out, msg) in [
            (reply(false, b"bad"), "failure:�\n"),
            (
                reply(true, b"120000 h 0\tlink\0"),
                "unsupported index entry: link",
            ),
            (reply(true, b"invalid\0"), "invalid Git entry"),
        ] {
            let mut git = Mock::default();
            git.replies.extend([Ok(reply(true, b"\n")), Ok(out)]);
            assert_eq!(
                collect_paths::<Native, _>(&mut git, &[], false)
                    .unwrap_err()
                    .to_string(),
                msg
            );
            assert_eq!(git.calls.len(), 2);
        }
    }
    #[test]
    fn inventory_keeps_spawn_or_last_list_errors_and_honors_explicit_link_permission() {
        for at in 0..3 {
            let mut git = Mock::default();
            for data in [b"\n".as_slice(), b"120000 h 0\tlink\0"]
                .into_iter()
                .take(at)
            {
                git.replies.push_back(Ok(reply(true, data)));
            }
            git.replies.push_back(Err("spawn".into()));
            assert_eq!(
                collect_paths::<Native, _>(&mut git, &[], true)
                    .unwrap_err()
                    .to_string(),
                "spawn"
            );
            assert_eq!(git.calls.len(), at + 1);
        }
        let mut git = Mock::default();
        git.replies.extend([
            Ok(reply(true, b"\n")),
            Ok(reply(true, b"120000 h 0\tlink\0")),
            Ok(reply(true, b"../bad\0")),
        ]);
        assert_eq!(
            collect_paths::<Native, _>(&mut git, &[], true)
                .unwrap_err()
                .to_string(),
            "invalid Git path"
        );
        assert_eq!(git.calls.len(), 3);
    }
}
