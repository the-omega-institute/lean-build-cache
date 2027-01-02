//! Source inventory and scoped import readings for the publication planner.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(size => ensures
    size == if remaining <= 512 { remaining } else { 512 },
    remaining > 0 ==> 0 < size && size <= 512
))]
fn batch_size(remaining: usize) -> usize {
    if remaining > 512 { 512 } else { remaining }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected > 0 && expected <= 512 && expected == received)
))]
fn complete(expected: usize, received: usize) -> bool {
    expected > 0 && expected <= 512 && expected == received
}

#[cfg_attr(verus_keep_ghost, verus_spec(add => ensures
    add == (in_workspace && !seen)
))]
fn discover(in_workspace: bool, seen: bool) -> bool {
    in_workspace && !seen
}

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (project || registry)
))]
fn default_root(project: bool, registry: bool) -> bool {
    project || registry
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (member && lean && !repeated)
))]
fn interface_member(member: bool, lean: bool, repeated: bool) -> bool {
    member && lean && !repeated
}

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (inspector || (interface && !bound))
))]
fn from_bundle(inspector: bool, interface: bool, bound: bool) -> bool {
    inspector || (interface && !bound)
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    choice.0 == (planning && !archive && registered),
    choice.1 == (!planning && !archive && bound),
    !(choice.0 && choice.1),
    archive ==> (!choice.0 && !choice.1)
))]
fn inspector_inputs(planning: bool, archive: bool, registered: bool, bound: bool) -> (bool, bool) {
    (
        planning && !archive && registered,
        !planning && !archive && bound,
    )
}

// Lake's default target names are looked up in their declaration order.
// A present but empty globs or roots array selects no modules.
#[cfg_attr(verus_keep_ghost,verus_spec(patterns => ensures
    match lib {
        Some((Some(globs), _)) => patterns == Some(globs),
        Some((None,Some(roots))) => patterns == Some(roots),
        Some((None,None)) => patterns == Some(target),
        None => match exe {
            None => patterns is None,
            Some(Some(root)) => patterns == Some(root),
            Some(None) => patterns == Some(target),
        },
    },
))]
fn release_patterns<'a>(
    target: &'a [String],
    lib: Option<(Option<&'a [String]>, Option<&'a [String]>)>,
    exe: Option<Option<&'a [String]>>,
) -> Option<&'a [String]> {
    if let Some((globs, roots)) = lib {
        if let Some(patterns) = globs {
            return Some(patterns);
        }
        if let Some(patterns) = roots {
            return Some(patterns);
        }
        return Some(target);
    }
    match exe {
        Some(Some(root)) => Some(root),
        Some(None) => Some(target),
        None => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn wildcard(g: Seq<u8>) -> bool {
    let n = g.len();
    n >= 2 && g[n-2] == 46 && (g[n-1] == 42 || g[n-1] == 43)
}

spec fn selected(g: Seq<u8>, name: Seq<u8>) -> bool {
    let n = g.len() - 2;
    if wildcard(g) {
        name.len() >= n && name.subrange(0,n) == g.subrange(0,n)
        && (if name.len() == n { g[n+1] == 42 } else { name[n] == 46 })
    } else { name == g }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures yes == wildcard(g@)))]
fn glob_suffix(g: &[u8]) -> bool {
    let n = g.len();
    n >= 2 && g[n - 2] == b'.' && (g[n - 1] == b'*' || g[n - 1] == b'+')
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == selected(glob.spec_bytes(),name.spec_bytes()),
))]
fn matches_glob(glob: &str, name: &str) -> bool {
    let g = glob.as_bytes();
    let bytes = name.as_bytes();
    if !glob_suffix(g) {
        return crate::publication_policy::equal_bytes(g, bytes);
    }
    let n = g.len() - 2;
    n <= bytes.len()
        && crate::publication_policy::equal_bytes(&g[0..n], &bytes[0..n])
        && if n == bytes.len() {
            g[n + 1] == b'*'
        } else {
            bytes[n] == b'.'
        }
}

// Keep the original short circuit. A missing pin, a regular pin and an
// unreadable pin have distinct effects on single-package discovery.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|name: &str| #[trigger] pin.requires((name,)), legacy.requires(()),
    ensures
        archive || manifest || binding ==> out == Ok::<bool,E>(false),
        out == Ok::<bool,E>(true) ==> !archive && !manifest && !binding
            && pin.ensures(("Reg/lakefile.toml",),Ok(false))
            && pin.ensures(("tools/lean-inspector-reg/lakefile.toml",),Ok(false))
            && pin.ensures(("tools/lean-inspector-interface/lakefile.toml",),Ok(false))
            && legacy.ensures((),false),
        out == Ok::<bool,E>(false) ==> archive || manifest || binding
            || pin.ensures(("Reg/lakefile.toml",),Ok(true))
            || pin.ensures(("tools/lean-inspector-reg/lakefile.toml",),Ok(true))
            || pin.ensures(("tools/lean-inspector-interface/lakefile.toml",),Ok(true))
            || legacy.ensures((),true),
        out is Err ==> !archive && !manifest && !binding && (
            pin.ensures(("Reg/lakefile.toml",),out)
            || pin.ensures(("tools/lean-inspector-reg/lakefile.toml",),out)
            || pin.ensures(("tools/lean-inspector-interface/lakefile.toml",),out)),
))]
fn single_package<E, F: Fn(&str) -> Result<bool, E>, G: Fn() -> bool>(
    archive: bool,
    manifest: bool,
    binding: bool,
    pin: &F,
    legacy: &G,
) -> Result<bool, E> {
    Ok(!archive
        && !manifest
        && !binding
        && !pin("Reg/lakefile.toml")?
        && !pin("tools/lean-inspector-reg/lakefile.toml")?
        && !pin("tools/lean-inspector-interface/lakefile.toml")?
        && !legacy())
}

// Resolve package and target components against the checkout-relative
// workspace prefix. A parent may never consume the checkout itself.
#[cfg(verus_keep_ghost)]
verus! {
spec fn normalized<'a>(base:Seq<&'a str>,parts:Seq<&'a str>)->Option<Seq<&'a str>>
    decreases parts.len()
{
    if parts.len()==0 {Some(base)}
    else if parts[0]@=="."@ || parts[0]@==""@ {normalized(base,parts.drop_first())}
    else if parts[0]@==".."@ {
        if base.len()==0 {None} else {normalized(base.drop_last(),parts.drop_first())}
    } else {normalized(base.push(parts[0]),parts.drop_first())}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    normalized(base@,parts@)==match out {Some(v)=>Some(v@),None=>None},
))]
fn normalize_source<'a>(base: Vec<&'a str>, parts: &[&'a str]) -> Option<Vec<&'a str>> {
    let mut path = base;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(parts@.skip(0)==parts@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=parts.len(),normalized(path@,parts@.skip(i as int))==normalized(base@,parts@),
        decreases parts.len()-i,
    ))]
    while i < parts.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(parts@.skip(i as int)[0]==parts@[i as int]);
            assert(parts@.skip(i as int).drop_first()==parts@.skip(i+1));
        }
        let part = parts[i];
        if part == ".." {
            path.pop()?;
        } else if part != "." && part != "" {
            path.push(part);
        }
        i += 1;
    }
    Some(path)
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (exists|i:int| 0<=i<patterns.len() && selected(#[trigger] vstd::utf8::encode_utf8(patterns@[i]@),name.spec_bytes())),
))]
fn declared(patterns: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=patterns.len(),
            forall|j:int| 0<=j<i ==> !selected(#[trigger] vstd::utf8::encode_utf8(patterns@[j]@),name.spec_bytes()),
        decreases patterns.len()-i,
    ))]
    while i < patterns.len() {
        if matches_glob(patterns[i].as_str(), name) {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok==(canonical && lean && declared_here && matches),
))]
fn authorized_source(canonical: bool, lean: bool, declared_here: bool, matches: bool) -> bool {
    canonical && lean && declared_here && matches
}

type PathResult<P, T> = std::result::Result<T, <P as LakePath>::Fault>;

struct Layout<P> {
    base: P,
    workspace: P,
    // Each prefix is normalized against the checkout. Equal prefixes
    // share one set of library and executable selectors.
    patterns: Vec<(P, Vec<String>)>,
}

#[derive(Default)]
pub(crate) struct SourceCache<P>(Option<Layout<P>>);

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) trait LakePath:Sized {
    type Fault;
    spec fn stem_of(&self,file:&Self)->Option<String>;
    spec fn here(&self)->bool;
    spec fn has_parent(&self)->bool;
    spec fn rooted(&self)->bool;
    spec fn real_directory(&self)->Result<bool,Self::Fault>;
    spec fn under(&self,base:&Self)->bool;
    spec fn stripped(&self,base:&Self)->Result<Self,Self::Fault>;
    spec fn pushed(&self,part:Seq<char>)->Self;
    spec fn is_link(&self)->bool;
    spec fn is_directory(&self,dir:&Self)->bool;
    spec fn resolves_to(&self,dir:&Self,base:&Self,normalized:&Self)->Result<bool,Self::Fault>;
    spec fn ordered(entries:Seq<(Self,Vec<String>)>)->Seq<(Self,Vec<String>)>;
    spec fn current()->Self;
    spec fn with_dir(&self,dir:&Self)->Self;
    spec fn from_text(s:Seq<char>)->Self;
    spec fn empty(&self)->bool;
        fn path_text(s:&str)->(r:Self) ensures r==Self::from_text(s@);
        fn empty_path(&self)->(r:bool) ensures r==self.empty();
    spec fn collision(&self)->Self::Fault;
    spec fn relative_to(&self,path:&Self)->Self;
    spec fn outside(&self)->bool;
    spec fn pattern(&self)->Option<String>;
    spec fn text(&self)->Option<&str>;
    spec fn parts_of(&self)->Option<Seq<&str>>;
    spec fn segments<'a>(raw:Seq<char>)->Seq<&'a str>;
    spec fn joined(parts:Seq<&str>)->Self;
    spec fn extension_lean(&self)->bool;
    spec fn not_lakefile(&self)->bool;
    spec fn diagnostic(s:Seq<char>)->Self::Fault;
    spec fn wrong(name:Seq<char>)->Self::Fault;
    spec fn clean_result(&self)->Result<(),Self::Fault>;
    spec fn regular(&self,p:&Self)->bool;
    spec fn canonical(&self,p:&Self)->Result<bool,Self::Fault>;
    spec fn missing(&self)->Self::Fault;
        fn dot()->(r:Self) ensures r==Self::current();
        fn target_dir(&self,dir:&Self)->(r:Self) ensures r==self.with_dir(dir);
        fn local_default(&self)->(r:bool) ensures r==self.here();
        fn parent_component(&self)->(r:bool) ensures r==self.has_parent();
        fn absolute(&self)->(r:bool) ensures r==self.rooted();
        fn canonical_directory(&self)->(r:std::result::Result<bool,Self::Fault>) ensures r==self.real_directory();
        fn descends_from(&self,base:&Self)->(r:bool) ensures r==self.under(base);
        fn strip_base(&self,base:&Self)->(r:std::result::Result<Self,Self::Fault>) ensures r==self.stripped(base);
        fn copy_path(&self)->(r:Self) ensures r==*self;
        fn append_component(&mut self,part:&str) ensures *final(self)==old(self).pushed(part@);
        fn link(&self)->(r:bool) ensures r==self.is_link();
        fn directory(&self,dir:&Self)->(r:bool) ensures r==self.is_directory(dir);
        fn same_directory(&self,dir:&Self,base:&Self,normalized:&Self)->(r:std::result::Result<bool,Self::Fault>) ensures r==self.resolves_to(dir,base,normalized);
        fn grouped(entries:Vec<(Self,Vec<String>)>)->(r:Vec<(Self,Vec<String>)>) ensures r@==Self::ordered(entries@);
        fn stem(&self,file:&Self) -> (r: Option<String>) ensures r==self.stem_of(file);
        fn ambiguous(&self) -> (r: Self::Fault) ensures r==self.collision();
        fn relative(&self,path:&Self) -> (r: Self) ensures r==self.relative_to(path);
        fn outer(&self) -> (r: bool) ensures r==self.outside();
        fn pathspec(&self) -> (r: Option<String>) ensures r==self.pattern();
        fn raw(&self) -> (r: Option<&str>) ensures r==self.text();
        fn parts(&self) -> (r: Option<Vec<&str>>) ensures self.parts_of()==match r {Some(v)=>Some(v@),None=>None};
        fn split(raw:&str) -> (r: Vec<&str>) ensures r@==Self::segments(raw@);
        fn join(parts:Vec<&str>) -> (r: Self) ensures r==Self::joined(parts@);
        fn lean_extension(&self) -> (r: bool) ensures r==self.extension_lean();
        fn source_name(&self) -> (r: bool) ensures r==self.not_lakefile();
        fn problem(s:&'static str) -> (r: Self::Fault) ensures r==Self::diagnostic(s@);
        fn wrong_source(name:&str) -> (r: Self::Fault) ensures r==Self::wrong(name@);
        fn clean(&self) -> (r: std::result::Result<(),Self::Fault>) ensures r==self.clean_result();
        fn file(&self,p:&Self) -> (r:bool) ensures r==self.regular(p);
        fn same_file(&self,p:&Self) -> (r:std::result::Result<bool,Self::Fault>) ensures r==self.canonical(p);
        fn missing_source(&self) -> (r:Self::Fault) ensures r==self.missing();
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait LakePath: Sized {
    type Fault;
    fn stem(&self, file: &Self) -> Option<String>;
    fn local_default(&self) -> bool;
    fn parent_component(&self) -> bool;
    fn absolute(&self) -> bool;
    fn canonical_directory(&self) -> std::result::Result<bool, Self::Fault>;
    fn descends_from(&self, base: &Self) -> bool;
    fn strip_base(&self, base: &Self) -> std::result::Result<Self, Self::Fault>;
    fn copy_path(&self) -> Self;
    fn append_component(&mut self, part: &str);
    fn link(&self) -> bool;
    fn directory(&self, dir: &Self) -> bool;
    fn same_directory(
        &self,
        dir: &Self,
        base: &Self,
        normalized: &Self,
    ) -> std::result::Result<bool, Self::Fault>;
    fn grouped(entries: Vec<(Self, Vec<String>)>) -> Vec<(Self, Vec<String>)>;
    fn dot() -> Self;
    fn target_dir(&self, dir: &Self) -> Self;
    fn path_text(s: &str) -> Self;
    fn empty_path(&self) -> bool;
    fn ambiguous(&self) -> Self::Fault;
    fn relative(&self, path: &Self) -> Self;
    fn outer(&self) -> bool;
    fn pathspec(&self) -> Option<String>;
    fn raw(&self) -> Option<&str>;
    fn parts(&self) -> Option<Vec<&str>>;
    fn split(raw: &str) -> Vec<&str>;
    fn join(parts: Vec<&str>) -> Self;
    fn lean_extension(&self) -> bool;
    fn source_name(&self) -> bool;
    fn problem(s: &'static str) -> Self::Fault;
    fn wrong_source(name: &str) -> Self::Fault;
    fn clean(&self) -> std::result::Result<(), Self::Fault>;
    fn file(&self, p: &Self) -> bool;
    fn same_file(&self, p: &Self) -> std::result::Result<bool, Self::Fault>;
    fn missing_source(&self) -> Self::Fault;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn matches_any(patterns:Seq<String>,name:Seq<char>)->bool {
    exists|i:int| 0<=i<patterns.len() &&
        selected(#[trigger] vstd::utf8::encode_utf8(patterns[i]@),vstd::utf8::encode_utf8(name))
}

spec fn resolve_module<P:LakePath>(dirs:Seq<(P,Vec<String>)>,file:&P,prior:Option<String>)->PathResult<P,Option<String>>
    decreases dirs.len()
{
    if dirs.len()==0 {Ok(prior)}
    else {
        match dirs[0].0.stem_of(file) {
            Some(name) if matches_any(dirs[0].1@,name@)=>if prior.is_some() {Err(file.collision())}
                else {resolve_module(dirs.drop_first(),file,Some(name))},
            _=>resolve_module(dirs.drop_first(),file,prior),
        }
    }
}
}

impl<P: LakePath> Layout<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==resolve_module(self.patterns@,p,None),
    ))]
    fn module(&self, p: &P) -> PathResult<P, Option<String>> {
        let mut found = None;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.patterns@.skip(0)==self.patterns@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.patterns.len(),
                resolve_module(self.patterns@.skip(i as int),p,found)==resolve_module(self.patterns@,p,None),
            decreases self.patterns.len()-i,
        ))]
        while i < self.patterns.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.patterns@.skip(i as int)[0]==self.patterns@[i as int]);
                assert(self.patterns@.skip(i as int).drop_first()==self.patterns@.skip(i+1));
            }
            let (dir, patterns) = &self.patterns[i];
            if let Some(name) = dir.stem(p) {
                if declared(patterns, &name) {
                    if found.is_some() {
                        return Err(p.ambiguous());
                    }
                    found = Some(name);
                }
            }
            i += 1;
        }
        Ok(found)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn safe_pattern(s:Seq<u8>)->bool {
    (s.len()==0 || s[0]!=58) && forall|i:int| 0<=i<s.len() ==> !(
        (#[trigger] s[i])==42 || s[i]==63 || s[i]==91 || s[i]==92 || s[i]==10 || s[i]==13)
}

spec fn patterns<P:LakePath>(workspace:&P,dirs:Seq<(P,Vec<String>)>,outer:bool,done:Seq<String>)->PathResult<P,Seq<String>>
    decreases dirs.len()
{
    if dirs.len()==0 {Ok(done)}
    else {
        let rel=workspace.relative_to(&dirs[0].0);
        if outer && !rel.outside() {patterns(workspace,dirs.drop_first(),outer,done)}
        else {
            let path=if outer {rel} else {dirs[0].0};
            match path.text() {
                None=>Err(P::diagnostic("invalid Lake source directory"@)),
                Some(name)=>match path.pattern() {
                    Some(p) if safe_pattern(name.spec_bytes())=>patterns(workspace,dirs.drop_first(),outer,done.push(p)),
                    _=>Err(P::diagnostic("invalid Lake source pathspec"@)),
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok==safe_pattern(bytes@)))]
fn literal_prefix(bytes: &[u8]) -> bool {
    if bytes.len() > 0 && bytes[0] == b':' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),forall|j:int| 0<=j<i ==> !(
            (#[trigger] bytes@[j])==42 || bytes@[j]==63 || bytes@[j]==91 || bytes@[j]==92 || bytes@[j]==10 || bytes@[j]==13),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'*' || b == b'?' || b == b'[' || b == b'\\' || b == b'\n' || b == b'\r' {
            return false;
        }
        i += 1;
    }
    true
}

impl<P: LakePath> Layout<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        patterns(&self.workspace,self.patterns@,outer_only,Seq::empty())==match out {Ok(paths)=>Ok(paths@),Err(e)=>Err(e)},
    ))]
    fn paths(&self, outer_only: bool) -> PathResult<P, Vec<String>> {
        let mut paths = Vec::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.patterns@.skip(0)==self.patterns@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.patterns.len(),
                patterns(&self.workspace,self.patterns@.skip(i as int),outer_only,paths@)==
                    patterns(&self.workspace,self.patterns@,outer_only,Seq::empty()),
            decreases self.patterns.len()-i,
        ))]
        while i < self.patterns.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.patterns@.skip(i as int)[0]==self.patterns@[i as int]);
                assert(self.patterns@.skip(i as int).drop_first()==self.patterns@.skip(i+1));
            }
            let dir = &self.patterns[i].0;
            let rel = self.workspace.relative(dir);
            if !outer_only || rel.outer() {
                let base = if outer_only { &rel } else { dir };
                let Some(name) = base.raw() else {
                    return Err(P::problem("invalid Lake source directory"));
                };
                if !literal_prefix(name.as_bytes()) {
                    return Err(P::problem("invalid Lake source pathspec"));
                }
                let Some(pattern) = base.pathspec() else {
                    return Err(P::problem("invalid Lake source pathspec"));
                };
                paths.push(pattern);
            }
            i += 1;
        }
        Ok(paths)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn checked_file<P:LakePath>(root:&P,path:&P)->PathResult<P,()> {
    match path.clean_result() {
        Err(e)=>Err(e),
        Ok(())=>if !root.regular(path) {Err(path.missing())}
            else {match root.canonical(path) {
                Err(e)=>Err(e),
                Ok(true)=>Ok(()),
                Ok(false)=>Err(path.missing()),
            }},
    }
}

spec fn worker_path<P:LakePath>(layout:&Layout<P>,name:Seq<char>,raw:Seq<char>)->PathResult<P,()> {
    match layout.workspace.parts_of() {
        None=>Err(P::diagnostic("invalid Lake directory"@)),
        Some(prefix)=>match normalized(prefix,P::segments(raw)) {
            None=>Err(P::diagnostic("Lake source outside checkout"@)),
            Some(parts)=>{
                let path=P::joined(parts);
                match resolve_module(layout.patterns@,&path,None) {
                    Err(e)=>Err(e),
                    Ok(found)=>if layout.workspace.relative_to(&path).text().is_some()
                        && layout.workspace.relative_to(&path).text()->Some_0@==raw && path.extension_lean() && path.not_lakefile()
                        && found.is_some() && found->Some_0@==name { checked_file(&layout.base,&path) }
                        else { Err(P::wrong(name)) },
                }
            }
        }
    }
}
}

impl<P: LakePath> Layout<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==worker_path(self,name@,raw@)))]
    fn check(&self, name: &str, raw: &str) -> PathResult<P, ()> {
        let Some(prefix) = self.workspace.parts() else {
            return Err(P::problem("invalid Lake directory"));
        };
        let pieces = P::split(raw);
        let Some(parts) = normalize_source(prefix, &pieces) else {
            return Err(P::problem("Lake source outside checkout"));
        };
        let path = P::join(parts);
        let found = self.module(&path)?;
        let rel = self.workspace.relative(&path);
        let canonical = match rel.raw() {
            Some(path) => path == raw,
            None => false,
        };
        let matches = match &found {
            Some(expected) => expected.as_str() == name,
            None => false,
        };
        if !authorized_source(
            canonical,
            path.lean_extension() && path.source_name(),
            found.is_some(),
            matches,
        ) {
            return Err(P::wrong_source(name));
        }
        verify_source(&self.base, &path)
    }
}

impl<P: LakePath> SourceCache<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires clean.requires(()),load.requires(()),
        ensures
            !outer ==> clean.ensures((),out) && final(self).0==old(self).0,
            outer && old(self).0.is_some() ==> final(self).0==old(self).0,
            outer && old(self).0.is_none() ==> (out.is_err() && load.ensures((),Err(out->Err_0)) && final(self).0.is_none())
                || load.ensures((),Ok(final(self).0)),
            outer && final(self).0.is_some() ==> out==worker_path(&(final(self).0->Some_0),name@,raw@),
            outer && final(self).0.is_none() ==> out.is_err(),
    ))]
    fn validate<C, L>(
        &mut self,
        name: &str,
        raw: &str,
        outer: bool,
        clean: C,
        load: L,
    ) -> PathResult<P, ()>
    where
        C: FnOnce() -> PathResult<P, ()>,
        L: FnOnce() -> PathResult<P, Option<Layout<P>>>,
    {
        if !outer {
            return clean();
        }
        if self.0.is_none() {
            self.0 = load()?;
        }
        let Some(scope) = self.0.as_ref() else {
            return Err(P::problem("undeclared external compiler source"));
        };
        scope.check(name, raw)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires bad.requires(()),
    ensures (out.is_ok()==(!empty && ordinary && one_line)),
        out matches Err(e) ==> bad.ensures((),e),
))]
fn acceptable_path<E, F: FnOnce() -> E>(
    empty: bool,
    ordinary: bool,
    one_line: bool,
    bad: F,
) -> Result<(), E> {
    if empty || !ordinary || !one_line {
        return Err(bad());
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==(ext && not_config)))]
fn lean_source(ext: bool, not_config: bool) -> bool {
    ext && not_config
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires file.requires(()),canonical.requires(()),bad.requires(()),
    ensures
        clean.is_err() ==> out==clean,
        out.is_ok() ==> clean.is_ok() && file.ensures((),true) && canonical.ensures((),Ok(true)),
        out matches Err(e) ==> clean==Err::<(),E>(e)
            || (clean.is_ok() && ((file.ensures((),false) && bad.ensures((),e))
                || (file.ensures((),true) && (canonical.ensures((),Err(e)) || (canonical.ensures((),Ok(false)) && bad.ensures((),e)))))),
))]
fn real_file<E, F, C, B>(clean: Result<(), E>, file: F, canonical: C, bad: B) -> Result<(), E>
where
    F: FnOnce() -> bool,
    C: FnOnce() -> Result<bool, E>,
    B: FnOnce() -> E,
{
    clean?;
    if !file() || !canonical()? {
        return Err(bad());
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures (match out {Ok(paths)=>Ok(paths@),Err(e)=>Err(e)})==match workspace {
        Err(e)=>Err(e),
        Ok(None)=>Ok(Seq::<String>::empty()),
        Ok(Some(layout))=>patterns(&layout.workspace,layout.patterns@,true,Seq::empty()),
    },
))]
fn outer_patterns<P: LakePath>(
    workspace: PathResult<P, Option<Layout<P>>>,
) -> PathResult<P, Vec<String>> {
    match workspace? {
        None => Ok(Vec::new()),
        Some(layout) => layout.paths(true),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires failed.requires(()),decode.requires(()),
    ensures
        success ==> decode.ensures((),out),
        !success ==> out.is_err() && failed.ensures((),out->Err_0),
))]
fn git_output<E, F, D>(success: bool, failed: F, decode: D) -> Result<String, E>
where
    F: FnOnce() -> E,
    D: FnOnce() -> Result<String, E>,
{
    if !success {
        return Err(failed());
    }
    decode()
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn through_link<P:LakePath>(step:P,parts:Seq<&str>)->bool
    decreases parts.len()
{
    parts.len()>0 && {
        let next=step.pushed(parts[0]@);
        next.is_link() || through_link(next,parts.drop_first())
    }
}

spec fn one_line(bytes:Seq<u8>)->bool {
    forall|i:int| 0<=i<bytes.len() ==> (#[trigger] bytes[i])!=10 && bytes[i]!=13
}

spec fn checked_dir<P:LakePath>(root:&P,base:&P,workspace:&P,dir:&P)->PathResult<P,P> {
    match dir.text() {
        None=>Err(P::diagnostic("non-UTF8 Lake source directory"@)),
        Some(raw)=>if dir.rooted() || !one_line(raw.spec_bytes()) {
            Err(P::diagnostic("invalid Lake source directory"@))
        } else {match workspace.parts_of() {
            None=>Err(P::diagnostic("invalid Lake directory"@)),
            Some(prefix)=>match normalized(prefix,P::segments(raw@)) {
                None=>Err(P::diagnostic("Lake source outside checkout"@)),
                Some(parts)=>match dir.parts_of() {
                    None=>Err(P::diagnostic("non-UTF8 Lake source directory"@)),
                    Some(steps)=>if through_link(*root,steps) {
                        Err(P::diagnostic("redirected Lake source directory"@))
                    } else {
                        let dest=P::joined(parts);
                        let missing=P::diagnostic("missing or redirected Lake source directory"@);
                        if !base.is_directory(&dest) {Err(missing)} else {
                            match root.resolves_to(dir,base,&dest) {
                                Err(e)=>Err(e), Ok(false)=>Err(missing), Ok(true)=>Ok(dest),
                            }
                        }
                    }
                }
            }
        }}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==one_line(bytes@)))]
fn single_line(bytes: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),forall|j:int| 0<=j<i ==> (#[trigger] bytes@[j])!=10 && bytes@[j]!=13,
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        if bytes[i] == b'\n' || bytes[i] == b'\r' {
            return false;
        }
        i += 1;
    }
    true
}

// Check each original component before accepting the final canonical path.
// A link followed by ".." can disappear from a normalized spelling.
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==through_link(*root,parts@)))]
fn crosses_link<P: LakePath>(root: &P, parts: &[&str]) -> bool {
    let mut step = root.copy_path();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(parts@.skip(0)==parts@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=parts.len(),through_link(step,parts@.skip(i as int))==through_link(*root,parts@),
        decreases parts.len()-i,
    ))]
    while i < parts.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(parts@.skip(i as int)[0]==parts@[i as int]);
            assert(parts@.skip(i as int).drop_first()==parts@.skip(i+1));
        }
        step.append_component(parts[i]);
        if step.link() {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==checked_dir(root,base,workspace,dir)))]
fn source_directory<P: LakePath>(root: &P, base: &P, workspace: &P, dir: &P) -> PathResult<P, P> {
    let Some(raw) = dir.raw() else {
        return Err(P::problem("non-UTF8 Lake source directory"));
    };
    if dir.absolute() || !single_line(raw.as_bytes()) {
        return Err(P::problem("invalid Lake source directory"));
    }
    let Some(prefix) = workspace.parts() else {
        return Err(P::problem("invalid Lake directory"));
    };
    let pieces = P::split(raw);
    let Some(parts) = normalize_source(prefix, &pieces) else {
        return Err(P::problem("Lake source outside checkout"));
    };
    let normalized = P::join(parts);
    let Some(steps) = dir.parts() else {
        return Err(P::problem("non-UTF8 Lake source directory"));
    };
    if crosses_link(root, &steps) {
        return Err(P::problem("redirected Lake source directory"));
    }
    if !base.directory(&normalized) || !root.same_directory(dir, base, &normalized)? {
        return Err(P::problem("missing or redirected Lake source directory"));
    }
    Ok(normalized)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn validated_top<P:LakePath>(root:&P,top:PathResult<P,P>)->PathResult<P,P> {
    let invalid=P::diagnostic("invalid compiler checkout root"@);
    match top {
        Err(e)=>Err(e),
        Ok(path)=>if !path.rooted() {Err(invalid)}
            else {match path.real_directory() {
                Err(e)=>Err(e),
                Ok(yes)=>if yes && root.under(&path) {Ok(path)} else {Err(invalid)},
            }}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==validated_top(root,top)))]
fn checkout_base<P: LakePath>(root: &P, top: PathResult<P, P>) -> PathResult<P, P> {
    let path = top?;
    if !path.absolute() || !path.canonical_directory()? || !root.descends_from(&path) {
        return Err(P::problem("invalid compiler checkout root"));
    }
    Ok(path)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires mode.requires(()), read.requires(()),
    ensures
        exists matches Err(e) ==> out==Err::<Option<L>,E>(e),
        exists==Ok::<bool,E>(false) ==> out==Ok::<Option<L>,E>(None),
        exists==Ok::<bool,E>(true) ==> (
            (out==Ok::<Option<L>,E>(None) && mode.ensures((),Ok(false)))
            || (out matches Err(e) && mode.ensures((),Err(e)))
            || (mode.ensures((),Ok(true)) && read.ensures((),out))),
))]
fn load_workspace<L, E, M: FnOnce() -> Result<bool, E>, R: FnOnce() -> Result<Option<L>, E>>(
    exists: Result<bool, E>,
    mode: M,
    read: R,
) -> Result<Option<L>, E> {
    if !exists? || !mode()? {
        return Ok(None);
    }
    read()
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn all_here<P:LakePath>(dirs:Seq<(P,Vec<String>)>)->bool {
    forall|i:int| 0<=i<dirs.len() ==> (#[trigger] dirs[i]).0.here()
}

spec fn needs_checkout<P:LakePath>(dirs:Seq<(P,Vec<String>)>)->bool {
    exists|i:int| 0<=i<dirs.len() && (#[trigger] dirs[i]).0.has_parent()
}

spec fn normalized_dirs<P:LakePath>(root:&P,base:&P,workspace:&P,dirs:Seq<(P,Vec<String>)>,done:Seq<(P,Vec<String>)>)
    ->PathResult<P,Seq<(P,Vec<String>)>>
    decreases dirs.len()
{
    if dirs.len()==0 { Ok(P::ordered(done)) }
    else { match checked_dir(root,base,workspace,&dirs[0].0) {
        Err(e)=>Err(e),
        Ok(p)=>normalized_dirs(root,base,workspace,dirs.drop_first(),done.push((p,dirs[0].1))),
    }}
}

spec fn checked_layout<P:LakePath>(root:&P,dirs:Seq<(P,Vec<String>)>,base:PathResult<P,P>,
    out:PathResult<P,Option<Layout<P>>>)->bool {
    match base {
        Err(e)=>out==Err::<Option<Layout<P>>,P::Fault>(e),
        Ok(b)=>match root.stripped(&b) {
            Err(e)=>out==Err::<Option<Layout<P>>,P::Fault>(e),
            Ok(work)=>match normalized_dirs(root,&b,&work,dirs,Seq::empty()) {
                Err(e)=>out==Err::<Option<Layout<P>>,P::Fault>(e),
                Ok(groups)=>out matches Ok(Some(layout)) && layout.base==b && layout.workspace==work && layout.patterns@==groups,
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(mode => ensures
    mode.0==all_here(dirs@),mode.1==needs_checkout(dirs@),
))]
fn directory_scope<P: LakePath>(dirs: &[(P, Vec<String>)]) -> (bool, bool) {
    let mut here = true;
    let mut nested = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=dirs.len(),
        here==(forall|j:int| 0<=j<i ==> (#[trigger] dirs@[j]).0.here()),
        nested==(exists|j:int| 0<=j<i && (#[trigger] dirs@[j]).0.has_parent()),
        decreases dirs.len()-i,
    ))]
    while i < dirs.len() {
        let path = &dirs[i].0;
        here = here && path.local_default();
        nested = nested || path.parent_component();
        i += 1;
    }
    (here, nested)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures checked_layout(root,dirs@,selected,out),
    ))]
fn from_base<P: LakePath>(
    root: &P,
    dirs: Vec<(P, Vec<String>)>,
    selected: PathResult<P, P>,
) -> PathResult<P, Option<Layout<P>>> {
    let base = selected?;
    let workspace = root.strip_base(&base)?;
    let mut it = dirs.into_iter();
    let mut patterns = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant selected==Ok::<P,P::Fault>(base), root.stripped(&base)==Ok::<P,P::Fault>(workspace),
                normalized_dirs(root,&base,&workspace,it.remaining(),patterns@)==
                normalized_dirs(root,&base,&workspace,dirs@,Seq::empty()),
            decreases it.remaining().len(),
        ))]
    loop {
        let Some((dir, selectors)) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(normalized_dirs(root,&base,&workspace,dirs@,Seq::empty())==
                    Ok::<Seq<(P,Vec<String>)>,P::Fault>(P::ordered(patterns@)));
            }
            return Ok(Some(Layout {
                base,
                workspace,
                patterns: P::grouped(patterns),
            }));
        };
        let normalized = source_directory(root, &base, &workspace, &dir)?;
        patterns.push((normalized, selectors));
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires forall|s:&str| #[trigger] top.requires((s,)),
        ensures
            all_here(dirs@) ==> out==Ok::<Option<Layout<P>>,P::Fault>(None),
            !all_here(dirs@) && !needs_checkout(dirs@) ==> checked_layout(&root,dirs@,Ok(root),out),
            !all_here(dirs@) && needs_checkout(dirs@) ==> match root.text() {
                None=>out==Err::<Option<Layout<P>>,P::Fault>(P::diagnostic("invalid Lake directory"@)),
                Some(s)=>exists|r:PathResult<P,P>| #[trigger] top.ensures((s,),r)
                    && checked_layout(&root,dirs@,validated_top(&root,r),out),
            },
    ))]
fn resolve_dirs<P: LakePath, T: FnOnce(&str) -> PathResult<P, P>>(
    root: P,
    dirs: Vec<(P, Vec<String>)>,
    top: T,
) -> PathResult<P, Option<Layout<P>>> {
    let (here, nested) = directory_scope(&dirs);
    if here {
        return Ok(None);
    }
    let selected = if nested {
        let Some(name) = root.raw() else {
            return Err(P::problem("invalid Lake directory"));
        };
        checkout_base(&root, top(name))
    } else {
        Ok(root.copy_path())
    };
    from_base(&root, dirs, selected)
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Library<P> {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "srcDir"))]
    src_dir: Option<P>,
    name: String,
    roots: Option<Vec<String>>,
    globs: Option<Vec<String>>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Executable<P> {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "srcDir"))]
    src_dir: Option<P>,
    name: String,
    root: Option<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct LakePackage<P> {
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "srcDir"))]
    src_dir: Option<P>,
    name: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default, rename = "defaultTargets"))]
    defaults: Vec<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "buildDir"))]
    build: Option<P>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    lean_lib: Vec<Library<P>>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    lean_exe: Vec<Executable<P>>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn lib_roots<P>(lib:&Library<P>)->Seq<Seq<char>> {
    match lib.roots {
        None=>seq![lib.name@],
        Some(roots)=>roots.deep_view(),
    }
}
spec fn lib_globs<P>(lib:&Library<P>)->Seq<Seq<char>> {
    match lib.globs {
        None=>Seq::empty(),
        Some(globs)=>globs.deep_view(),
    }
}
spec fn root_patterns(roots:Seq<Seq<char>>)->Seq<Seq<char>> {
    roots.map_values(|r:Seq<char>|r+".*"@)
}
spec fn exe_root<P>(exe:&Executable<P>)->Seq<char> {
    match exe.root {Some(name)=>name@,None=>exe.name@}
}
spec fn configured_dir<P:LakePath>(dir:Option<P>)->P {
    match dir {Some(p)=>p,None=>P::current()}
}
spec fn library_row<P:LakePath>(row:(P,Vec<String>),package:P,lib:&Library<P>)->bool {
    row.0==package.with_dir(&configured_dir(lib.src_dir))
        && row.1.deep_view()==root_patterns(lib_roots(lib))+lib_globs(lib)
}
spec fn exe_row<P:LakePath>(row:(P,Vec<String>),package:P,exe:&Executable<P>)->bool {
    row.0==package.with_dir(&configured_dir(exe.src_dir)) && row.1.deep_view()==seq![exe_root(exe)]
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out@==root@+".*"@))]
fn descendants(root: &String) -> String {
    let mut pattern = root.clone();
    pattern.push_str(".*");
    pattern
}

impl<P> Library<P> {
    // Ownership uses both root prefixes and explicit globs. Only the
    // separate release filter gives explicit globs precedence over roots.
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out.deep_view()==root_patterns(lib_roots(self))+lib_globs(self),
    ))]
    fn selectors(&self) -> Vec<String> {
        let mut patterns = Vec::new();
        if let Some(roots) = &self.roots {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=roots.len(),patterns.len()==i,
                    forall|j:int| 0<=j<i ==> (#[trigger] patterns@[j])@==roots@[j]@+".*"@,
                decreases roots.len()-i,
            ))]
            while i < roots.len() {
                patterns.push(descendants(&roots[i]));
                i += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(patterns.deep_view(),root_patterns(roots.deep_view()));}
        } else {
            patterns.push(descendants(&self.name));
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(patterns.deep_view(),root_patterns(seq![self.name@]));}
        }
        if let Some(globs) = &self.globs {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=globs.len(),
                    patterns.len()==lib_roots(self).len()+i,
                    forall|k:int| 0<=k<lib_roots(self).len() ==> (#[trigger] patterns@[k])@==lib_roots(self)[k]+".*"@,
                    forall|k:int| 0<=k<i ==> (#[trigger] patterns@[lib_roots(self).len()+k])@==globs@[k]@,
                decreases globs.len()-i,
            ))]
            while i < globs.len() {
                patterns.push(globs[i].clone());
                i += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(patterns.deep_view(),root_patterns(lib_roots(self))+globs.deep_view(), k => {
                    if k>=lib_roots(self).len() {
                        let offset = k-lib_roots(self).len();
                        assert(0<=offset<i);
                        assert(patterns@[lib_roots(self).len()+offset]@==globs@[offset]@);
                    }
                });
            }
        }
        patterns
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==configured_dir(*dir)))]
fn configured<P: LakePath>(dir: &Option<P>) -> P {
    match dir {
        Some(path) => path.copy_path(),
        None => P::dot(),
    }
}

impl<P: LakePath> LakePackage<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(rows => ensures
        if self.lean_lib.len()+self.lean_exe.len()==0 {
            rows.len()==1 && rows@[0].0==configured_dir(self.src_dir) && rows@[0].1.len()==0
        } else {
            rows.len()==self.lean_lib.len()+self.lean_exe.len()
            && (forall|i:int| 0<=i<self.lean_lib.len() ==> library_row(#[trigger] rows@[i],configured_dir(self.src_dir),&self.lean_lib@[i]))
            && (forall|i:int| 0<=i<self.lean_exe.len() ==> exe_row(#[trigger] rows@[self.lean_lib.len()+i],configured_dir(self.src_dir),&self.lean_exe@[i]))
        },
    ))]
    fn source_dirs(&self) -> Vec<(P, Vec<String>)> {
        let package = configured(&self.src_dir);
        let mut dirs = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.lean_lib.len(),dirs.len()==i,
                forall|j:int| 0<=j<i ==> library_row(#[trigger] dirs@[j],package,&self.lean_lib@[j]),
            decreases self.lean_lib.len()-i,
        ))]
        while i < self.lean_lib.len() {
            let lib = &self.lean_lib[i];
            dirs.push((
                package.target_dir(&configured(&lib.src_dir)),
                lib.selectors(),
            ));
            i += 1;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant j<=self.lean_exe.len(),dirs.len()==self.lean_lib.len()+j,
                forall|k:int| 0<=k<self.lean_lib.len() ==> library_row(#[trigger] dirs@[k],package,&self.lean_lib@[k]),
                forall|k:int| 0<=k<j ==> exe_row(#[trigger] dirs@[self.lean_lib.len()+k],package,&self.lean_exe@[k]),
            decreases self.lean_exe.len()-j,
        ))]
        while j < self.lean_exe.len() {
            let exe = &self.lean_exe[j];
            let name = match &exe.root {
                Some(name) => name,
                None => &exe.name,
            };
            let mut patterns = Vec::new();
            patterns.push(name.clone());
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(patterns.deep_view(),seq![exe_root(exe)]);}
            dirs.push((package.target_dir(&configured(&exe.src_dir)), patterns));
            #[cfg(verus_keep_ghost)]
            proof! {assert(exe_row(dirs@[self.lean_lib.len()+j],package,exe));}
            j += 1;
        }
        if dirs.len() == 0 {
            dirs.push((package, Vec::new()));
        }
        dirs
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn under_build<P:LakePath>(path:&P,prefix:&P)->PathResult<P,P> {
    let invalid=P::diagnostic("invalid package build directory"@);
    if path.rooted() {Err(invalid)} else {
        match path.parts_of() {
            None=>Err(invalid),
            Some(pieces)=>match normalized(Seq::empty(),pieces) {
                None=>Err(invalid),
                Some(norm)=>match P::joined(norm).stripped(prefix) {
                    Err(e)=>Err(e),
                    Ok(rest)=>if rest.empty() {Ok(P::current())} else {Ok(rest)},
                }
            }
        }
    }
}

spec fn build_directory<P:LakePath>(dir:Seq<char>,build:Option<P>)->PathResult<P,P> {
    let prefix=P::from_text(".lake/build"@);
    under_build(&P::from_text(dir).with_dir(&match build {Some(p)=>p,None=>prefix}),&prefix)
}
}

impl<P: LakePath> LakePackage<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==build_directory(dir@,self.build)))]
    fn output(&self, dir: &str) -> PathResult<P, P> {
        let prefix = P::path_text(".lake/build");
        let build = match &self.build {
            Some(path) => path,
            None => &prefix,
        };
        let path = P::path_text(dir).target_dir(build);
        if path.absolute() {
            return Err(P::problem("invalid package build directory"));
        }
        let Some(pieces) = path.parts() else {
            return Err(P::problem("invalid package build directory"));
        };
        let Some(parts) = normalize_source(Vec::new(), &pieces) else {
            return Err(P::problem("invalid package build directory"));
        };
        let rel = P::join(parts).strip_base(&prefix)?;
        Ok(if rel.empty_path() { P::dot() } else { rel })
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn rooted_name(prefix:Seq<u8>,name:Seq<u8>)->bool {
    name.len()>=prefix.len() && name.take(prefix.len() as int)==prefix
        && (name.len()==prefix.len() || name[prefix.len() as int]==46)
}

spec fn rooted_in(roots:Seq<String>,name:Seq<u8>)->bool {
    exists|k:int| 0<=k<roots.len() && rooted_name(#[trigger] vstd::utf8::encode_utf8(roots[k]@),name)
}

spec fn owns_name<P>(lib:&Library<P>,name:Seq<char>)->bool {
    let bytes=vstd::utf8::encode_utf8(name);
    (match lib.roots {
        None=>rooted_name(vstd::utf8::encode_utf8(lib.name@),bytes),
        Some(roots)=>rooted_in(roots@,bytes),
    }) || match lib.globs {
        None=>false, Some(globs)=>matches_any(globs@,name),
    }
}

spec fn executable<P>(items:Seq<Executable<P>>,name:Seq<char>)->bool {
    exists|i:int| 0<=i<items.len() && exe_root(#[trigger] &items[i])==name
}

spec fn member<P>(items:Seq<Library<P>>,name:Seq<char>)->bool {
    exists|i:int| 0<=i<items.len() && owns_name(#[trigger] &items[i],name)
}
}

// A module prefix must end at a dot boundary. Literal roots need not be
// converted into glob strings on each inspector source lookup.
#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes==rooted_name(prefix.spec_bytes(),name.spec_bytes()),
))]
fn root_member(prefix: &str, name: &str) -> bool {
    let root = prefix.as_bytes();
    let bytes = name.as_bytes();
    let n = root.len();
    bytes.len() >= n
        && crate::publication_policy::equal_bytes(root, &bytes[..n])
        && (bytes.len() == n || bytes[n] == b'.')
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes==rooted_in(roots@,name.spec_bytes()),
))]
fn in_roots(roots: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=roots.len(),
            forall|k:int| 0<=k<i ==> !rooted_name(#[trigger] vstd::utf8::encode_utf8(roots@[k]@),name.spec_bytes()),
        decreases roots.len()-i,
    ))]
    while i < roots.len() {
        if root_member(roots[i].as_str(), name) {
            return true;
        }
        i += 1;
    }
    false
}

impl<P> Library<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures yes==owns_name(self,name@)))]
    fn owns(&self, name: &str) -> bool {
        let rooted = match &self.roots {
            None => root_member(self.name.as_str(), name),
            Some(roots) => in_roots(roots, name),
        };
        rooted
            || match &self.globs {
                None => false,
                Some(globs) => declared(globs, name),
            }
    }
}

impl<P> LakePackage<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
        yes==(executable(self.lean_exe@,name@)||member(self.lean_lib@,name@)),
    ))]
    fn owns(&self, name: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.lean_exe.len(),
                forall|k:int| 0<=k<i ==> exe_root(#[trigger] &self.lean_exe@[k])!=name@,
            decreases self.lean_exe.len()-i,
        ))]
        while i < self.lean_exe.len() {
            let exe = &self.lean_exe[i];
            let root = match &exe.root {
                Some(root) => root,
                None => &exe.name,
            };
            if root.as_str() == name {
                return true;
            }
            i += 1;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant j<=self.lean_lib.len(),!executable(self.lean_exe@,name@),
                forall|k:int| 0<=k<j ==> !owns_name(#[trigger] &self.lean_lib@[k],name@),
            decreases self.lean_lib.len()-j,
        ))]
        while j < self.lean_lib.len() {
            if self.lean_lib[j].owns(name) {
                return true;
            }
            j += 1;
        }
        false
    }
}

// Both the inventory and the worker verify a regular, non-redirected file
// under the selected checkout. The workspace-relative spelling is used only
// after resolving ownership and checking that physical source.
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==checked_file(root,path)))]
fn verify_source<P: LakePath>(root: &P, path: &P) -> PathResult<P, ()> {
    path.clean()?;
    if !root.file(path) || !root.same_file(path)? {
        return Err(path.missing_source());
    }
    Ok(())
}

struct SourcePrefixes<P> {
    direct: P,
    src: P,
    inspector: P,
    interface: P,
    reg: P,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prefix_for<P:LakePath>(dirs:&SourcePrefixes<P>,single:bool,path:&P)->P {
    if single {dirs.direct}
    else if path.under(&dirs.src) {dirs.src}
    else if path.under(&dirs.inspector) {dirs.inspector}
    else if path.under(&dirs.interface) {dirs.interface}
    else {dirs.direct}
}

spec fn located<P:LakePath>(root:&P,dirs:&SourcePrefixes<P>,single:bool,layout:&Option<Layout<P>>,p:P)
    ->PathResult<P,Option<(P,String)>> {
    if !p.extension_lean() || !p.not_lakefile() {Ok(None)}
    else {match layout {
        Some(scope)=>match p.clean_result() {
            Err(e)=>Err(e),
            Ok(())=>match resolve_module(scope.patterns@,&p,None) {
                Err(e)=>Err(e),
                Ok(None)=>Ok(None),
                Ok(Some(name))=>match checked_file(&scope.base,&p) {
                    Err(e)=>Err(e),
                    Ok(())=>Ok(Some((scope.workspace.relative_to(&p),name))),
                }
            }
        },
        None=>match checked_file(root,&p) {
            Err(e)=>Err(e),
            Ok(())=>match prefix_for(dirs,single,&p).stem_of(&p) {
                None=>Err(P::diagnostic("non-UTF8 source"@)),
                Some(name)=>Ok(Some((p,name))),
            }
        }
    }}
}
}

impl<P: LakePath> SourcePrefixes<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==located(root,self,single,layout,p)))]
    fn locate(
        &self,
        root: &P,
        single: bool,
        layout: &Option<Layout<P>>,
        p: P,
    ) -> PathResult<P, Option<(P, String)>> {
        if !lean_source(p.lean_extension(), p.source_name()) {
            return Ok(None);
        }
        if let Some(scope) = layout {
            p.clean()?;
            let Some(name) = scope.module(&p)? else {
                return Ok(None);
            };
            verify_source(&scope.base, &p)?;
            return Ok(Some((scope.workspace.relative(&p), name)));
        }
        verify_source(root, &p)?;
        let prefix = if single {
            &self.direct
        } else if p.descends_from(&self.src) {
            &self.src
        } else if p.descends_from(&self.inspector) {
            &self.inspector
        } else if p.descends_from(&self.interface) {
            &self.interface
        } else {
            &self.direct
        };
        let Some(name) = prefix.stem(&p) else {
            return Err(P::problem("non-UTF8 source"));
        };
        Ok(Some((p, name)))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn scoped_paths<P:LakePath>(scope:&Option<Layout<P>>,out:PathResult<P,Option<(&str,Vec<String>)>>)->bool {
    match scope {
        None=>out==Ok::<Option<(&str,Vec<String>)>,P::Fault>(None),
        Some(layout)=>if layout.workspace.empty() {
            out==Ok::<Option<(&str,Vec<String>)>,P::Fault>(None)
        } else { match layout.base.text() {
            None=>out==Err::<Option<(&str,Vec<String>)>,P::Fault>(P::diagnostic("invalid compiler checkout root"@)),
            Some(base)=>match patterns(&layout.workspace,layout.patterns@,false,Seq::empty()) {
                Err(e)=>out==Err::<Option<(&str,Vec<String>)>,P::Fault>(e),
                Ok(paths)=>out matches Ok(Some((dir,specs))) && dir==base && specs@==paths,
            }
        }}
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures scoped_paths(scope,out)))]
fn inventory_scope<P: LakePath>(
    scope: &Option<Layout<P>>,
) -> PathResult<P, Option<(&str, Vec<String>)>> {
    if let Some(layout) = scope {
        if !layout.workspace.empty_path() {
            let Some(base) = layout.base.raw() else {
                return Err(P::problem("invalid compiler checkout root"));
            };
            return Ok(Some((base, layout.paths(false)?)));
        }
    }
    Ok(None)
}

pub(crate) const INSPECTOR: &str = "tools/lean-inspector";
const INTERFACE: &str = "tools/lean-inspector-interface";
pub(crate) const REG: &str = "tools/lean-inspector-reg";

type HeaderOutput<E> = Result<(bool, Vec<u8>), E>;

#[cfg(verus_keep_ghost)]
verus! {
// Each input line uses the workspace-relative spelling from its own
// inventory row, in exactly the order the caller will zip with the result.
spec fn joined_lines(paths:Seq<&str>)->Seq<char>
    decreases paths.len()
{
    if paths.len()==0 {Seq::empty()} else {(joined_lines(paths.drop_last())+paths.last()@).push('\n')}
}

#[verifier::prophetic]
spec fn header_lines<'a,L:Fn(&String)->Option<&'a str>>(names:Seq<String>,lookup:&L,lines:Seq<char>)->bool {
    exists|paths:Seq<&'a str>| paths.len()==names.len() && #[trigger] joined_lines(paths)==lines &&
        (forall|i:int| 0<=i<names.len() ==> #[trigger] lookup.ensures((&names[i],),Some(paths[i])))
}

#[verifier::prophetic]
spec fn header_reply<T,E,D:FnOnce(&Vec<u8>)->Result<Vec<T>,E>,B:Fn(&'static str)->E>(
    count:usize, reply:HeaderOutput<E>, decode:D, bad:&B, out:Result<Vec<T>,E>
)->bool {
    match reply {
        Err(e)=>out==Err::<Vec<T>,E>(e),
        Ok((success,stdout))=>if !success {
            out matches Err(e) && bad.ensures(("Lean header reader failed",),e)
        } else {
            exists|decoded:Result<Vec<T>,E>| #[trigger] decode.ensures((&stdout,),decoded) &&
            match decoded {
                Err(e)=>out==Err::<Vec<T>,E>(e),
                Ok(readings)=>if 1<=count<=512 && readings.len()==count {out==Ok::<Vec<T>,E>(readings)}
                    else {out matches Err(e) && bad.ensures(("wrong number of Lean headers",),e)},
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|n:&String| #[trigger] lookup.requires((n,)),
        forall|s:&'static str| #[trigger] bad.requires((s,)),
    ensures
        out matches Ok(lines) ==> header_lines(names@,lookup,lines@),
        out matches Err(e) ==> bad.ensures(("missing module source",),e) &&
            exists|j:int| 0<=j<names.len() && #[trigger] lookup.ensures((&names@[j],),None),
))]
fn header_input<'a, L: Fn(&String) -> Option<&'a str>, E, B: Fn(&'static str) -> E>(
    names: &[String],
    lookup: &L,
    bad: &B,
) -> Result<String, E> {
    let mut input = String::new();
    #[cfg(verus_keep_ghost)]
    let mut paths: Ghost<Seq<&'a str>> = verus_exec_expr!(Ghost(Seq::empty()));
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),paths@.len()==i,joined_lines(paths@)==input@,
            forall|j:int| 0<=j<i ==> #[trigger] lookup.ensures((&names@[j],),Some(paths@[j])),
            forall|n:&String| #[trigger] lookup.requires((n,)),
            forall|s:&'static str| #[trigger] bad.requires((s,)),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        let Some(path) = lookup(&names[i]) else {
            return Err(bad("missing module source"));
        };
        input.push_str(path);
        input.push('\n');
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(paths@.push(path).drop_last(),paths@);
            assert(paths@.push(path).last()==path);
            *paths.borrow_mut()=paths@.push(path);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(header_lines(names@,lookup,input@));}
    Ok(input)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|s:&'static str| #[trigger] bad.requires((s,)),
        forall|data:&Vec<u8>| #[trigger] decode.requires((data,)),
    ensures header_reply(count,reply,decode,bad,out),
        out matches Ok(rows) ==> rows.len()==count && 1<=count<=512 && reply.is_ok() && reply->Ok_0.0,
))]
fn read_headers<T, E, D: FnOnce(&Vec<u8>) -> Result<Vec<T>, E>, B: Fn(&'static str) -> E>(
    count: usize,
    reply: HeaderOutput<E>,
    decode: D,
    bad: &B,
) -> Result<Vec<T>, E> {
    let (success, stdout) = reply?;
    if !success {
        return Err(bad("Lean header reader failed"));
    }
    let rows = decode(&stdout)?;
    if !complete(count, rows.len()) {
        return Err(bad("wrong number of Lean headers"));
    }
    Ok(rows)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|n:&String| #[trigger] lookup.requires((n,)),
        forall|msg:&'static str| #[trigger] bad.requires((msg,)),
        forall|data:&Vec<u8>| #[trigger] decode.requires((data,)),
        forall|input:&str,args:[&str;2],cmd:&str| #[trigger] run.requires((cmd,args,input)),
    ensures
        out matches Ok(rows) ==> 1<=rows.len()<=512 && rows.len()==names.len(),
        (out matches Err(e) && bad.ensures(("missing module source",),e) &&
            exists|i:int| 0<=i<names.len() && #[trigger] lookup.ensures((&names@[i],),None))
        || (exists|input:&str,args:[&str;2],reply:HeaderOutput<E>|
            #[trigger] run.ensures(("lean",args,input),reply) &&
            args[0]=="--deps-json" && args[1]=="--stdin" &&
            header_lines(names@,&lookup,input@) && header_reply(names.len(),reply,decode,&bad,out)),
))]
fn query_headers<'a, T, E, L, R, D, B>(
    names: &[String],
    lookup: L,
    run: R,
    decode: D,
    bad: B,
) -> Result<Vec<T>, E>
where
    L: Fn(&String) -> Option<&'a str>,
    R: FnOnce(&str, [&str; 2], &str) -> HeaderOutput<E>,
    D: FnOnce(&Vec<u8>) -> Result<Vec<T>, E>,
    B: Fn(&'static str) -> E,
{
    let input = header_input(names, &lookup, &bad)?;
    let reply = run("lean", ["--deps-json", "--stdin"], &input);
    read_headers(names.len(), reply, decode, &bad)
}

#[cfg_attr(verus_keep_ghost,verus_spec(code =>
    requires forall|data:V| #[trigger] stdout.requires((data,)),
        forall|e:E| #[trigger] stderr.requires((e,)),
    ensures match result {
        Ok((data,_))=>code==0 && stdout.ensures((data,),()),
        Err(e)=>code==1 && stderr.ensures((e,),()),
    },
))]
fn emit<V, P, E, O: FnOnce(V), F: FnOnce(E)>(
    result: Result<(V, P), E>,
    stdout: O,
    stderr: F,
) -> u8 {
    match result {
        Ok((data, _)) => {
            stdout(data);
            0
        }
        Err(err) => {
            stderr(err);
            1
        }
    }
}

// Both std results have already been collected. A failed writer takes
// precedence over a failed child wait, as in the original scoped join.
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out==match write {Err(e)=>Err(e),Ok(())=>wait},
))]
fn joined_output<T, E>(write: Result<(), E>, wait: Result<T, E>) -> Result<T, E> {
    write?;
    wait
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out==match declared {
        Err(e)=>Err(e),
        Ok(Some(dir))=>Ok(dir),
        Ok(None)=>Ok(P::from_text(INTERFACE@)),
    },
))]
fn interface_directory<P: LakePath>(declared: PathResult<P, Option<P>>) -> PathResult<P, P> {
    match declared? {
        Some(dir) => Ok(dir),
        None => Ok(P::path_text(INTERFACE)),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
spec fn manifest_result<P:LakePath,C:FnOnce()->PathResult<P,String>>(
    callback:C,out:PathResult<P,(bool,Option<String>)>)->bool {
    match out {
        Err(e)=>callback.ensures((),Err(e)),
        Ok((archive,manifest))=>!archive && (manifest matches Some(data) && callback.ensures((),Ok(data))),
    }
}

#[verifier::prophetic]
spec fn manifest_selected<P:LakePath,Q:Fn(&str)->PathResult<P,bool>,H:FnOnce()->bool,
    R:FnOnce()->PathResult<P,String>,I:FnOnce()->PathResult<P,String>>(
    planning:bool,pin:&Q,bound:H,register:R,inherit:I,out:PathResult<P,(bool,Option<String>)>)->bool
{
    (out matches Err(e) && pin.ensures(("Meta/tools-release.json",),Err(e)))
    || (pin.ensures(("Meta/tools-release.json",),Ok(true)) &&
        out==Ok::<(bool,Option<String>),P::Fault>((true,None)))
    || (pin.ensures(("Meta/tools-release.json",),Ok(false)) &&
        (if planning {
            (out matches Err(e) && pin.ensures(("Meta/checkpoint-workspace/mise.toml",),Err(e)))
            || (pin.ensures(("Meta/checkpoint-workspace/mise.toml",),Ok(true)) && manifest_result::<P,R>(register,out))
            || (pin.ensures(("Meta/checkpoint-workspace/mise.toml",),Ok(false)) &&
                out==Ok::<(bool,Option<String>),P::Fault>((false,None)))
        } else {
            (bound.ensures((),true) && manifest_result::<P,I>(inherit,out))
            || (bound.ensures((),false) && out==Ok::<(bool,Option<String>),P::Fault>((false,None)))
        }))
}

spec fn package_order(single:bool,bound:bool)->Seq<&'static str> {
    if single {seq!["."]} else if bound {seq![".","Reg",REG]} else {seq![".","Reg",REG,INTERFACE]}
}

#[verifier::prophetic]
spec fn loaded<P:LakePath,L:Fn(&str)->PathResult<P,LakePackage<P>>>(load:&L,dir:&str,row:PackageRow<P>)->bool {
    row.0==dir && load.ensures((dir,),Ok(row.1.0))
    && build_directory(dir@,row.1.0.build)==Ok::<P,P::Fault>(row.1.1)
}

#[verifier::prophetic]
spec fn load_ok<P:LakePath,L:Fn(&str)->PathResult<P,LakePackage<P>>>(load:&L,dir:&str)->bool {
    exists|row:PackageRow<P>| #[trigger] loaded(load,dir,row)
}

#[verifier::prophetic]
spec fn load_failure<P:LakePath,L:Fn(&str)->PathResult<P,LakePackage<P>>>(load:&L,dir:&str,err:P::Fault)->bool {
    load.ensures((dir,),Err(err)) || exists|pkg:LakePackage<P>| #[trigger] load.ensures((dir,),Ok(pkg))
        && build_directory(dir@,pkg.build)==Err::<P,P::Fault>(err)
}
}

// Registration supplies ignored package declarations. Preserve the original
// short-circuits before either registering or inheriting the file manifest.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|name:&str| #[trigger] pin.requires((name,)),
        bound.requires(()),register.requires(()),inherit.requires(()),
    ensures if overlay {
        out==Err::<(bool,Option<String>),P::Fault>(P::diagnostic("Omega workspaces require the overlay planner"@))
    } else {manifest_selected::<P,Q,H,R,I>(planning,pin,bound,register,inherit,out)},
))]
fn inventory_manifest<P: LakePath, Q, H, R, I>(
    overlay: bool,
    planning: bool,
    pin: &Q,
    bound: H,
    register: R,
    inherit: I,
) -> PathResult<P, (bool, Option<String>)>
where
    Q: Fn(&str) -> PathResult<P, bool>,
    H: FnOnce() -> bool,
    R: FnOnce() -> PathResult<P, String>,
    I: FnOnce() -> PathResult<P, String>,
{
    if overlay {
        return Err(P::problem("Omega workspaces require the overlay planner"));
    }
    let archive = pin("Meta/tools-release.json")?;
    let (create, reuse) = inspector_inputs(
        planning,
        archive,
        planning && !archive && pin("Meta/checkpoint-workspace/mise.toml")?,
        bound(),
    );
    let manifest = if create {
        Some(register()?)
    } else if reuse {
        Some(inherit()?)
    } else {
        None
    };
    Ok((archive, manifest))
}

type PackageRow<P> = (&'static str, (LakePackage<P>, P));

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out@==package_order(single,bound)))]
fn package_dirs(single: bool, bound: bool) -> Vec<&'static str> {
    let mut dirs = Vec::new();
    dirs.push(".");
    if !single {
        dirs.push("Reg");
        dirs.push(REG);
        if !bound {
            dirs.push(INTERFACE);
        }
    }
    dirs
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|name:&str| #[trigger] load.requires((name,)),
    ensures
        out matches Ok(rows) ==> rows.len()==package_order(single,bound).len()
            && forall|i:int| 0<=i<rows.len() ==> loaded(load,package_order(single,bound)[i],#[trigger] rows@[i]),
        out matches Err(e) ==> exists|i:int| 0<=i<package_order(single,bound).len() &&
            load_failure::<P,L>(load,#[trigger] package_order(single,bound)[i],e)
            && (forall|k:int| 0<=k<i ==> load_ok::<P,L>(load,#[trigger] package_order(single,bound)[k])),
))]
fn load_packages<P: LakePath, L: Fn(&str) -> PathResult<P, LakePackage<P>>>(
    single: bool,
    bound: bool,
    load: &L,
) -> PathResult<P, Vec<PackageRow<P>>> {
    let dirs = package_dirs(single, bound);
    let mut packages = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant dirs@==package_order(single,bound),i<=dirs.len(),packages.len()==i,
            forall|name:&str| #[trigger] load.requires((name,)),
            forall|j:int| 0<=j<i ==> loaded(load,dirs@[j],#[trigger] packages@[j]),
        decreases dirs.len()-i,
    ))]
    while i < dirs.len() {
        let dir = dirs[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 0<=j<i implies load_ok::<P,L>(load,#[trigger] dirs@[j]) by {
                assert(loaded(load,dirs@[j],packages@[j]));
            }
        }
        let pkg = load(dir)?;
        let build = pkg.output(dir)?;
        packages.push((dir, (pkg, build)));
        i += 1;
    }
    Ok(packages)
}

// Preserve registration -> binding -> package selection -> package reads
// before inventory collection. Each observer sees only the state it needs.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires binding.requires(()),
        forall|a:bool,m:bool,b:bool| #[trigger] choose.requires((a,m,b)),
        forall|s:bool,b:bool| #[trigger] load.requires((s,b)),
    ensures
        manifest matches Err(e) ==> out==Err::<(Option<String>,Option<B>,bool,Packages),E>(e),
        manifest matches Ok((archive,files)) ==> (
            (out matches Err(e) && binding.ensures((),Err(e))) ||
            (exists|bound:Option<B>| #[trigger] binding.ensures((),Ok(bound)) && (
                (out matches Err(e) && choose.ensures((archive,files.is_some(),bound.is_some()),Err(e))) ||
                (exists|single:bool| #[trigger] choose.ensures((archive,files.is_some(),bound.is_some()),Ok(single))
                    && match out {
                        Err(e)=>load.ensures((single,bound.is_some()),Err(e)),
                        Ok((saved,active,mode,packages))=>saved==files && active==bound && mode==single
                            && load.ensures((single,bound.is_some()),Ok(packages)),
                    })))),
))]
fn inventory_packages<B, Packages, E, F, C, L>(
    manifest: Result<(bool, Option<String>), E>,
    binding: F,
    choose: C,
    load: L,
) -> Result<(Option<String>, Option<B>, bool, Packages), E>
where
    F: FnOnce() -> Result<Option<B>, E>,
    C: FnOnce(bool, bool, bool) -> Result<bool, E>,
    L: FnOnce(bool, bool) -> Result<Packages, E>,
{
    let (archive, files) = manifest?;
    let bound = binding()?;
    let single = choose(archive, files.is_some(), bound.is_some())?;
    let packages = load(single, bound.is_some())?;
    Ok((files, bound, single, packages))
}

type Names = std::collections::BTreeSet<String>;

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct ObservedHeader<D> {
    errors: Vec<D>,
    result: Option<Header>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Header {
    imports: Vec<Import>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Import {
    module: String,
}

#[cfg(verus_keep_ghost)]
verus! {
type ModuleName=Seq<char>;
trait SourceIndex:Sized {
    type Fault;
    type Diagnostic;
    spec fn modules(&self)->Set<ModuleName>;
    spec fn release_roots(&self)->Set<ModuleName>;
    spec fn unknown(name:ModuleName)->Self::Fault;
    fn keys(&self)->(r:Vec<&String>) ensures r.deep_view().to_set()==self.modules();
    fn release(&self,name:&String)->(r:bool) ensures r==self.release_roots().contains(name@);
    fn names(rows:&[String])->(r:Names) ensures r.deep_view()==rows.deep_view().to_set();
    fn ordered(keys:&Names)->(r:Vec<&String>) ensures r.deep_view().to_set()==keys.deep_view();
    fn unknown_root(name:&String)->(r:Self::Fault) ensures r==Self::unknown(name@);

    fn store(rows:&mut Imports,name:&String,deps:Names)->(r:()) ensures final(rows).deep_view()==old(rows).deep_view().insert(name@,deps.deep_view());
    fn clone_names(names:&Names)->(r:Names) ensures r.deep_view()==names.deep_view();
    fn no_names(names:&Names)->(r:bool) ensures r==names.deep_view().is_empty();
    fn take_wave(names:&mut Names)->(r:Vec<String>) ensures final(names).deep_view().is_empty(),r.deep_view().to_set()==old(names).deep_view(),r.deep_view().no_duplicates();
    spec fn invalid(name:ModuleName)->Self::Fault;
    spec fn problem(s:ModuleName)->Self::Fault;
    fn known(&self,name:&String)->(r:bool) ensures r==self.modules().contains(name@);
    fn contains(set:&Names,name:&String)->(r:bool) ensures r==set.deep_view().contains(name@);
    fn add(set:&mut Names,name:String)
        ensures final(set).deep_view()==old(set).deep_view().insert(name@);
    fn invalid_header(name:&String)->(r:Self::Fault) ensures r==Self::invalid(name@);
    fn error(message:&'static str)->(r:Self::Fault) ensures r==Self::problem(message@);
}
spec fn dependencies(rows:Seq<Import>)->Set<ModuleName>
    decreases rows.len()
{
    if rows.len()==0 {Set::empty()} else {dependencies(rows.drop_first()).insert(rows[0].module@)}
}

spec fn import_result<I:SourceIndex>(inv:&I,name:&String,reading:ObservedHeader<I::Diagnostic>,out:Result<(Names,Names),I::Fault>)->bool {
    if reading.errors.len()>0 {out==Err::<(Names,Names),I::Fault>(I::invalid(name@))}
    else {match reading.result {
        None=>out==Err::<(Names,Names),I::Fault>(I::problem("missing Lean header"@)),
        Some(header)=>{
            let all=dependencies(header.imports@);
            if all.contains(Seq::empty()) {out==Err::<(Names,Names),I::Fault>(I::problem("empty imported module name"@))}
            else {out matches Ok((local,outside)) &&
                local.deep_view()==all.intersect(inv.modules()) && outside.deep_view()==all.difference(inv.modules())}
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait SourceIndex: Sized {
    type Fault;
    type Diagnostic;
    fn keys(&self) -> Vec<&String>;
    fn release(&self, name: &String) -> bool;
    fn names(rows: &[String]) -> Names;
    fn ordered(keys: &Names) -> Vec<&String>;
    fn unknown_root(name: &String) -> Self::Fault;
    fn store(rows: &mut Imports, name: &String, deps: Names) -> ();
    fn clone_names(names: &Names) -> Names;
    fn no_names(names: &Names) -> bool;
    fn take_wave(names: &mut Names) -> Vec<String>;
    fn known(&self, name: &String) -> bool;
    fn contains(set: &Names, name: &String) -> bool;
    fn add(set: &mut Names, name: String);
    fn invalid_header(name: &String) -> Self::Fault;
    fn error(message: &'static str) -> Self::Fault;
}

// The original wave queue contains only newly discovered local names. A
// dependency may recur in a batch or already belong to the current wave.
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    import_result(inv,name,reading,out),
    out matches Ok((local,outside)) ==> (
        final(seen).deep_view()==old(seen).deep_view().union(local.deep_view()) &&
        final(pending).deep_view()==old(pending).deep_view().union(local.deep_view().difference(old(seen).deep_view())) &&
        local.deep_view().subset_of(inv.modules()) && outside.deep_view().disjoint(inv.modules())),
))]
fn header_imports<I: SourceIndex>(
    inv: &I,
    name: &String,
    reading: ObservedHeader<I::Diagnostic>,
    seen: &mut Names,
    pending: &mut Names,
) -> Result<(Names, Names), I::Fault> {
    if reading.errors.len() != 0 {
        return Err(I::invalid_header(name));
    }
    let mut local = Names::new();
    let mut outside = Names::new();
    let Some(header) = reading.result else {
        return Err(I::error("missing Lean header"));
    };
    let mut it = header.imports.into_iter();
    #[cfg(verus_keep_ghost)]
    let mut handled: Ghost<Set<ModuleName>> = verus_exec_expr!(Ghost(Set::empty()));
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            reading.errors.len()==0,reading.result==Some(header),
            handled@.union(dependencies(it.remaining()))==dependencies(header.imports@),
            !handled@.contains(Seq::empty()),
            local.deep_view()==handled@.intersect(inv.modules()),
            outside.deep_view()==handled@.difference(inv.modules()),
            seen.deep_view()==old(seen).deep_view().union(local.deep_view()),
            pending.deep_view()==old(pending).deep_view().union(local.deep_view().difference(old(seen).deep_view())),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<Import>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(import) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(dependencies(before@)==Set::<ModuleName>::empty());
                vstd::assert_sets_equal!(handled@,dependencies(header.imports@));
            }
            return Ok((local, outside));
        };
        let dep = import.module;
        #[cfg(verus_keep_ghost)]
        proof! {assert(dependencies(before@)==dependencies(it.remaining()).insert(dep@));}
        #[cfg(verus_keep_ghost)]
        proof! {reveal_strlit("");vstd::assert_seqs_equal!(""@,Seq::<char>::empty());}
        if dep.as_str() == "" {
            #[cfg(verus_keep_ghost)]
            proof! {assert(dependencies(header.imports@).contains(Seq::empty()));}
            return Err(I::error("empty imported module name"));
        }
        let internal = inv.known(&dep);
        if discover(internal, I::contains(seen, &dep)) {
            I::add(seen, dep.clone());
            I::add(pending, dep.clone());
        }
        if internal {
            I::add(&mut local, dep);
        } else {
            I::add(&mut outside, dep);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            *handled.borrow_mut()=handled@.insert(dep@);
            vstd::assert_sets_equal!(handled@.union(dependencies(it.remaining())),dependencies(header.imports@));
            vstd::assert_sets_equal!(local.deep_view(),handled@.intersect(inv.modules()));
            vstd::assert_sets_equal!(outside.deep_view(),handled@.difference(inv.modules()));
            vstd::assert_sets_equal!(seen.deep_view(),old(seen).deep_view().union(local.deep_view()));
            vstd::assert_sets_equal!(pending.deep_view(),old(pending).deep_view().union(local.deep_view().difference(old(seen).deep_view())));
        }
    }
}

const TEMPLATE: &str = "LeanInformationAudit.TemplateEnrollment";
#[cfg(verus_keep_ghost)]
verus! {
spec fn defaults<I:SourceIndex>(inv:&I)->Set<ModuleName>{
    inv.modules().filter(|n:ModuleName| inv.release_roots().contains(n)||n==TEMPLATE@)
}
spec fn requested_roots<I:SourceIndex>(inv:&I,requested:&Option<Vec<String>>)->Set<ModuleName>{
    match requested {Some(names)=>names.deep_view().to_set(),None=>defaults(inv)}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|a:&A| #[trigger] text.requires((a,)),
    ensures
        (out==Ok::<Option<Vec<String>>,I::Fault>(None))==(args.len()==0),
        out matches Ok(Some(names)) ==> names.len()==args.len() &&
            forall|i:int| 0<=i<args.len() ==> #[trigger] text.ensures((&args@[i],),Some(names@[i])),
        out matches Err(e) ==> e==I::problem("invalid root"@) &&
            exists|j:int| 0<=j<args.len() && #[trigger] text.ensures((&args@[j],),None),
))]
fn root_args<I: SourceIndex, A, F: Fn(&A) -> Option<String>>(
    args: &[A],
    text: F,
) -> Result<Option<Vec<String>>, I::Fault> {
    if args.len() == 0 {
        return Ok(None);
    }
    let mut names = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=args.len(),args.len()>0,names.len()==i,
            forall|a:&A| #[trigger] text.requires((a,)),
            forall|k:int| 0<=k<i ==> #[trigger] text.ensures((&args@[k],),Some(names@[k])),
        decreases args.len()-i,
    ))]
    while i < args.len() {
        let Some(name) = text(&args[i]) else {
            return Err(I::error("invalid root"));
        };
        names.push(name);
        i += 1;
    }
    Ok(Some(names))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out.deep_view()==defaults(inv)))]
fn release_names<I: SourceIndex>(inv: &I) -> Names {
    let keys = inv.keys();
    let mut roots = Names::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=keys.len(),keys.deep_view().to_set()==inv.modules(),
            roots.deep_view()==keys.deep_view().take(i as int).to_set().intersect(defaults(inv)),
        decreases keys.len()-i,
    ))]
    while i < keys.len() {
        let name = keys[i];
        if default_root(inv.release(name), name.as_str() == TEMPLATE) {
            I::add(&mut roots, name.clone());
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let before=keys.deep_view().take(i as int);
            assert(keys.deep_view().take(i+1)==before.push(name@));
            vstd::assert_sets_equal!(before.push(name@).to_set(),before.to_set().insert(name@), n=>{
                if before.push(name@).contains(n) {
                    let k=choose|k:int| 0<=k<before.len()+1 && before.push(name@)[k]==n;
                    if k<before.len() {assert(before[k]==n);assert(before.contains(n));}
                }
                if before.contains(n) {
                    let k=choose|k:int| 0<=k<before.len() && before[k]==n;
                    assert(before.push(name@)[k]==n);
                }
                assert(before.push(name@)[before.len() as int]==name@);
            });
            assert(keys.deep_view()[i as int]==name@);
            assert(keys.deep_view().contains(name@));
            assert(inv.modules().contains(name@));
            vstd::assert_sets_equal!(roots.deep_view(),before.push(name@).to_set().intersect(defaults(inv)));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(keys.deep_view().take(i as int)==keys.deep_view());
        vstd::assert_sets_equal!(roots.deep_view(),defaults(inv));
    }
    roots
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out.is_ok()==requested_roots(inv,requested).subset_of(inv.modules()),
    out matches Ok(roots) ==> roots.deep_view()==requested_roots(inv,requested),
    out matches Err(e) ==> exists|name:ModuleName| #[trigger] requested_roots(inv,requested).contains(name)
        && !inv.modules().contains(name) && e==I::unknown(name),
))]
fn source_roots<I: SourceIndex>(
    inv: &I,
    requested: &Option<Vec<String>>,
) -> Result<Names, I::Fault> {
    let roots = match requested {
        Some(names) => I::names(names),
        None => release_names(inv),
    };
    let ordered = I::ordered(&roots);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=ordered.len(),ordered.deep_view().to_set()==roots.deep_view(),
            roots.deep_view()==requested_roots(inv,requested),
            forall|j:int| 0<=j<i ==> inv.modules().contains(#[trigger] ordered.deep_view()[j]),
        decreases ordered.len()-i,
    ))]
    while i < ordered.len() {
        let root = ordered[i];
        if !inv.known(root) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(ordered.deep_view()[i as int]==root@);assert(ordered.deep_view().contains(root@));assert(requested_roots(inv,requested).contains(root@));}
            return Err(I::unknown_root(root));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|name:ModuleName| #[trigger] roots.deep_view().contains(name) implies inv.modules().contains(name) by {
            assert(ordered.deep_view().contains(name));
            let j=choose|j:int| 0<=j<ordered.len() && ordered.deep_view()[j]==name;
        }
    }
    Ok(roots)
}

type Imports = std::collections::BTreeMap<String, Names>;
struct HeaderGraph {
    roots: Names,
    graph: Imports,
    external: Imports,
    seen: Names,
    pending: Names,
}

#[cfg(verus_keep_ghost)]
verus! {
type ModuleSet=Set<ModuleName>;
type ImportMap=Map<ModuleName,ModuleSet>;

// Relative to the headers already read, every local node has a path from
// the selected roots. In particular a cycle cannot introduce an unrelated
// component, and dependencies outside the workspace stay out of the queue.
spec fn closed_under(g:ImportMap,roots:ModuleSet,s:ModuleSet)->bool {
    roots.subset_of(s) && forall|k:ModuleName| g.contains_key(k) && s.contains(k) ==> (#[trigger] g[k]).subset_of(s)
}

spec fn discovered(all:ModuleSet,roots:ModuleSet,g:ImportMap,x:ImportMap,seen:ModuleSet)->bool {
    &&& g.dom()==x.dom()
    &&& g.dom().subset_of(seen)
    &&& seen.subset_of(all)
    &&& closed_under(g,roots,seen)
    &&& forall|s:ModuleSet| #[trigger] closed_under(g,roots,s) ==> seen.subset_of(s)
    &&& forall|k:ModuleName| g.contains_key(k) ==> (#[trigger] x[k]).disjoint(all)
}

spec fn scanning(all:ModuleSet,roots:ModuleSet,g:ImportMap,x:ImportMap,seen:ModuleSet,next:ModuleSet,left:ModuleSet)->bool {
    &&& discovered(all,roots,g,x,seen)
    &&& seen==g.dom().union(next).union(left)
    &&& g.dom().disjoint(next.union(left))
    &&& next.disjoint(left)
}

spec fn scanning_wave<I:SourceIndex>(inv:&I,state:&HeaderGraph,left:ModuleSet)->bool {
    scanning(inv.modules(),state.roots.deep_view(),state.graph.deep_view(),state.external.deep_view(),
        state.seen.deep_view(),state.pending.deep_view(),left)
}

proof fn advance_graph(
    all:ModuleSet,roots:ModuleSet,g:ImportMap,x:ImportMap,seen:ModuleSet,next:ModuleSet,
    tail:ModuleSet,key:ModuleName,local:ModuleSet,external:ModuleSet,
)
    requires scanning(all,roots,g,x,seen,next,tail.insert(key)),
        !tail.contains(key),local.subset_of(all),external.disjoint(all),
    ensures
        scanning(all,roots,g.insert(key,local),x.insert(key,external),
            seen.union(local),next.union(local.difference(seen)),tail),
        g.insert(key,local).dom().len()==g.dom().len()+1,
{
    let extended=g.insert(key,local);
    let outside=x.insert(key,external);
    let known=seen.union(local);
    let pending=next.union(local.difference(seen));
    assert(seen.contains(key));
    assert(!g.contains_key(key));
    assert forall|k:ModuleName| extended.contains_key(k) && known.contains(k)
        implies (#[trigger] extended[k]).subset_of(known) by {
        if k!=key {assert(g.contains_key(k));assert(g[k].subset_of(seen));}
    }
    assert forall|k:ModuleName| extended.contains_key(k) implies (#[trigger] outside[k]).disjoint(all) by {
        if k!=key {assert(x[k].disjoint(all));}
    }
    assert forall|s:ModuleSet| #[trigger] closed_under(extended,roots,s) implies known.subset_of(s) by {
        assert forall|k:ModuleName| g.contains_key(k) && s.contains(k) implies (#[trigger] g[k]).subset_of(s)
            by {assert(extended[k]==g[k]);}
        assert(closed_under(g,roots,s));
        assert(seen.subset_of(s));
        assert(s.contains(key));
        assert(extended[key].subset_of(s));
    }
    assert(discovered(all,roots,extended,outside,known));
    vstd::assert_sets_equal!(known,extended.dom().union(pending).union(tail));
}

proof fn next_in_wave(names:Seq<ModuleName>,i:int)
    requires 0<=i<names.len(),names.no_duplicates(),
    ensures names.skip(i).to_set()==names.skip(i+1).to_set().insert(names[i]),
        !names.skip(i+1).to_set().contains(names[i]),
{
    let rest=names.skip(i+1);
    if rest.contains(names[i]) {
        let k=choose|k:int| 0<=k<rest.len() && rest[k]==names[i];
        assert(names[i+1+k]==names[i]);
    }
    vstd::assert_sets_equal!(names.skip(i).to_set(),rest.to_set().insert(names[i]),n=>{
        if names.skip(i).contains(n) {
            let j=choose|j:int| 0<=j<names.skip(i).len() && names.skip(i)[j]==n;
            if j>0 {assert(rest[j-1]==n);assert(rest.contains(n));}
        }
        if rest.contains(n) {
            let k=choose|k:int| 0<=k<rest.len() && rest[k]==n;
            assert(names.skip(i)[k+1]==n);
        }
        assert(names.skip(i)[0]==names[i]);
    });
}
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn per_header_error<I:SourceIndex>(inv:&I,e:I::Fault)->bool {
    e==I::problem("missing Lean header"@) || e==I::problem("empty imported module name"@)
    || exists|n:ModuleName| inv.modules().contains(n) && e==#[trigger] I::invalid(n)
}
}

impl HeaderGraph {
    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires wave.deep_view().no_duplicates(), start+rows.len()<=wave.len(),
            scanning_wave(inv,old(self),wave.deep_view().skip(start as int).to_set()),
        ensures
            out.is_ok() ==> (
                final(self).roots.deep_view()==old(self).roots.deep_view()
                && scanning_wave(inv,final(self),wave.deep_view().skip(start+rows.len()).to_set())
                && final(self).graph.deep_view().dom().len()==old(self).graph.deep_view().dom().len()+rows.len()),
            out matches Err(e) ==> per_header_error(inv,e),
    ))]
    fn apply_batch<I: SourceIndex>(
        &mut self,
        inv: &I,
        wave: &[String],
        start: usize,
        rows: Vec<ObservedHeader<I::Diagnostic>>,
    ) -> Result<(), I::Fault> {
        let mut it = rows.into_iter();
        let mut i = start;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant start<=i,i+it.remaining().len()==start+rows.len(),start+rows.len()<=wave.len(),
                wave.deep_view().no_duplicates(),self.roots.deep_view()==old(self).roots.deep_view(),
                scanning_wave(inv,self,wave.deep_view().skip(i as int).to_set()),
                self.graph.deep_view().dom().len()==old(self).graph.deep_view().dom().len()+i-start,
            decreases it.remaining().len(),
        ))]
        loop {
            let Some(header) = it.next() else {
                return Ok(());
            };
            let name = &wave[i];
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(ImportMap, ImportMap, ModuleSet, ModuleSet)> =
                verus_exec_expr!(Ghost((
                    self.graph.deep_view(),
                    self.external.deep_view(),
                    self.seen.deep_view(),
                    self.pending.deep_view()
                )));
            #[cfg(verus_keep_ghost)]
            proof! {
                next_in_wave(wave.deep_view(),i as int);
                assert(wave.deep_view()[i as int]==name@);
                assert(wave.deep_view().skip(i as int).to_set().contains(name@));
                assert(inv.modules().contains(name@));
            }
            let (local, outside) =
                header_imports(inv, name, header, &mut self.seen, &mut self.pending)?;
            I::store(&mut self.graph, name, local);
            I::store(&mut self.external, name, outside);
            #[cfg(verus_keep_ghost)]
            proof! {
                advance_graph(inv.modules(),self.roots.deep_view(),before@.0,before@.1,before@.2,before@.3,
                    wave.deep_view().skip(i+1).to_set(),name@,local.deep_view(),outside.deep_view());
            }
            i += 1;
        }
    }
}

type HeaderResult<I> =
    Result<Vec<ObservedHeader<<I as SourceIndex>::Diagnostic>>, <I as SourceIndex>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
spec fn reader_batch<I:SourceIndex>(inv:&I,q:&[String])->bool {
    1<=q.len()<=512 && q.deep_view().to_set().subset_of(inv.modules())
}

// The actual reader is query_headers. Its success contract supplies the
// count assumed here for the inventory's JSON and subprocess adapter.
#[verifier::prophetic]
spec fn reads_batches<I:SourceIndex,R:Fn(&[String],&I)->HeaderResult<I>>(inv:&I,read:&R)->bool {
    (forall|q:&[String]| reader_batch(inv,q) ==> #[trigger] read.requires((q,inv))) &&
    (forall|q:&[String],rows:Vec<ObservedHeader<I::Diagnostic>>|
        reader_batch(inv,q) && #[trigger] read.ensures((q,inv),Ok(rows)) ==> rows.len()==q.len())
}

#[verifier::prophetic]
spec fn wave_error<I:SourceIndex,R:Fn(&[String],&I)->HeaderResult<I>>(inv:&I,read:&R,e:I::Fault)->bool {
    per_header_error(inv,e) || exists|q:&[String]| reader_batch(inv,q) && #[trigger] read.ensures((q,inv),Err(e))
}
}

impl HeaderGraph {
    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires reads_batches(inv,read),scanning_wave(inv,old(self),Set::empty()),
            !old(self).pending.deep_view().is_empty(),
        ensures
            out.is_ok() ==> (
                final(self).roots.deep_view()==old(self).roots.deep_view()
                && scanning_wave(inv,final(self),Set::empty())
                && final(self).graph.deep_view().dom().len()>old(self).graph.deep_view().dom().len()),
            out matches Err(e) ==> wave_error(inv,read,e),
    ))]
    fn apply_wave<I: SourceIndex, R: Fn(&[String], &I) -> HeaderResult<I>>(
        &mut self,
        inv: &I,
        read: &R,
    ) -> Result<(), I::Fault> {
        let wave = I::take_wave(&mut self.pending);
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(wave.deep_view().skip(0)==wave.deep_view());
            assert(wave.len()>0);
            vstd::assert_sets_equal!(self.pending.deep_view(),Set::<ModuleName>::empty());
            let done=self.graph.deep_view().dom();
            let left=wave.deep_view().to_set();
            vstd::assert_sets_equal!(self.seen.deep_view(),done.union(self.pending.deep_view()).union(left));
            assert(done.disjoint(self.pending.deep_view().union(left)));
            assert(scanning_wave(inv,self,left));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant reads_batches(inv,read),0<wave.len(),i<=wave.len(),
                self.roots.deep_view()==old(self).roots.deep_view(),
                wave.deep_view().no_duplicates(),
                scanning_wave(inv,self,wave.deep_view().skip(i as int).to_set()),
                self.graph.deep_view().dom().len()==old(self).graph.deep_view().dom().len()+i,
            decreases wave.len()-i,
        ))]
        while i < wave.len() {
            let end = i + batch_size(wave.len() - i);
            let batch = &wave[i..end];
            #[cfg(verus_keep_ghost)]
            proof! {
                let remaining=wave.deep_view().skip(i as int);
                assert forall|n:ModuleName| #[trigger] batch.deep_view().to_set().contains(n) implies inv.modules().contains(n) by {
                    let k=choose|k:int| 0<=k<batch.len() && batch.deep_view()[k]==n;
                    assert(batch@[k]==wave@[i+k]);
                    assert(remaining[k]==n);
                    assert(remaining.contains(n));
                }
                assert(reader_batch(inv,batch));
            }
            let rows = read(batch, inv)?;
            self.apply_batch(inv, &wave, i, rows)?;
            i = end;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(wave.deep_view().skip(i as int).to_set()==Set::<ModuleName>::empty());
            assert(scanning_wave(inv,self,Set::empty()));
        }
        Ok(())
    }
}

// Repeat the published wave loop until the smallest set containing the
// roots and closed under the graph's local imports has been read in full.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires reads_batches(inv,read),
    ensures
        out matches Ok((roots,g,x)) ==> roots.deep_view()==requested_roots(inv,requested)
            && discovered(inv.modules(),roots.deep_view(),g.deep_view(),x.deep_view(),g.deep_view().dom()),
        out matches Err(e) ==> if requested_roots(inv,requested).subset_of(inv.modules()) {
            wave_error(inv,read,e)
        } else {
            exists|n:ModuleName| #[trigger] requested_roots(inv,requested).contains(n)
                && !inv.modules().contains(n) && e==I::unknown(n)
        },
))]
fn scan_headers<I: SourceIndex, R: Fn(&[String], &I) -> HeaderResult<I>>(
    inv: &I,
    requested: &Option<Vec<String>>,
    read: &R,
) -> Result<(Names, Imports, Imports), I::Fault> {
    let roots = source_roots(inv, requested)?;
    let mut state = HeaderGraph {
        graph: Imports::new(),
        external: Imports::new(),
        pending: I::clone_names(&roots),
        seen: I::clone_names(&roots),
        roots,
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(state.graph);
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(state.external);
        vstd::assert_sets_equal!(state.graph.deep_view().dom(),Set::<ModuleName>::empty());
        vstd::assert_sets_equal!(state.external.deep_view().dom(),Set::<ModuleName>::empty());
        assert(discovered(inv.modules(),roots.deep_view(),state.graph.deep_view(),state.external.deep_view(),state.seen.deep_view()));
        vstd::assert_sets_equal!(state.seen.deep_view(),state.graph.deep_view().dom().union(state.pending.deep_view()).union(Set::empty()));
        assert(scanning_wave(inv,&state,Set::empty()));
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant reads_batches(inv,read),state.roots.deep_view()==requested_roots(inv,requested),
            requested_roots(inv,requested).subset_of(inv.modules()),
            scanning_wave(inv,&state,Set::empty()),
        decreases inv.modules().len()-state.graph.deep_view().dom().len(),
    ))]
    while !I::no_names(&state.pending) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(state.graph.deep_view().dom().subset_of(inv.modules()));
            vstd::set_lib::lemma_len_subset(state.graph.deep_view().dom(),inv.modules());
        }
        #[cfg(verus_keep_ghost)]
        let count: Ghost<nat> = verus_exec_expr!(Ghost(state.graph.deep_view().dom().len()));
        state.apply_wave(inv, read)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(state.graph.deep_view().dom().len()>count@);
            assert(state.graph.deep_view().dom().subset_of(inv.modules()));
            vstd::set_lib::lemma_len_subset(state.graph.deep_view().dom(),inv.modules());
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_sets_equal!(state.seen.deep_view(),state.graph.deep_view().dom());}
    Ok((state.roots, state.graph, state.external))
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize, Debug))]
struct InterfaceBinding<P> {
    revision: String,
    source_dir: P,
    config_dir: P,
    build: P,
    sources: Vec<P>,
}

type SourceSet<'a, P> = std::collections::BTreeSet<&'a P>;
#[cfg(verus_keep_ghost)]
verus! {
trait InterfacePath:LakePath + Ord {
    spec fn canonical_path(&self)->PathResult<Self,Self>;
    spec fn parent_of(&self)->Option<Self>;
    spec fn decoded(bytes:Seq<u8>)->PathResult<Self,Self>;
    spec fn reason(bytes:Seq<u8>)->Self::Fault;
    spec fn parsed(bytes:Seq<u8>)->PathResult<Self,InterfaceBinding<Self>>;
    fn real(&self)->(r:PathResult<Self,Self>) ensures r==self.canonical_path();
    fn parent_path(&self)->(r:Option<Self>) ensures r==self.parent_of();
    fn selected_binary(bytes:&Vec<u8>)->(r:PathResult<Self,Self>) ensures r==Self::decoded(bytes@);
    fn inventory_failed(bytes:&Vec<u8>)->(r:Self::Fault) ensures r==Self::reason(bytes@);
    fn decode_binding(bytes:&Vec<u8>)->(r:PathResult<Self,InterfaceBinding<Self>>) ensures r==Self::parsed(bytes@);
    fn first<'a>(&'a self,seen:&mut SourceSet<'a,Self>)->(r:bool)
        ensures r==!old(seen)@.contains(self), final(seen)@==old(seen)@.insert(self);
    spec fn regular_here(&self)->bool;
    fn file_here(&self)->(r:bool) ensures r==self.regular_here();
}
spec fn revision_bytes(b:Seq<u8>)->bool {
    b.len()==40 && forall|i:int| 0<=i<b.len() ==>
        (('0' as u8)<= (#[trigger] b[i]) <=('9' as u8) || ('a' as u8)<=b[i]<=('f' as u8))
}
spec fn declaration<P:InterfacePath>(b:&InterfaceBinding<P>)->PathResult<P,()> {
    if b.source_dir.clean_result().is_err() {b.source_dir.clean_result()}
    else if b.config_dir.clean_result().is_err() {b.config_dir.clean_result()}
    else if b.build.clean_result().is_err() {b.build.clean_result()}
    else if !revision_bytes(vstd::utf8::encode_utf8(b.revision@)) || b.sources.len()==0
        || !b.build.under(&P::from_text("lean-inspector"@)) || b.source_dir.under(&P::from_text(INSPECTOR@))
        {Err(P::diagnostic("invalid Reg interface package"@))}
    else {Ok(())}
}
spec fn member_status<P:InterfacePath>(root:&P,b:&InterfaceBinding<P>,i:int)->PathResult<P,()> {
    let p=b.sources@[i];
    if p.under(&b.source_dir) && p.extension_lean() && p.not_lakefile() && !b.sources@.take(i).contains(p) {
        checked_file(root,&p)
    } else {Err(P::diagnostic("invalid Reg interface source"@))}
}
spec fn config_status<P:InterfacePath>(root:&P,b:&InterfaceBinding<P>)->PathResult<P,()> {
    let dsl=b.config_dir.with_dir(&P::from_text("lakefile.lean"@));
    if dsl.regular_here() {checked_file(root,&dsl)}
    else {checked_file(root,&b.config_dir.with_dir(&P::from_text("lakefile.toml"@)))}
}
spec fn checked_members<P:InterfacePath>(root:&P,b:&InterfaceBinding<P>,n:int)->bool {
    forall|j:int| 0<=j<n ==> #[trigger] member_status(root,b,j)==Ok::<(),P::Fault>(())
}
spec fn binding_status<P:InterfacePath>(root:&P,b:&InterfaceBinding<P>,out:PathResult<P,()>)->bool {
    if declaration(b).is_err() {out==declaration(b)} else {
        (checked_members(root,b,b.sources.len() as int) && out==config_status(root,b))
        || exists|j:int| 0<=j<b.sources.len() && checked_members(root,b,j)
            && (#[trigger] member_status(root,b,j)).is_err() && out==member_status(root,b,j)
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait InterfacePath: LakePath + Ord {
    fn real(&self) -> PathResult<Self, Self>;
    fn parent_path(&self) -> Option<Self>;
    fn selected_binary(bytes: &Vec<u8>) -> PathResult<Self, Self>;
    fn inventory_failed(bytes: &Vec<u8>) -> Self::Fault;
    fn decode_binding(bytes: &Vec<u8>) -> PathResult<Self, InterfaceBinding<Self>>;
    fn first<'a>(&'a self, seen: &mut SourceSet<'a, Self>) -> bool;
    fn file_here(&self) -> bool;
}

impl<P: InterfacePath> InterfaceBinding<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==declaration(self)))]
    fn check_package(&self) -> PathResult<P, ()> {
        self.source_dir.clean()?;
        self.config_dir.clean()?;
        self.build.clean()?;
        if !crate::publication_policy::commit_id(self.revision.as_str().as_bytes())
            || self.sources.is_empty()
            || !self.build.descends_from(&P::path_text("lean-inspector"))
            || self.source_dir.descends_from(&P::path_text(INSPECTOR))
        {
            return Err(P::problem("invalid Reg interface package"));
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures binding_status(root,self,out)))]
    fn check(&self, root: &P) -> PathResult<P, ()> {
        self.check_package()?;
        let mut seen = SourceSet::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.sources.len(),declaration(self).is_ok(),
                checked_members(root,self,i as int),
                forall|p:&P| #[trigger] seen@.contains(p)==self.sources@.take(i as int).contains(*p),
            decreases self.sources.len()-i,
        ))]
        while i < self.sources.len() {
            let source = &self.sources[i];
            if !interface_member(
                source.descends_from(&self.source_dir),
                lean_source(source.lean_extension(), source.source_name()),
                !source.first(&mut seen),
            ) {
                return Err(P::problem("invalid Reg interface source"));
            }
            verify_source(root, source)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(member_status(root,self,i as int).is_ok());
                let prev=self.sources@.take(i as int);
                let next=self.sources@.take(i+1);
                assert(next==prev.push(*source));
                assert forall|p:&P| #[trigger] seen@.contains(p)==next.contains(*p) by {
                    if next.contains(*p) {
                        let j=choose|j:int| 0<=j<next.len() && next[j]==*p;
                        if j<i {assert(prev[j]==*p); assert(prev.contains(*p));}
                    } else if prev.contains(*p) {
                        let j=choose|j:int| 0<=j<prev.len() && prev[j]==*p;
                        assert(next[j]==*p);
                    } else if *source==*p {assert(next[i as int]==*p);}
                }
            }
            i += 1;
        }
        let dsl = self.config_dir.target_dir(&P::path_text("lakefile.lean"));
        let config = if dsl.file_here() {
            dsl
        } else {
            self.config_dir.target_dir(&P::path_text("lakefile.toml"))
        };
        verify_source(root, &config)
    }
}

type InventoryOutput<P> = PathResult<P, (bool, Vec<u8>, Vec<u8>)>;
const INTERFACE_PROFILE: &str = "reg-interface.toml";
const INVENTORY_BIN: &str = "TRURETURING_INTERFACE_INVENTORY";
const INVENTORY_CONFIG: &str = "TRURETURING_REG_CONFIG_DIR";
#[cfg(verus_keep_ghost)]
verus! {
spec fn resolved_binary<P:InterfacePath>(reply:InventoryOutput<P>)->PathResult<P,P> {
    match reply {
        Err(e)=>Err(e),
        Ok((false,_,_))=>Err(P::diagnostic("cannot resolve the Reg inventory"@)),
        Ok((true,stdout,_))=>P::decoded(stdout@),
    }
}
#[verifier::prophetic]
spec fn selected_config<P:InterfacePath,C:Fn(&P,&P,&str)->InventoryOutput<P>>(
    config:P,select:&C,out:PathResult<P,P>)->bool {
    match config.canonical_path() {
        Err(e)=>out==Err::<P,P::Fault>(e),
        Ok(dir)=>match dir.parent_of() {
            None=>out==Err::<P,P::Fault>(P::diagnostic("missing config parent"@)),
            Some(parent)=>exists|reply:InventoryOutput<P>|
                #[trigger] select.ensures((&dir,&parent,INTERFACE_PROFILE),reply) && out==resolved_binary::<P>(reply)
        }
    }
}
#[verifier::prophetic]
spec fn override_value<P:InterfacePath,F:Fn(&str)->Option<P>>(env:&F,key:&str,value:Option<P>)->bool {
    match value {
        Some(path)=>env.ensures((key,),Some(path)) && !path.empty(),
        None=>env.ensures((key,),None) || exists|p:P| #[trigger] env.ensures((key,),Some(p)) && p.empty(),
    }
}
#[verifier::prophetic]
spec fn selected_inventory<P:InterfacePath,F:Fn(&str)->Option<P>,C:Fn(&P,&P,&str)->InventoryOutput<P>>(
    default:P,env:&F,select:&C,out:PathResult<P,P>)->bool {
    (out matches Ok(binary) && override_value(env,INVENTORY_BIN,Some(binary))) ||
    (override_value(env,INVENTORY_BIN,None) && (
        (override_value(env,INVENTORY_CONFIG,None) && selected_config(default,select,out))
        || exists|config:P| #[trigger] override_value(env,INVENTORY_CONFIG,Some(config))
            && selected_config(config,select,out)))
}
spec fn inventory_checked<P:InterfacePath>(root:&P,reply:InventoryOutput<P>,out:PathResult<P,Option<InterfaceBinding<P>>>)->bool {
    match reply {
        Err(e)=>out==Err::<Option<InterfaceBinding<P>>,P::Fault>(e),
        Ok((false,_,stderr))=>out==Err::<Option<InterfaceBinding<P>>,P::Fault>(P::reason(stderr@)),
        Ok((true,stdout,_))=>match P::parsed(stdout@) {
            Err(e)=>out==Err::<Option<InterfaceBinding<P>>,P::Fault>(e),
            Ok(binding)=>match out {
                Err(e)=>binding_status(root,&binding,Err(e)),
                Ok(value)=>value==Some(binding) && binding_status(root,&binding,Ok(())),
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires env.requires((key,)),
    ensures override_value(env,key,out),
))]
fn inventory_override<P: InterfacePath, F: Fn(&str) -> Option<P>>(env: &F, key: &str) -> Option<P> {
    match env(key) {
        Some(value) if !value.empty_path() => Some(value),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires env.requires((INVENTORY_BIN,)),env.requires((INVENTORY_CONFIG,)),
        forall|dir:&P,parent:&P| #[trigger] select.requires((dir,parent,INTERFACE_PROFILE)),
    ensures selected_inventory(default,env,select,out),
))]
fn inventory_binary<
    P: InterfacePath,
    F: Fn(&str) -> Option<P>,
    C: Fn(&P, &P, &str) -> InventoryOutput<P>,
>(
    default: P,
    env: &F,
    select: &C,
) -> PathResult<P, P> {
    if let Some(binary) = inventory_override(env, INVENTORY_BIN) {
        return Ok(binary);
    }
    let config = match inventory_override(env, INVENTORY_CONFIG) {
        Some(value) => value,
        None => default,
    };
    let dir = config.real()?;
    let Some(parent) = dir.parent_path() else {
        return Err(P::problem("missing config parent"));
    };
    let (success, stdout, _) = select(&dir, &parent, INTERFACE_PROFILE)?;
    if !success {
        return Err(P::problem("cannot resolve the Reg inventory"));
    }
    P::selected_binary(&stdout)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures inventory_checked(root,reply,out)))]
fn inventory_reply<P: InterfacePath>(
    root: &P,
    reply: InventoryOutput<P>,
) -> PathResult<P, Option<InterfaceBinding<P>>> {
    let (success, stdout, stderr) = reply?;
    if !success {
        return Err(P::inventory_failed(&stderr));
    }
    let binding = P::decode_binding(&stdout)?;
    binding.check(root)?;
    Ok(Some(binding))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires env.requires((INVENTORY_BIN,)),env.requires((INVENTORY_CONFIG,)),
        forall|dir:&P,parent:&P| #[trigger] select.requires((dir,parent,INTERFACE_PROFILE)),
        forall|binary:&P| #[trigger] run.requires((binary,root)),
    ensures ({
        let default=root.with_dir(&P::from_text(".config/mise/conf.d"@));
        if !default.regular(&P::from_text(INTERFACE_PROFILE@)) {
            out==Ok::<Option<InterfaceBinding<P>>,P::Fault>(None)
        } else {
            (out matches Err(e) && selected_inventory(default,env,select,Err(e)))
            || exists|binary:P,reply:InventoryOutput<P>| selected_inventory(default,env,select,Ok(binary))
                && #[trigger] run.ensures((&binary,root),reply) && inventory_checked(root,reply,out)
        }
    }),
))]
fn interface_input<P, F, C, R>(
    root: &P,
    env: &F,
    select: &C,
    run: &R,
) -> PathResult<P, Option<InterfaceBinding<P>>>
where
    P: InterfacePath,
    F: Fn(&str) -> Option<P>,
    C: Fn(&P, &P, &str) -> InventoryOutput<P>,
    R: Fn(&P, &P) -> InventoryOutput<P>,
{
    let default = root.target_dir(&P::path_text(".config/mise/conf.d"));
    if !default.file(&P::path_text(INTERFACE_PROFILE)) {
        return Ok(None);
    }
    let binary = inventory_binary(default, env, select)?;
    inventory_reply(root, run(&binary, root))
}

// The original manifest reader consumes lines lazily. It only needs the
// component prefix, extension and basename observations for a candidate.
type ManifestRow = (bool, bool, bool);
#[cfg(verus_keep_ghost)]
verus! {
trait ManifestLines {
    spec fn rest(&self)->Seq<ManifestRow>;
    fn observe(&mut self)->(r:Option<ManifestRow>)
        ensures r==if old(self).rest().len()==0 {None} else {Some(old(self).rest()[0])},
            r.is_some() ==> final(self).rest()==old(self).rest().drop_first();
}
spec fn has_input(rows:Seq<ManifestRow>)->bool
    decreases rows.len()
{
    rows.len()!=0 && ((rows[0].0 && rows[0].1 && rows[0].2) || has_input(rows.drop_first()))
}
}
#[cfg(not(verus_keep_ghost))]
trait ManifestLines {
    fn observe(&mut self) -> Option<ManifestRow>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok==has_input(old(lines).rest())))]
fn manifest_input<L: ManifestLines>(lines: &mut L) -> bool {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant has_input(lines.rest())==has_input(old(lines).rest()),
        decreases lines.rest().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {reveal_with_fuel(has_input,2);}
        let Some((inside, extension, source)) = lines.observe() else {
            return false;
        };
        if inside && lean_source(extension, source) {
            return true;
        }
    }
}

const PROFILE_PIN: &str = "Meta/checkpoint-workspace/mise.toml";
const PROFILE_ROOT: &str = "Meta/checkpoint-workspace";
const RUNTIME_FILES: &str = "runtime-files.txt";
#[cfg(verus_keep_ghost)]
verus! {
trait ManifestPath:InterfacePath {
    spec fn decoded_path(bytes:Seq<u8>)->PathResult<Self,Self>;
    spec fn named(&self,name:Seq<char>)->Self;
    spec fn entry_status(&self)->PathResult<Self,bool>;
    spec fn read_text(&self)->PathResult<Self,String>;
    spec fn line_observations(files:Seq<char>)->Seq<ManifestRow>;
    fn decoded_runtime(bytes:&Vec<u8>)->(r:PathResult<Self,Self>) ensures r==Self::decoded_path(bytes@);
    fn sibling(&self,name:&str)->(r:Self) ensures r==self.named(name@);
    fn regular_entry(&self)->(r:PathResult<Self,bool>) ensures r==self.entry_status();
    fn read_manifest(&self)->(r:PathResult<Self,String>) ensures r==self.read_text();
    fn has_source(files:&str)->(r:bool) ensures r==has_input(Self::line_observations(files@));
}
spec fn checked_manifest<P:ManifestPath>(file:P)->PathResult<P,String> {
    match file.entry_status() {
        Err(e)=>Err(e),
        Ok(false)=>Err(P::diagnostic("invalid Inspector file manifest"@)),
        Ok(true)=>match file.read_text() {
            Err(e)=>Err(e),
            Ok(files)=>if has_input(P::line_observations(files@)) {Ok(files)}
                else {Err(P::diagnostic("missing Inspector sources in file manifest"@))}
        }
    }
}
spec fn runtime_manifest<P:ManifestPath>(selection:InventoryOutput<P>)->PathResult<P,String> {
    match selection {
        Err(e)=>Err(e),
        Ok((ok,stdout,_))=>match P::decoded_path(stdout@) {
            Err(e)=>Err(e),
            Ok(path)=>if !ok || !path.rooted() || !path.regular_here() {
                Err(P::diagnostic("cannot resolve the source Inspector runtime"@))
            } else {match path.canonical_path() {
                Err(e)=>Err(e),
                Ok(canonical)=>checked_manifest(canonical.named(RUNTIME_FILES@)),
            }}
        }
    }
}
#[verifier::prophetic]
spec fn registration_result<P:ManifestPath,T,R:FnOnce(&P)->PathResult<P,(bool,T)>,Q:FnOnce(T)->InventoryOutput<P>>(
    root:&P,register:R,select:Q,out:PathResult<P,String>)->bool {
    match checked_file(root,&P::from_text(PROFILE_PIN@)) {
        Err(e)=>out==Err::<String,P::Fault>(e),
        Ok(())=>{
            let profile=root.with_dir(&P::from_text(PROFILE_ROOT@));
            (out matches Err(e) && register.ensures((&profile,),Err(e))) ||
            (exists|t:T| #[trigger] register.ensures((&profile,),Ok((false,t)))
                && out==Err::<String,P::Fault>(P::diagnostic("cannot register the source Inspector workspace"@))) ||
            (exists|t:T,reply:InventoryOutput<P>| #[trigger] register.ensures((&profile,),Ok((true,t)))
                && #[trigger] select.ensures((t,),reply) && out==runtime_manifest::<P>(reply))
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ManifestPath: InterfacePath {
    fn decoded_runtime(bytes: &Vec<u8>) -> PathResult<Self, Self>;
    fn sibling(&self, name: &str) -> Self;
    fn regular_entry(&self) -> PathResult<Self, bool>;
    fn read_manifest(&self) -> PathResult<Self, String>;
    fn has_source(files: &str) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==runtime_manifest::<P>(selection)))]
fn selected_files<P: ManifestPath>(selection: InventoryOutput<P>) -> PathResult<P, String> {
    let (success, stdout, _) = selection?;
    // Unlike the inventory query, the published planner decodes stdout
    // before testing the status. Preserve which failure the caller sees.
    let runtime = P::decoded_runtime(&stdout)?;
    if !success || !runtime.absolute() || !runtime.file_here() {
        return Err(P::problem("cannot resolve the source Inspector runtime"));
    }
    let manifest = runtime.real()?.sibling(RUNTIME_FILES);
    if !manifest.regular_entry()? {
        return Err(P::problem("invalid Inspector file manifest"));
    }
    let files = manifest.read_manifest()?;
    if !P::has_source(&files) {
        return Err(P::problem("missing Inspector sources in file manifest"));
    }
    Ok(files)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires register.requires((&root.with_dir(&P::from_text(PROFILE_ROOT@)),)),
        forall|t:T| #[trigger] select.requires((t,)),
    ensures registration_result(root,register,select,out),
))]
fn registered_files<P: ManifestPath, T, R, Q>(
    root: &P,
    register: R,
    select: Q,
) -> PathResult<P, String>
where
    R: FnOnce(&P) -> PathResult<P, (bool, T)>,
    Q: FnOnce(T) -> InventoryOutput<P>,
{
    let profile = root.target_dir(&P::path_text(PROFILE_ROOT));
    verify_source(root, &P::path_text(PROFILE_PIN))?;
    let (success, context) = register(&profile)?;
    if !success {
        return Err(P::problem("cannot register the source Inspector workspace"));
    }
    selected_files::<P>(select(context))
}

type Collected<P> = std::collections::BTreeSet<P>;
type BundleRow<P, S> = PathResult<
    P,
    (
        <S as BundleRows<P>>::Raw,
        Option<<S as BundleRows<P>>::Body>,
    ),
>;
#[cfg(verus_keep_ghost)]
verus! {
trait BundleRows<P:InterfacePath>:Sized {
    type Raw;
    type Body;
    spec fn rows(&self)->Seq<BundleRow<P,Self>>;
    spec fn owned(path:&Self::Raw)->P;
    spec fn regular(body:&Self::Body)->bool;
    spec fn contents(body:Self::Body,p:&P)->PathResult<P,(String,String)>;
    spec fn changed(p:&P)->P::Fault;
    fn next_row(&mut self)->(r:Option<BundleRow<P,Self>>)
        ensures r==if old(self).rows().len()==0 {None} else {Some(old(self).rows()[0])},
            r.is_some() ==> final(self).rows()==old(self).rows().drop_first();
    fn flags(raw:&Self::Raw,inspector:&P,interface:&P)->(r:(bool,bool,bool))
        ensures r==(Self::owned(raw).extension_lean() && Self::owned(raw).not_lakefile(),
                    Self::owned(raw).under(inspector),Self::owned(raw).under(interface));
    fn own(raw:Self::Raw)->(r:P) ensures r==Self::owned(&raw);
    fn is_file(body:&Self::Body)->(r:bool) ensures r==Self::regular(body);
    fn hashes(body:Self::Body,p:&P)->(r:PathResult<P,(String,String)>) ensures r==Self::contents(body,p);
    fn changed_input(p:&P)->(r:P::Fault) ensures r==Self::changed(p);
    fn record(sources:&mut Collected<P>,p:P)
        ensures final(sources)@==old(sources)@.insert(p);
}
spec fn matches_bundle<P:InterfacePath>(p:P,bound:bool)->bool {
    p.extension_lean() && p.not_lakefile() &&
      (p.under(&P::from_text(INSPECTOR@)) || (!bound && p.under(&P::from_text(INTERFACE@))))
}
spec fn checked_entry<P:InterfacePath,S:BundleRows<P>>(root:&P,p:&P,body:Option<S::Body>)->PathResult<P,()> {
    match checked_file(root,p) {
        Err(e)=>Err(e),
        Ok(())=>match body {
            None=>Ok(()),
            Some(item)=>if !S::regular(&item) {Err(S::changed(p))} else {
                match S::contents(item,p) {
                    Err(e)=>Err(e),
                    Ok((archived,local))=>if archived@==local@ {Ok(())} else {Err(S::changed(p))}
                }
            }
        }
    }
}
spec fn consume<P:InterfacePath,S:BundleRows<P>>(root:&P,bound:bool,rows:Seq<BundleRow<P,S>>,added:Set<P>)
    ->(PathResult<P,()>,Set<P>) decreases rows.len()
{
    if rows.len()==0 {(Ok(()),added)} else {
        match rows[0] {
            Err(e)=>(Err(e),added),
            Ok((raw,body))=>{
                let p=S::owned(&raw);
                if !matches_bundle(p,bound) {consume::<P,S>(root,bound,rows.drop_first(),added)}
                else { match checked_entry::<P,S>(root,&p,body) {
                    Err(e)=>(Err(e),added),
                    Ok(())=>consume::<P,S>(root,bound,rows.drop_first(),added.insert(p))
                }}
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait BundleRows<P: InterfacePath>: Sized {
    type Raw;
    type Body;
    fn next_row(&mut self) -> Option<BundleRow<P, Self>>;
    fn flags(raw: &Self::Raw, inspector: &P, interface: &P) -> (bool, bool, bool);
    fn own(raw: Self::Raw) -> P;
    fn is_file(body: &Self::Body) -> bool;
    fn hashes(body: Self::Body, p: &P) -> PathResult<P, (String, String)>;
    fn changed_input(p: &P) -> P::Fault;
    fn record(sources: &mut Collected<P>, p: P);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==checked_entry::<P,S>(root,p,body)))]
fn check_entry<P: InterfacePath, S: BundleRows<P>>(
    root: &P,
    p: &P,
    body: Option<S::Body>,
) -> PathResult<P, ()> {
    verify_source(root, p)?;
    if let Some(member) = body {
        if !S::is_file(&member) {
            return Err(S::changed_input(p));
        }
        let (archived, local) = S::hashes(member, p)?;
        if archived.as_str() != local.as_str() {
            return Err(S::changed_input(p));
        }
    }
    Ok(())
}

// Preserve streaming traversal: inspect each path before taking ownership
// of a manifest line, and only hash selected, installed regular entries.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures (out,final(sources)@)==consume::<P,S>(root,bound,old(rows).rows(),old(sources)@),
))]
fn read_bundle<P: InterfacePath, S: BundleRows<P>>(
    root: &P,
    sources: &mut Collected<P>,
    bound: bool,
    rows: &mut S,
) -> PathResult<P, ()> {
    let inspector = P::path_text(INSPECTOR);
    let interface = P::path_text(INTERFACE);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant consume::<P,S>(root,bound,old(rows).rows(),old(sources)@)==consume::<P,S>(root,bound,rows.rows(),sources@),
            inspector==P::from_text(INSPECTOR@),interface==P::from_text(INTERFACE@),
        decreases rows.rows().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {reveal_with_fuel(consume,2);}
        let Some(row) = rows.next_row() else {
            return Ok(());
        };
        let (raw, body) = row?;
        let (lean, inside, api) = S::flags(&raw, &inspector, &interface);
        if lean && from_bundle(inside, api, bound) {
            let path = S::own(raw);
            check_entry::<P, S>(root, &path, body)?;
            S::record(sources, path);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn release_digest(s:Seq<u8>)->bool {
    s.len()==64 && forall|i:int| 0<=i<s.len() ==>
        (('0' as u8)<= (#[trigger] s[i]) <=('9' as u8) || ('a' as u8)<=s[i]<=('f' as u8))
}
#[verifier::prophetic]
spec fn source_choice<'a,P:InterfacePath,T,C,R,O,A,M>(
    pinned:bool,manifest:Option<&'a str>,context:C,read:R,open:O,archive:A,lines:M,out:PathResult<P,bool>)->bool
    where R:FnOnce()->PathResult<P,Option<String>>,O:FnOnce(&String)->PathResult<P,(T,String)>,
        A:FnOnce(C,T)->PathResult<P,()>,M:FnOnce(C,&'a str)->PathResult<P,()>
{
    if !pinned {match manifest {
        None=>out==Ok::<bool,P::Fault>(false),
        Some(files)=>match out {
            Ok(used)=>used && lines.ensures((context,files),Ok(())),
            Err(e)=>lines.ensures((context,files),Err(e)),
        }
    }} else {
        (out matches Err(e) && read.ensures((),Err(e))) ||
        (read.ensures((),Ok(None)) && out==Err::<bool,P::Fault>(P::diagnostic("missing release digest"@))) ||
        (exists|sha:String| #[trigger] read.ensures((),Ok(Some(sha))) &&
            if !release_digest(vstd::utf8::encode_utf8(sha@)) {out==Err::<bool,P::Fault>(P::diagnostic("invalid release digest"@))}
            else {
                (out matches Err(e) && open.ensures((&sha,),Err(e))) ||
                (exists|t:T,actual:String| #[trigger] open.ensures((&sha,),Ok((t,actual))) &&
                    if sha@!=actual@ {out==Err::<bool,P::Fault>(P::diagnostic("incorrect release archive"@))}
                    else {match out {
                        Ok(used)=>used && archive.ensures((context,t),Ok(())),
                        Err(e)=>archive.ensures((context,t),Err(e))
                    }})
            })
    }
}
}

// A release pin wins even when a manifest is supplied. Never switch to the
// manifest on an archive error. Opening and hashing precede the first entry.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires read.requires(()),forall|sha:&String| #[trigger] open.requires((sha,)),
        forall|t:T| #[trigger] archive.requires((context,t)),forall|text:&'a str| #[trigger] lines.requires((context,text)),
    ensures source_choice::<P,T,C,R,O,A,M>(pinned,manifest,context,read,open,archive,lines,out),
))]
fn choose_sources<'a, P: InterfacePath, T, C, R, O, A, M>(
    pinned: bool,
    manifest: Option<&'a str>,
    context: C,
    read: R,
    open: O,
    archive: A,
    lines: M,
) -> PathResult<P, bool>
where
    R: FnOnce() -> PathResult<P, Option<String>>,
    O: FnOnce(&String) -> PathResult<P, (T, String)>,
    A: FnOnce(C, T) -> PathResult<P, ()>,
    M: FnOnce(C, &'a str) -> PathResult<P, ()>,
{
    if pinned {
        let Some(sha) = read()? else {
            return Err(P::problem("missing release digest"));
        };
        if !crate::publication_policy::lowercase_hex(sha.as_str().as_bytes(), 64) {
            return Err(P::problem("invalid release digest"));
        }
        let (file, actual) = open(&sha)?;
        if actual.as_str() != sha.as_str() {
            return Err(P::problem("incorrect release archive"));
        }
        archive(context, file)?;
    } else if let Some(files) = manifest {
        lines(context, files)?;
    } else {
        return Ok(false);
    }
    Ok(true)
}

#[cfg(verus_keep_ghost)]
verus! {
// The table view projects package, build and source from each JSON row.
// The adapter receives the package keys returned by load_packages and the
// same NUL-delimited Git response that the original collector consumed.
type SourceTable<P> = Map<ModuleName,(ModuleName,P,P)>;
trait Collection<P:InterfacePath>:Sized {
    type Files;
    type Table;
    spec fn bundled(&self,bound:bool)->PathResult<P,(bool,Collected<P>)>;
    spec fn scope(&self)->PathResult<P,Option<Layout<P>>>;
    spec fn query(&self,args:Seq<Seq<char>>)->PathResult<P,String>;
    spec fn records(listed:Seq<char>)->Set<P>;
    spec fn sorted(paths:Set<P>)->Seq<P>;
    spec fn rest(files:&Self::Files)->Seq<P>;
    spec fn release_patterns(&self)->PathResult<P,Vec<String>>;
    spec fn package(&self,owner:Seq<char>)->(LakePackage<P>,P);
    spec fn table(table:&Self::Table)->SourceTable<P>;
    spec fn ambiguous(name:ModuleName)->P::Fault;
    spec fn missing(name:ModuleName)->P::Fault;
    fn bundle(&self,bound:bool)->(r:PathResult<P,(bool,Collected<P>)>) ensures r==self.bundled(bound);
    fn resolve(&self)->(r:PathResult<P,Option<Layout<P>>>) ensures r==self.scope();
    fn list(&self,args:&[&str])->(r:PathResult<P,String>) ensures r==self.query(args.deep_view());
    fn merge(sources:&mut Collected<P>,paths:&[P])->(r:()) ensures final(sources)@==old(sources)@.union(paths@.to_set());
    fn ordered(sources:Collected<P>,listed:String)->(r:Self::Files) ensures Self::rest(&r)==Self::sorted(sources@.union(Self::records(listed@))),Self::rest(&r).to_set()==sources@.union(Self::records(listed@)),Self::rest(&r).no_duplicates();
    fn take(files:&mut Self::Files)->(r:Option<P>) ensures r==if Self::rest(old(files)).len()==0 {None} else {Some(Self::rest(old(files))[0])},
           r.is_some() ==> Self::rest(final(files))==Self::rest(old(files)).drop_first();
    fn globs(&self)->(r:PathResult<P,Vec<String>>) ensures r==self.release_patterns();
    fn lookup(&self,owner:&str)->(r:&(LakePackage<P>,P)) ensures *r==self.package(owner@);
    fn empty_table()->(r:Self::Table) ensures Self::table(&r)==Map::empty();
    fn write(table:&mut Self::Table,name:&String,package:&str,build:&P,source:&P)->(r:bool) ensures Self::table(final(table))==Self::table(old(table)).insert(name@,(package@,*build,*source)),r==Self::table(old(table)).contains_key(name@);
    fn collision(name:&String)->(r:P::Fault) ensures r==Self::ambiguous(name@);
    fn unresolved(name:&String)->(r:P::Fault) ensures r==Self::missing(name@);
    fn publish(roots:&mut Names,name:String)->(r:()) ensures final(roots).deep_view()==old(roots).deep_view().insert(name@);
    fn includes(roots:&Names,name:&String)->(r:bool) ensures r==roots.deep_view().contains(name@);
    fn same(path:&P,other:&P)->(r:bool) ensures r==(path==other);
}
}
#[cfg(not(verus_keep_ghost))]
trait Collection<P: InterfacePath>: Sized {
    type Files;
    type Table;
    fn bundle(&self, bound: bool) -> PathResult<P, (bool, Collected<P>)>;
    fn resolve(&self) -> PathResult<P, Option<Layout<P>>>;
    fn list(&self, args: &[&str]) -> PathResult<P, String>;
    fn merge(sources: &mut Collected<P>, paths: &[P]) -> ();
    fn ordered(sources: Collected<P>, listed: String) -> Self::Files;
    fn take(files: &mut Self::Files) -> Option<P>;
    fn globs(&self) -> PathResult<P, Vec<String>>;
    fn lookup(&self, owner: &str) -> &(LakePackage<P>, P);
    fn empty_table() -> Self::Table;
    fn write(table: &mut Self::Table, name: &String, package: &str, build: &P, source: &P) -> bool;
    fn collision(name: &String) -> P::Fault;
    fn unresolved(name: &String) -> P::Fault;
    fn publish(roots: &mut Names, name: String) -> ();
    fn includes(roots: &Names, name: &String) -> bool;
    fn same(path: &P, other: &P) -> bool;
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn original_list(single:bool,bundled:bool,bound:bool)->Seq<Seq<char>> {
    let roots=seq!["D5"@,"Reg"@,"src"@,"Trureturing.lean"@];
    if single {seq!["*.lean"@]} else if bundled {roots}
    else if bound {roots.push(INSPECTOR@)} else {roots.push(INSPECTOR@).push(INTERFACE@)}
}
spec fn git_listing(scoped:&Option<(&str,Vec<String>)>,single:bool,bundled:bool,bound:bool)->Seq<Seq<char>> {
    let args=seq!["ls-files"@,"-z"@,"--cached"@,"--others"@,"--exclude-standard"@,"--"@];
    match scoped {
        Some((base,paths))=>seq!["-C"@,base@]+args+paths.deep_view(),
        None=>args+original_list(single,bundled,bound),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(args=> ensures
    args.deep_view()==git_listing(scoped,single,bundled,bound),
))]
fn list_args<'a>(
    scoped: &'a Option<(&'a str, Vec<String>)>,
    single: bool,
    bundled: bool,
    bound: bool,
) -> Vec<&'a str> {
    let mut args = Vec::new();
    if let Some((base, _)) = scoped {
        args.push("-C");
        args.push(*base);
    }
    args.push("ls-files");
    args.push("-z");
    args.push("--cached");
    args.push("--others");
    args.push("--exclude-standard");
    args.push("--");
    if let Some((_, paths)) = scoped {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=paths.len(),args.len()==8+i,
                args.deep_view()==git_listing(scoped,single,bundled,bound).take(8+i),
                git_listing(scoped,single,bundled,bound).len()==8+paths.len(),
                forall|j:int| 0<=j<paths.len() ==> git_listing(scoped,single,bundled,bound)[8+j]==(#[trigger] paths@[j])@,
            decreases paths.len()-i,
        ))]
        while i < paths.len() {
            args.push(paths[i].as_str());
            i += 1;
        }
    } else if single {
        args.push("*.lean");
    } else {
        args.push("D5");
        args.push("Reg");
        args.push("src");
        args.push("Trureturing.lean");
        if !bundled {
            args.push(INSPECTOR);
            if !bound {
                args.push(INTERFACE);
            }
        }
    }
    args
}

// Files are consumed in the native set order. The first duplicate module
// stops collection before later paths and before validating missing roots.
type CollectionResult<P, C> = PathResult<P, (<C as Collection<P>>::Table, Names, P)>;
struct Collector<'a, P: InterfacePath, C: Collection<P>> {
    input: &'a C,
    root: &'a P,
    single: bool,
    layout: Option<Layout<P>>,
    binding: &'a Option<InterfaceBinding<P>>,
    prefixes: SourcePrefixes<P>,
    globs: Option<Vec<String>>,
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn row_owner<P:InterfacePath,C:Collection<P>>(ctx:&Collector<P,C>,p:&P,n:ModuleName)->Seq<char>{
    let reg=ctx.input.package(REG@).0;
    if ctx.single {"."@}
    else if p.under(&ctx.prefixes.inspector) {
        if executable(reg.lean_exe@,n) || member(reg.lean_lib@,n) {REG@} else {INSPECTOR@}
    } else if p.under(&ctx.prefixes.interface) {INTERFACE@}
    else if p.under(&ctx.prefixes.reg) {"Reg"@} else {"."@}
}
spec fn metadata<P:InterfacePath,C:Collection<P>>(ctx:&Collector<P,C>,owner:Seq<char>)->(Seq<char>,P){
    if owner==INSPECTOR@ {("leanInspector"@,P::from_text("lean-inspector/producer"@))}
    else if owner==INTERFACE@ && ctx.binding.is_some() {("leanInspectorInterface"@,ctx.binding.unwrap().build)}
    else { let pkg=ctx.input.package(owner); (pkg.0.name@,pkg.1) }
}
spec fn published<P:InterfacePath,C:Collection<P>>(ctx:&Collector<P,C>,p:&P,n:ModuleName)->bool {
    match ctx.globs {
        Some(globs)=>matches_any(globs@,n),
        None=>p.under(&P::from_text("D5"@)) || p.under(&P::from_text("Reg"@)) || *p==P::from_text("Trureturing.lean"@)
    }
}
spec fn absent_root(globs:Seq<String>,roots:Set<ModuleName>)->Option<ModuleName>
    decreases globs.len()
{
    if globs.len()==0 {None}
    else if !wildcard(vstd::utf8::encode_utf8(globs[0]@)) && !roots.contains(globs[0]@) {Some(globs[0]@)}
    else {absent_root(globs.drop_first(),roots)}
}
spec fn check_patterns<P:InterfacePath,C:Collection<P>>(globs:&Option<Vec<String>>,roots:Set<ModuleName>)->PathResult<P,()> {
    match globs {
        Some(items)=>match absent_root(items@,roots) {Some(n)=>Err(C::missing(n)),None=>Ok(())},
        None=>Ok(())
    }
}
spec fn module_rows<P:InterfacePath,C:Collection<P>>(ctx:&Collector<P,C>,paths:Seq<P>,table:SourceTable<P>,roots:Set<ModuleName>)
    ->PathResult<P,(SourceTable<P>,Set<ModuleName>)>
    decreases paths.len()
{
    if paths.len()==0 {match check_patterns::<P,C>(&ctx.globs,roots) {
        Err(e)=>Err(e),Ok(())=>Ok((table,roots))
    }} else {
        match located(ctx.root,&ctx.prefixes,ctx.single,&ctx.layout,paths[0]) {
            Err(e)=>Err(e),
            Ok(None)=>module_rows(ctx,paths.drop_first(),table,roots),
            Ok(Some((p,name)))=>if table.contains_key(name@) {Err(C::ambiguous(name@))}
            else {
                let data=metadata(ctx,row_owner(ctx,&p,name@));
                module_rows(ctx,paths.drop_first(),table.insert(name@,(data.0,data.1,p)),
                    if published(ctx,&p,name@) {roots.insert(name@)} else {roots})
            }
        }
    }
}
spec fn table_result<P:InterfacePath,C:Collection<P>>(out:CollectionResult<P,C>,ctx:&Collector<P,C>,paths:Seq<P>)->bool {
    let rows=module_rows(ctx,paths,Map::empty(),Set::empty());
    match out {
        Err(e)=>rows==Err::<(SourceTable<P>,Set<ModuleName>),P::Fault>(e),
        Ok((table,roots,dir))=>rows==Ok::<(SourceTable<P>,Set<ModuleName>),P::Fault>((C::table(&table),roots.deep_view()))
            && dir==if ctx.binding.is_some() {ctx.binding.unwrap().config_dir} else {P::from_text(INTERFACE@)},
    }
}
}

impl<P: InterfacePath, C: Collection<P>> Collector<'_, P, C> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out@==row_owner(self,p,name@)))]
    fn package_owner(&self, p: &P, name: &String) -> &'static str {
        if self.single {
            "."
        } else if p.descends_from(&self.prefixes.inspector) {
            if self.input.lookup(REG).0.owns(name.as_str()) {
                REG
            } else {
                INSPECTOR
            }
        } else if p.descends_from(&self.prefixes.interface) {
            INTERFACE
        } else if p.descends_from(&self.prefixes.reg) {
            "Reg"
        } else {
            "."
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(repeated => ensures
        repeated==C::table(old(table)).contains_key(name@),
        C::table(final(table))==C::table(old(table)).insert(name@,(metadata(self,owner@).0,metadata(self,owner@).1,*p)),
    ))]
    fn row(&self, table: &mut C::Table, owner: &str, p: &P, name: &String) -> bool {
        if owner == INSPECTOR {
            return C::write(
                table,
                name,
                "leanInspector",
                &P::path_text("lean-inspector/producer"),
                p,
            );
        }
        if owner == INTERFACE {
            if let Some(binding) = self.binding {
                return C::write(table, name, "leanInspectorInterface", &binding.build, p);
            }
        }
        let (package, build) = self.input.lookup(owner);
        C::write(table, name, package.name.as_str(), build, p)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures yes==published(self,p,name@)))]
    fn selected(&self, p: &P, name: &String) -> bool {
        if let Some(globs) = &self.globs {
            declared(globs, name.as_str())
        } else {
            p.descends_from(&P::path_text("D5"))
                || p.descends_from(&P::path_text("Reg"))
                || C::same(p, &P::path_text("Trureturing.lean"))
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==check_patterns::<P,C>(&self.globs,roots.deep_view())))]
    fn check_roots(&self, roots: &Names) -> PathResult<P, ()> {
        if let Some(globs) = &self.globs {
            let mut i = 0;
            #[cfg(verus_keep_ghost)]
            proof! {assert(globs@.skip(0)==globs@);}
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant self.globs==Some(*globs),i<=globs.len(),absent_root(globs@,roots.deep_view())==absent_root(globs@.skip(i as int),roots.deep_view()),
                decreases globs.len()-i,
            ))]
            while i < globs.len() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    reveal_with_fuel(absent_root,2);
                    assert(globs@.skip(i as int)[0]==globs@[i as int]);
                    assert(globs@.skip(i as int).drop_first()==globs@.skip(i+1));
                }
                let glob = &globs[i];
                if !glob_suffix(glob.as_str().as_bytes()) && !C::includes(roots, glob) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        reveal_with_fuel(absent_root,2);
                        assert(!wildcard(vstd::utf8::encode_utf8(glob@)));
                        assert(absent_root(globs@.skip(i as int),roots.deep_view())==Some(glob@));
                        assert(absent_root(globs@,roots.deep_view())==Some(glob@));
                    }
                    return Err(C::unresolved(glob));
                }
                i += 1;
            }
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures table_result(out,self,C::rest(old(files)))))]
    fn collect_rows(&self, files: &mut C::Files) -> CollectionResult<P, C> {
        let mut modules = C::empty_table();
        let mut release_roots = Names::new();
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(release_roots.deep_view(),Set::<ModuleName>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant module_rows(self,C::rest(old(files)),Map::empty(),Set::empty())
                ==module_rows(self,C::rest(files),C::table(&modules),release_roots.deep_view()),
            decreases C::rest(files).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof! {reveal_with_fuel(module_rows,2);}
            let Some(path) = C::take(files) else {
                self.check_roots(&release_roots)?;
                let config = match self.binding {
                    Some(binding) => Some(binding.config_dir.copy_path()),
                    None => None,
                };
                return Ok((modules, release_roots, interface_directory(Ok(config))?));
            };
            let Some((p, name)) =
                self.prefixes
                    .locate(self.root, self.single, &self.layout, path)?
            else {
                continue;
            };
            let owner = self.package_owner(&p, &name);
            if self.row(&mut modules, owner, &p, &name) {
                return Err(C::collision(&name));
            }
            if self.selected(&p, &name) {
                C::publish(&mut release_roots, name);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn collection_prefixes<P:InterfacePath>(binding:&Option<InterfaceBinding<P>>)->SourcePrefixes<P> {
    SourcePrefixes {
        direct:P::from_text(""@),src:P::from_text("src"@),inspector:P::from_text(INSPECTOR@),
        interface:if binding.is_some(){binding.unwrap().source_dir}else{P::from_text(INTERFACE@)},reg:P::from_text("Reg"@),
    }
}
spec fn starting_paths<P:InterfacePath,C:Collection<P>>(input:&C,single:bool,binding:&Option<InterfaceBinding<P>>)
    ->PathResult<P,(bool,Set<P>)> {
    let bound=binding.is_some();
    let extras=if bound {binding.unwrap().sources@.to_set()} else {Set::empty()};
    if single {Ok((false,if bound {Set::empty().union(extras)} else {Set::empty()}))}
    else {match input.bundled(bound) {
        Err(e)=>Err(e),
        Ok((bundled,paths))=>Ok((bundled,if bound {paths@.union(extras)} else {paths@})),
    }}
}
spec fn from_listing<P:InterfacePath,C:Collection<P>>(
    input:&C,root:&P,single:bool,binding:&Option<InterfaceBinding<P>>,layout:Option<Layout<P>>,
    sources:Set<P>,listed:PathResult<P,String>,out:CollectionResult<P,C>
)->bool {
    match listed {
        Err(e)=>out==Err::<(C::Table,Names,P),P::Fault>(e),
        Ok(names)=>{
            let paths=C::sorted(sources.union(C::records(names@)));
            let globs=if single {match input.release_patterns() { Ok(rows)=>Ok(Some(rows)), Err(e)=>Err(e) }} else {Ok(None)};
            match globs {
                Err(e)=>out==Err::<(C::Table,Names,P),P::Fault>(e),
                Ok(patterns)=>table_result(out,&Collector{input,root,single,layout,binding,prefixes:collection_prefixes(binding),globs:patterns},paths),
            }
        }
    }
}
spec fn expected_listing<P:InterfacePath>(layout:&Option<Layout<P>>,single:bool,bundled:bool,bound:bool)->PathResult<P,Seq<Seq<char>>> {
    let standard=git_listing(&None,single,bundled,bound);
    match layout {
        None=>Ok(standard),
        Some(l)=>if l.workspace.empty() {Ok(standard)} else {match l.base.text() {
            None=>Err(P::diagnostic("invalid compiler checkout root"@)),
            Some(dir)=>match patterns(&l.workspace,l.patterns@,false,Seq::empty()) {
                Err(e)=>Err(e),
                Ok(paths)=>Ok(seq!["-C"@,dir@]+seq!["ls-files"@,"-z"@,"--cached"@,"--others"@,"--exclude-standard"@,"--"@]+paths.map_values(|s:String|s@)),
            }
        }}
    }
}
spec fn assembled<P:InterfacePath,C:Collection<P>>(input:&C,root:&P,single:bool,binding:&Option<InterfaceBinding<P>>,out:CollectionResult<P,C>)->bool {
    match starting_paths(input,single,binding) {
        Err(e)=>out==Err::<(C::Table,Names,P),P::Fault>(e),
        Ok((bundled,sources))=>match if single {input.scope()} else {Ok(None)} {
            Err(e)=>out==Err::<(C::Table,Names,P),P::Fault>(e),
            Ok(layout)=>match expected_listing(&layout,single,bundled,binding.is_some()) {
                Err(e)=>out==Err::<(C::Table,Names,P),P::Fault>(e),
                Ok(args)=>from_listing(input,root,single,binding,layout,sources,input.query(args),out),
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    match out {
        Err(e)=>starting_paths(input,single,binding)==Err::<(bool,Set<P>),P::Fault>(e),
        Ok((bundled,paths))=>starting_paths(input,single,binding)==Ok::<(bool,Set<P>),P::Fault>((bundled,paths@))
    },
))]
fn initial_sources<P: InterfacePath, C: Collection<P>>(
    input: &C,
    single: bool,
    binding: &Option<InterfaceBinding<P>>,
) -> PathResult<P, (bool, Collected<P>)> {
    let (bundled, mut sources) = if single {
        (false, Collected::new())
    } else {
        input.bundle(binding.is_some())?
    };
    if let Some(binding) = binding {
        C::merge(&mut sources, &binding.sources);
    }
    Ok((bundled, sources))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures assembled(input,root,single,binding,out),
))]
fn assemble_inventory<P: InterfacePath, C: Collection<P>>(
    input: &C,
    root: &P,
    single: bool,
    binding: &Option<InterfaceBinding<P>>,
) -> CollectionResult<P, C> {
    let (bundled, sources) = initial_sources(input, single, binding)?;
    let layout = if single { input.resolve()? } else { None };
    let scope = inventory_scope(&layout)?;
    let args = list_args(&scope, single, bundled, binding.is_some());
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some((_,paths))=&scope {
            vstd::assert_seqs_equal!(paths.deep_view(), paths@.map_values(|s:String|s@));
        }
        assert(expected_listing(&layout,single,bundled,binding.is_some())==Ok::<Seq<Seq<char>>,P::Fault>(args.deep_view()));
    }
    let listed = input.list(&args)?;
    let mut files = C::ordered(sources, listed);
    let globs = if single { Some(input.globs()?) } else { None };
    let interface = match binding {
        Some(b) => b.source_dir.copy_path(),
        None => P::path_text(INTERFACE),
    };
    let prefixes = SourcePrefixes {
        direct: P::path_text(""),
        src: P::path_text("src"),
        inspector: P::path_text(INSPECTOR),
        interface,
        reg: P::path_text("Reg"),
    };
    let ctx = Collector {
        input,
        root,
        single,
        layout,
        binding,
        prefixes,
        globs,
    };
    ctx.collect_rows(&mut files)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use flate2::read::GzDecoder;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsString,
        fs,
        io::{self, Seek, Write},
        path::{Component, Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    pub(crate) use super::{INSPECTOR, REG};

    type Package = LakePackage<PathBuf>;
    impl Package {
        // verus-boundary de8019470c59ea932f91f0d253327b8348ebb7558ca7ce71dae834e9bfc2b0fc Read and decode the selected directory's lakefile.toml through serde.
        fn load(dir: &str) -> Result<Self> {
            Ok(toml::from_str(&fs::read_to_string(
                Path::new(dir).join("lakefile.toml"),
            )?)?)
        }

        // verus-boundary 27a6c57e3c22a0e9bcaba10e3e10b96bb44af32c909d24afb9286a0befe2fa24 Project the first matching TOML declarations for each default target and collect the verified release_patterns slices into the original ordered set.
        fn release_globs(&self) -> Result<Names> {
            let mut globs = Names::new();
            for target in &self.defaults {
                let lib = self
                    .lean_lib
                    .iter()
                    .find(|lib| &lib.name == target)
                    .map(|l| (l.globs.as_deref(), l.roots.as_deref()));
                let exe = lib
                    .is_none()
                    .then(|| self.lean_exe.iter().find(|exe| &exe.name == target))
                    .flatten()
                    .map(|e| e.root.as_ref().map(std::slice::from_ref));
                let patterns = release_patterns(std::slice::from_ref(target), lib, exe)
                    .ok_or_else(|| format!("unknown default Lake target: {target}"))?;
                globs.extend(patterns.iter().cloned());
            }
            Ok(globs)
        }
    }

    #[cfg(test)]
    #[test]
    fn single_package_preserves_overlay_and_pin_failures() {
        assert_eq!(
            interface_directory::<PathBuf>(Ok(None)).unwrap(),
            Path::new(INTERFACE)
        );
        assert_eq!(
            interface_directory::<PathBuf>(Ok(Some("other".into()))).unwrap(),
            Path::new("other")
        );
        assert_eq!(
            interface_directory::<PathBuf>(Err("broken binding".into()))
                .unwrap_err()
                .to_string(),
            "broken binding"
        );
        let absent = |_: &str| Ok::<bool, &str>(false);
        assert_eq!(
            single_package(false, false, false, &absent, &|| false),
            Ok(true)
        );
        for (archive, manifest, binding) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            assert_eq!(
                single_package(
                    archive,
                    manifest,
                    binding,
                    &|_| Err("unexpected read"),
                    &|| panic!("legacy")
                ),
                Ok(false)
            );
        }
        let present = |name: &str| {
            if name == "Reg/lakefile.toml" {
                Ok(true)
            } else {
                Err("unexpected read")
            }
        };
        assert_eq!(
            single_package(false, false, false, &present, &|| panic!("legacy")),
            Ok(false)
        );
        assert_eq!(
            single_package(false, false, false, &absent, &|| true),
            Ok(false)
        );
        let invalid = |name: &str| {
            if name == "tools/lean-inspector-reg/lakefile.toml" {
                Err("invalid pin")
            } else {
                Ok(false)
            }
        };
        assert_eq!(
            single_package(false, false, false, &invalid, &|| panic!("legacy")),
            Err("invalid pin")
        );
    }

    #[cfg(test)]
    #[test]
    fn release_roots_follow_default_lake_targets() {
        // A target label need not name a module. An explicit glob is still
        // the entry point when the library declares an empty roots array.
        let mut package: Package = toml::from_str(
            r#"
            name = "example"
            defaultTargets = ["One", "Two", "App", "Direct", "Nested", "Empty"]
            [[lean_lib]]
            name = "One"
            roots = []
            globs = ["Lib.Entry"]
            [[lean_lib]]
            name = "Two"
            roots = ["Lib.Root"]
            [[lean_lib]]
            name = "Direct"
            [[lean_lib]]
            name = "Nested"
            globs = ["A.*", "B.+"]
            [[lean_lib]]
            name = "Empty"
            roots = []
            [[lean_lib]]
            name = "NotSelected"
            [[lean_exe]]
            name = "App"
            root = "Main"
        "#,
        )
        .unwrap();
        // Inventory owns descendants of declared library roots, but only the
        // executable entry point. Empty root arrays never imply the label.
        for name in [
            "Lib.Entry",
            "Lib.Root.Sub",
            "Direct.More",
            "B.X",
            "NotSelected",
            "Main",
        ] {
            assert!(package.owns(name), "{name}");
        }
        for name in [
            "One",
            "Empty",
            "App",
            "B",
            "Main.More",
            "Lib.Entry.Sub",
            "Lib.Rooted",
        ] {
            assert!(!package.owns(name), "{name}");
        }
        let globs = package.release_globs().unwrap();
        assert!(matches_glob("代数.*", "代数.群"));
        assert!(!matches_glob("代数.+", "代数"));
        assert!(!matches_glob("代数.*", "代数系"));
        assert!(!matches_glob("Lib.Root", "Lib.Root.More"));
        assert_eq!(package.output(".").unwrap(), Path::new("."));
        let selected = |name| globs.iter().any(|glob| matches_glob(glob, name));
        for name in ["Lib.Entry", "Lib.Root", "Main", "Direct", "A", "A.X", "B.X"] {
            assert!(selected(name), "{name}");
        }
        for name in [
            "One",
            "Two",
            "Lib.Entry.X",
            "B",
            "AB",
            "App",
            "Empty",
            "NotSelected",
        ] {
            assert!(!selected(name), "{name}");
        }
        package.defaults.push("Missing".into());
        assert_eq!(
            package.release_globs().unwrap_err().to_string(),
            "unknown default Lake target: Missing"
        );
    }

    // verus-boundary be18a7c653994e938f3410e07c743c168c739ff85f30b4eab730182edbf7e8f4 Supply native component kind, empty path and UTF-8 line observations to acceptable_path.
    pub(crate) fn clean_path(p: &Path) -> Result<()> {
        acceptable_path(
            p.as_os_str().is_empty(),
            p.components().all(|c| matches!(c, Component::Normal(_))),
            p.to_str().is_some_and(|s| !s.contains(['\r', '\n'])),
            || format!("invalid source path {}", p.display()).into(),
        )
    }

    // verus-boundary 319792454a52f4a3a7cbfcc254bdb9663579b97e958def0401f0e631f062f3e4 Project the native extension and file name observations for lean_source.
    fn lean_file(path: &Path) -> bool {
        lean_source(
            path.extension().is_some_and(|v| v == "lean"),
            path.file_name().is_some_and(|v| v != "lakefile.lean"),
        )
    }

    // verus-boundary bc0f0922ebf898a59c0f300b496ea0f74049cb2510307846e4165da14b22ab92 Stream the std reader to sha2 via io::copy, propagate its read error and format the digest as lowercase hexadecimal.
    pub(crate) fn digest(mut reader: impl io::Read) -> Result<String> {
        let mut hash = Sha256::new();
        io::copy(&mut reader, &mut hash)?;
        Ok(format!("{:x}", hash.finalize()))
    }

    // verus-boundary d5191ccba316d3d2e4f952be4f792716632899d85554a69203f9d42a834df1d4 Supply clean_path, filesystem regular file and canonical path observations to real_file.
    pub(crate) fn installed(root: &Path, p: &Path) -> Result<()> {
        real_file(
            clean_path(p),
            || root.join(p).is_file(),
            || Ok(root.join(p).canonicalize()? == root.join(p)),
            || format!("missing or redirected source {}", p.display()).into(),
        )
    }

    type Binding = InterfaceBinding<PathBuf>;
    impl InterfacePath for PathBuf {
        // verus-boundary 37a73166981794bf8ddc1563b5a9a17886274f576fd26397c81dc1e339ced9e5 Expose the canonical native configuration path or its filesystem error.
        fn real(&self) -> PathResult<Self, Self> {
            Ok(self.canonicalize()?)
        }
        // verus-boundary 4c92ec0df450cd1fa6c6678c638f778f364f63106b3dbc5f269593fcf15a3796 Observe the native parent component of the canonical configuration path.
        fn parent_path(&self) -> Option<Self> {
            self.as_path().parent().map(Path::to_owned)
        }
        // verus-boundary 232f49c96cf58ad6ca79f6237a9177270798d21f5d5b4351d1dbebc0dc89573f Decode the native selector stdout as UTF-8 with trailing LF bytes removed.
        fn selected_binary(bytes: &Vec<u8>) -> PathResult<Self, Self> {
            Ok(PathBuf::from(
                std::str::from_utf8(bytes)?.trim_end_matches('\n'),
            ))
        }
        // verus-boundary 3ca34e6e7ab227872eef0a0ebb8c40c25a43a00a2d99c57cc517dd1737e4fb84 Format the native inventory stderr in the existing error message.
        fn inventory_failed(bytes: &Vec<u8>) -> Self::Fault {
            format!("Reg inventory failed: {}", String::from_utf8_lossy(bytes)).into()
        }
        // verus-boundary 013e47014aa4ea2856191902c40221fd90dc3b329bea8b5db522049d593b6a60 Decode the original JSON inventory with serde and propagate parse errors.
        fn decode_binding(bytes: &Vec<u8>) -> PathResult<Self, InterfaceBinding<Self>> {
            Ok(serde_json::from_slice(bytes)?)
        }
        // verus-boundary da8b8e762dc2b8f2e0fb0bb85d6f6bdafac8818c92b81c148b02731ff3a056b2 Insert one native borrowed path in BTreeSet and return its original insertion flag.
        fn first<'a>(&'a self, seen: &mut SourceSet<'a, Self>) -> bool {
            seen.insert(self)
        }
        // verus-boundary 104b2471a6ff3a6345b294d6810c28f195b681d74a0bdf8091d948e580d9a406 Observe whether the given file is present relative to the process working directory.
        fn file_here(&self) -> bool {
            self.is_file()
        }
    }

    // verus-boundary f7e88187799bf14e09eee60c5a53730792c88f526d1421a6d0db2d38ab436762 Project the native binding result and its config_dir field to interface_directory, preserving lookup errors.
    pub(crate) fn interface_config(root: &Path) -> Result<PathBuf> {
        interface_directory(interface_binding(root).map(|binding| binding.map(|b| b.config_dir)))
    }

    // verus-boundary a476d1e54f74781a93b018c510af07583844a1707ee14b3b5f397ac3b983fd0b Build the original mise command with the chosen profile and native configuration paths.
    fn inventory_query(dir: &PathBuf, parent: &PathBuf, profile: &str) -> Command {
        let mut cmd = Command::new("mise");
        cmd.arg("-C")
            .arg(dir)
            .args([
                "which",
                "trureturing-interface-inventory",
                "--tool",
                "http:trureturing-interface-inventory",
            ])
            .env("MISE_OVERRIDE_CONFIG_FILENAMES", profile)
            .env("MISE_CEILING_PATHS", parent);
        cmd
    }

    // verus-boundary ab7533ca39144809a63a93e0251aad3fa830431bf7f38bd05b3f9d25d295aaef Collect the native process status, stdout and stderr, propagating spawn errors.
    fn inventory_process(command: &mut Command) -> InventoryOutput<PathBuf> {
        let result = command.output()?;
        Ok((result.status.success(), result.stdout, result.stderr))
    }

    // verus-boundary 2bcb254d44fd8a7faab4cbae92354832c4d8073744098f4db7df4c175d892003 Supply native environment and command adapters to interface_input with the checkout root.
    fn interface_binding(root: &Path) -> Result<Option<Binding>> {
        interface_input(
            &root.to_owned(),
            &|name| env::var_os(name).map(PathBuf::from),
            &|dir, parent, profile| inventory_process(&mut inventory_query(dir, parent, profile)),
            &|binary, root| inventory_process(Command::new(binary).arg(root)),
        )
    }

    // verus-boundary bb14c821e95bc4ddf3f0e2247aee75752f063a150eb7b1e281d6a06ec572277f Read symlink metadata and expose regular file, absence or filesystem error to single_package.
    fn regular_pin(path: &str) -> Result<bool> {
        match fs::symlink_metadata(path) {
            Ok(m) if m.is_file() => Ok(true),
            Ok(_) => Err(format!("invalid release pin {path}").into()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    impl ManifestLines for std::str::Lines<'_> {
        // verus-boundary 0d0fb82783f4d804c92298d054dc6b695b683661c595b82021f7c6ad9d1f32df Observe one native str::lines item and project its path prefix, extension and basename.
        fn observe(&mut self) -> Option<ManifestRow> {
            self.next().map(|s| {
                let p = Path::new(s);
                (
                    p.starts_with(INSPECTOR),
                    p.extension().is_some_and(|v| v == "lean"),
                    p.file_name().is_some_and(|v| v != "lakefile.lean"),
                )
            })
        }
    }

    impl ManifestPath for PathBuf {
        // verus-boundary 3f32954db3269f6ed22f121c0823bde339216938dd58bc98554f77f86d4cf9e2 Decode the selected native runtime path as UTF-8 with the original trim_end.
        fn decoded_runtime(bytes: &Vec<u8>) -> PathResult<Self, Self> {
            Ok(std::str::from_utf8(bytes)?.trim_end().into())
        }
        // verus-boundary f270735c242166b7755eb954b98e7af4de62a90842d7242e83c12dc8a6d8bc20 Replace the native file name with the supplied component.
        fn sibling(&self, name: &str) -> Self {
            self.with_file_name(name)
        }
        // verus-boundary 2777f8cfa60cb8eedd910482e6c90231ee0df9739faafa27344546ad0d5e1607 Observe the filesystem entry type without following symbolic links.
        fn regular_entry(&self) -> PathResult<Self, bool> {
            Ok(self.symlink_metadata()?.is_file())
        }
        // verus-boundary a38a128f743eda134cafc70b0bac7ca5654a4d799fd9af94f79f45f70ec59d36 Return the UTF-8 file contents or the native read error.
        fn read_manifest(&self) -> PathResult<Self, String> {
            Ok(fs::read_to_string(self)?)
        }
        // verus-boundary e2ef669f434001287fcc8e47072eeed44bd1c1507e91d0fb84b966a2d8a3b9bf Feed the native str::lines iterator into the verified manifest_input loop without collecting or copying its text.
        fn has_source(files: &str) -> bool {
            manifest_input(&mut files.lines())
        }
    }

    const TOOL: &str = "http:trureturing-compiled-judge-runtime";
    const DRIVER: &str = "trureturing-compiled-judge-runtime";
    struct PlanCommands<'a> {
        root: &'a Path,
        profile: PathBuf,
        trusted: OsString,
    }
    impl<'a> PlanCommands<'a> {
        // verus-boundary 40dfd50210462253b1bd9c6d59680848d11d2a4bf16f6274ad1bd1f26c2494e0 Join the two original trusted configuration paths with the native platform separator.
        fn new(root: &'a Path, profile: &Path) -> Result<Self> {
            let trusted = env::join_paths([profile, &root.join(".config/mise/conf.d")])?;
            Ok(Self {
                root,
                profile: profile.to_owned(),
                trusted,
            })
        }
        // verus-boundary b18eac35899c76f6d40900920e5b6bad994b4eca4a8cf45c726df6e99499823e Build the original mise process environment and remove the inherited runtime variables.
        fn mise(&self) -> Command {
            let mut cmd = Command::new("mise");
            cmd.env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
                .env("MISE_TRUSTED_CONFIG_PATHS", &self.trusted)
                .env("MISE_CEILING_PATHS", self.root.join("Meta"))
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .env_remove("TRURETURING_CACHE_RUNTIME_HOST")
                .env_remove("TRURETURING_CACHE_RUNTIME_PACKAGE")
                .env_remove("TRURETURING_CACHE_RUNTIME_FILES");
            cmd
        }
        // verus-boundary 72a53cb231e810a8d4d85988c9d1c523d9760c6581ae5db591e3ec80c1e25040 Construct the native registration command with its original arguments and stdout sink.
        fn register(&self) -> Command {
            let mut cmd = self.mise();
            cmd.arg("-C")
                .arg(&self.profile)
                .args(["exec", TOOL, "--", DRIVER, "--host-root"])
                .arg(self.root)
                .arg("register-workspace")
                .stdout(Stdio::null());
            cmd
        }
        // verus-boundary d62f753b6c544160a072ecc504a995cf8b35b43abb64c4ee30101308efaf111f Construct the original native runtime selection command.
        fn select(&self) -> Command {
            let mut cmd = self.mise();
            cmd.args(["-q", "-C"])
                .arg(&self.profile)
                .args(["which", "--tool", TOOL, DRIVER]);
            cmd
        }
    }

    // verus-boundary d95c8ecb9b477b89c2917a66ff8fef98374b4165883ffa3f1168a2f59e8a5119 Supply the two native process callbacks to registered_files and expose the status and captured streams.
    fn plan_files(root: &Path) -> Result<String> {
        registered_files(
            &root.to_owned(),
            |profile| {
                let commands = PlanCommands::new(root, profile)?;
                Ok((commands.register().status()?.success(), commands))
            },
            |commands| inventory_process(&mut commands.select()),
        )
    }

    type BundleArchive<'a> = tar::Entries<'a, GzDecoder<fs::File>>;
    enum NativeRows<'a> {
        Archive(&'a Path, BundleArchive<'a>),
        Manifest(std::str::Lines<'a>),
    }
    impl<'a> BundleRows<PathBuf> for NativeRows<'a> {
        type Raw = std::borrow::Cow<'a, Path>;
        type Body = (&'a Path, tar::Entry<'a, GzDecoder<fs::File>>);
        // verus-boundary 4e4a31fef5ca6d5aa24a771601c43462fb19c462cd5623598916af7251d8cec0 Expose the next native tar entry and owned path or the next borrowed manifest line, preserving stream errors.
        fn next_row(&mut self) -> Option<BundleRow<PathBuf, Self>> {
            use std::borrow::Cow;
            match self {
                Self::Archive(cwd, entries) => entries.next().map(|item| {
                    let member = item?;
                    let path = member.path()?.into_owned();
                    Ok((Cow::Owned(path), Some((*cwd, member))))
                }),
                Self::Manifest(lines) => lines
                    .next()
                    .map(|line| Ok((Cow::Borrowed(Path::new(line)), None))),
            }
        }
        // verus-boundary 8a9e3152a594345850419e993664628b58142b6b2a292d3d8e2d03ce4223bda7 Project lean_file and native path prefix observations for the two supplied roots.
        fn flags(p: &Self::Raw, inspector: &PathBuf, interface: &PathBuf) -> (bool, bool, bool) {
            (
                lean_file(p),
                p.starts_with(inspector),
                p.starts_with(interface),
            )
        }
        // verus-boundary 507c9d996629cf0bce2e4c034fde2f73647f5d83bd2fc90d93d54684e770a082 Materialize an accepted Cow<Path> as an owned native path.
        fn own(raw: Self::Raw) -> PathBuf {
            raw.into_owned()
        }
        // verus-boundary 4853545c62c7a5df3f4e5382c6b21898ec35319669927a8937fbe3b2f7de310b Observe the tar header entry type using tar::EntryType::is_file.
        fn is_file(body: &Self::Body) -> bool {
            body.1.header().entry_type().is_file()
        }
        // verus-boundary ac05ff93b60d92c893c0d79ae2604abca794cd0bcd294034bc78cb71a13cbce5 Stream the archive member and the on-disk member through digest in order and propagate native read errors.
        fn hashes((cwd, member): Self::Body, p: &PathBuf) -> Result<(String, String)> {
            Ok((digest(member)?, digest(fs::File::open(cwd.join(p))?)?))
        }
        // verus-boundary 6fc2bd78fbf7860ab278b59e8dbae691d6169a3e9ee90eeb3e90661424c98b7a Format the original changed-input diagnostic for a native path.
        fn changed_input(p: &PathBuf) -> Box<dyn Error> {
            format!("changed Inspector input {}", p.display()).into()
        }
        // verus-boundary 9c13c502e5a23d69d93bf8f2de91e88cbcf82c74c261d2c08e0615b65c3f17a1 Insert the accepted path into the original BTreeSet.
        fn record(sources: &mut Collected<PathBuf>, p: PathBuf) {
            sources.insert(p);
        }
    }

    // verus-boundary dcd99b7adf09298e0001f22166e66e0d67db57ace60c1346a68782fe9f29cc3d Provide the process working directory and the supplied native checkout to inspect_at.
    fn inspector_sources(
        root: &Path,
        sources: &mut BTreeSet<PathBuf>,
        bound: bool,
        manifest: Option<&str>,
    ) -> Result<bool> {
        // Keep the release pin, tarball and member comparison relative to
        // cwd. Installed-file validation is relative to the checkout root.
        inspect_at(Path::new(""), &root.to_owned(), sources, bound, manifest)
    }

    // verus-boundary bf0eb8e3283676e64bb60d8830377151cc3c850f6eac291644c1471285ebd0a9 Supply the original JSON pin, tar stream, file reads and line iterator to choose_sources and read_bundle.
    fn inspect_at(
        cwd: &Path,
        root: &PathBuf,
        sources: &mut BTreeSet<PathBuf>,
        bound: bool,
        manifest: Option<&str>,
    ) -> Result<bool> {
        let pin = cwd.join("Meta/tools-release.json");
        choose_sources::<PathBuf, _, _, _, _, _, _>(
            pin.is_file(),
            manifest,
            sources,
            || {
                let release: Value = serde_json::from_slice(&fs::read(pin)?)?;
                Ok(release["sha256"].as_str().map(str::to_owned))
            },
            |sha| {
                let file = fs::File::open(cwd.join(format!("build/tools-releases/{sha}.tar.gz")))?;
                let actual = digest(&file)?;
                Ok((file, actual))
            },
            |sources, mut file| {
                file.rewind()?;
                let mut archive = tar::Archive::new(GzDecoder::new(file));
                read_bundle(
                    root,
                    sources,
                    bound,
                    &mut NativeRows::Archive(cwd, archive.entries()?),
                )
            },
            |sources, files| {
                read_bundle(
                    root,
                    sources,
                    bound,
                    &mut NativeRows::Manifest(files.lines()),
                )
            },
        )
    }

    type SourceRoots = Layout<PathBuf>;
    impl LakePath for PathBuf {
        type Fault = Box<dyn Error>;
        // verus-boundary 7b67457107f57722ae10bccc868262181fd5689421b9ba71c497bb7e5a5236db Convert a supplied UTF-8 directory string to a native std PathBuf.
        fn path_text(s: &str) -> Self {
            PathBuf::from(s)
        }
        // verus-boundary be3e3a8eb0daa7cbe9f14c31151227c0de069109a376b931f25d738ce5d7048b Observe whether the native std OsStr path is empty.
        fn empty_path(&self) -> bool {
            self.as_os_str().is_empty()
        }
        // verus-boundary 8c7ce6b136b3738308cfae89d773e2cb78e11aa3d46f913be7c8597cb543c3bf Represent the current directory by the standard dot path.
        fn dot() -> Self {
            PathBuf::from(".")
        }
        // verus-boundary 35fe0e3ddc9083e0fec4d3be181dd307908b0a37e529bf3780c921921fd7a46c Join two native paths with std PathBuf semantics.
        fn target_dir(&self, dir: &Self) -> Self {
            self.join(dir)
        }
        // verus-boundary 22f63a2e9eb15e211bd575842399ed4d863ac01dae944eeca94ab5792114657f Report std Path equality with the current directory or empty spelling.
        fn local_default(&self) -> bool {
            self == Path::new(".") || self.as_os_str().is_empty()
        }
        // verus-boundary a8c58710b6b61a66b8fc186aaa56979197f248d01e332292033437a72000c1b0 Observe std ParentDir component presence.
        fn parent_component(&self) -> bool {
            self.components().any(|c| c == Component::ParentDir)
        }
        // verus-boundary 2ea4b8c46df9ea718a442498bddfb47e047e8b0e64fef9f4ee6c28d77ef24e29 Observe std Path absoluteness.
        fn absolute(&self) -> bool {
            self.is_absolute()
        }
        // verus-boundary c7917a740d1261045adb41fc4cdcd9e826b2afb427c8d32e995c84a99c65bb2a Compare the native canonical path with its spelling and propagate filesystem errors.
        fn canonical_directory(&self) -> std::result::Result<bool, Self::Fault> {
            Ok(self.canonicalize()? == *self)
        }
        // verus-boundary 9b1a3586532cbb82a3974a05eb455ce2a4faf029421cfdd71ec4bff3c02531d8 Observe component-wise prefix membership using std Path.
        fn descends_from(&self, base: &Self) -> bool {
            self.starts_with(base)
        }
        // verus-boundary 7b159587f61fe21b1de00887d253293ef42b37cb85e8494554ae0495ace7f4b3 Project the native prefix removal result including its std error.
        fn strip_base(&self, base: &Self) -> std::result::Result<Self, Self::Fault> {
            Ok(self.strip_prefix(base)?.to_owned())
        }
        // verus-boundary eb0d3d86d60c3ef4352856fcdcc4901506eb29cea0266845f9adf9796b702037 Clone the native path.
        fn copy_path(&self) -> Self {
            self.clone()
        }
        // verus-boundary 83c7d9959f1d7e514b7367c91c3bc3699d9e2592f9ab422ea872b634741fd511 Append one std path component to the current path.
        fn append_component(&mut self, part: &str) {
            self.push(part);
        }
        // verus-boundary 7c70d55352e2a5496669df2262faa6564aeca0b998bbe9c857e68f67f160a778 Query std symlink metadata for one path component.
        fn link(&self) -> bool {
            self.is_symlink()
        }
        // verus-boundary 8be90b736be4d14ff6aa1c0d98bbe17b4737f3df20d71b0b90fdcd16189d3661 Query directory metadata under the native checkout.
        fn directory(&self, dir: &Self) -> bool {
            self.join(dir).is_dir()
        }
        // verus-boundary d63715da00c6e9a09602cdf6bcee2abadaf8f4db0f866fef8e194afbde96f7c2 Compare the filesystem canonical directory to the normalized checkout path, retaining IO errors.
        fn same_directory(
            &self,
            dir: &Self,
            base: &Self,
            normalized: &Self,
        ) -> std::result::Result<bool, Self::Fault> {
            Ok(self.join(dir).canonicalize()? == base.join(normalized))
        }
        // verus-boundary aed713a19fd8b4fd9818cc8d5577bf467be34eb449d742008ce836aa8acfd5cd Collect native path keys and their concatenated values in std BTreeMap order.
        fn grouped(entries: Vec<(Self, Vec<String>)>) -> Vec<(Self, Vec<String>)> {
            let mut dirs = BTreeMap::<PathBuf, Vec<String>>::new();
            for (dir, selectors) in entries {
                dirs.entry(dir).or_default().extend(selectors);
            }
            dirs.into_iter().collect()
        }
        // verus-boundary bf397ab8b0d389c4ac0b7b45a5675d4b853a2eeb46f5605fc2be0cb79a06d332 Use std Path strip_prefix and extension removal to project a relative Lean filename as dotted UTF-8 text.
        fn stem(&self, file: &Self) -> Option<String> {
            file.strip_prefix(self)
                .ok()?
                .with_extension("")
                .to_str()
                .map(|s| s.replace('/', "."))
        }
        // verus-boundary 2bba0e91f041d5cc929312106d3590beb59de12c39319fe1f6494fcfebd25acb Format the colliding std path in the original diagnostic.
        fn ambiguous(&self) -> Self::Fault {
            format!("ambiguous module source: {}", self.display()).into()
        }
        // verus-boundary 45775c9619a47d4cbb1b6d8e1cb026ed6b1681f489191c7be4c9faaeb4c57b1e Project two component paths sharing one checkout into a workspace-relative PathBuf using their common OsStr prefix.
        fn relative(&self, path: &Self) -> Self {
            let common = self.iter().zip(path).take_while(|(a, b)| a == b).count();
            let mut out = PathBuf::new();
            out.extend(self.iter().skip(common).map(|_| ".."));
            out.extend(path.iter().skip(common));
            out
        }
        // verus-boundary b497eea21991b7b41d29faf705cc88828405f33b3dae342a0b3d8d62e78bc2ea Observe the leading std ParentDir component.
        fn outer(&self) -> bool {
            self.starts_with("..")
        }
        // verus-boundary 6eaa3964b1fa982e1ef06d1eeaf366c9400e932b011bcd0361af2449f2da21be Append the original Lean wildcard and convert the std path to UTF-8.
        fn pathspec(&self) -> Option<String> {
            self.join("*.lean").to_str().map(str::to_owned)
        }
        // verus-boundary b0892a6f7b2a6720b87f93a6dbbba444fa2050127648a0a6b8a2830e375f46b4 Borrow UTF-8 from a native std path.
        fn raw(&self) -> Option<&str> {
            self.to_str()
        }
        // verus-boundary b6764061257c46da0c9d70c278c901653a6085d907fba5831269e2fdf1408cc3 Project the component iterator of a normalized std prefix to borrowed UTF-8.
        fn parts(&self) -> Option<Vec<&str>> {
            self.iter().map(|p| p.to_str()).collect()
        }
        // verus-boundary a5a78e37cd5bf54b5695c94f12f8696b5efda9d44c6415e1a9468766123e0756 Split a UTF-8 relative source path on slash without removing empty components.
        fn split(raw: &str) -> Vec<&str> {
            raw.split('/').collect()
        }
        // verus-boundary f9860c1168d1798ba1ff038b85af4d984e3bc01591724f46271476ba256bce66 Collect normalized path components into a native PathBuf.
        fn join(parts: Vec<&str>) -> Self {
            parts.into_iter().collect()
        }
        // verus-boundary 8057da509c970cf485c05abf8ff33ee485479a5816b326b1581d092bdded68c2 Observe std Path extension equality with lean.
        fn lean_extension(&self) -> bool {
            self.as_path().extension().is_some_and(|v| v == "lean")
        }
        // verus-boundary 64c7749e607e2cb1dc9985617409965ff4e8383650867d9f40b68a277fdeb871 Observe the std file name and distinguish the Lake configuration.
        fn source_name(&self) -> bool {
            self.file_name().is_some_and(|v| v != "lakefile.lean")
        }
        // verus-boundary b62550828d084f34f8547328807129162de8ce0932274179bbb9da0d148c71cd Convert the supplied static diagnostic to a boxed std error.
        fn problem(s: &'static str) -> Self::Fault {
            s.into()
        }
        // verus-boundary 20248f65e401b17e536b35e02ce642089ed416dbe02643dbc2a904fb28d41984 Format the module name in the source diagnostic.
        fn wrong_source(name: &str) -> Self::Fault {
            format!("invalid compiler source for {name}").into()
        }
        // verus-boundary 94a537b6d11e3db585ed7aaed2723ffe64250c8f8077cd04b489656824c19013 Supply std path component and UTF-8 observations through clean_path to acceptable_path.
        fn clean(&self) -> std::result::Result<(), Self::Fault> {
            clean_path(self)
        }
        // verus-boundary 22f2e4540bc3e1b58b9a99196963002382f8861f65076bf4bac5f110c90eabcb Observe std is_file under the authorized base.
        fn file(&self, p: &Self) -> bool {
            self.join(p).is_file()
        }
        // verus-boundary 150e7d7d59c1fe457359e256b181b357d98841016470f0a926d12d4d788b2b7b Compare the filesystem canonical path with the requested absolute path and propagate IO errors.
        fn same_file(&self, p: &Self) -> std::result::Result<bool, Self::Fault> {
            let expected = self.join(p);
            Ok(expected.canonicalize()? == expected)
        }
        // verus-boundary 53700cd493aeae2f3ca75ecb076e4940f2ae9bbca123c4c2b9fb7565cc312385 Format the source path for a missing or redirected file.
        fn missing_source(&self) -> Self::Fault {
            format!("missing or redirected source {}", self.display()).into()
        }
    }

    impl SourceRoots {
        // verus-boundary 823f81616947e602e060cbe98e60b1188e7f8e5778ee8949690bd25ef1f67bec Supply native paths, BTreeMap grouping and git rev-parse output to source_dirs and resolve_dirs, preserving the original Git error.
        fn resolve(
            root: &Path,
            pkg: &Package,
            git: &impl Fn(&[&str]) -> Result<String>,
        ) -> Result<Option<Self>> {
            resolve_dirs(
                root.to_owned(),
                PathBuf::grouped(pkg.source_dirs()),
                |name| {
                    let top = git(&["-C", name, "rev-parse", "--show-toplevel"])?;
                    Ok(PathBuf::from(top.trim_end_matches('\n')))
                },
            )
        }
    }

    // verus-boundary 9882e014e45fdfa27398c650e698f3de0d6a8082b98671eeb8df1c185c1b9afc Pass try_exists, overlay metadata, TOML IO and canonical cwd observations to load_workspace, single_package and SourceRoots::resolve.
    fn workspace_sources(root: &Path) -> Result<Option<SourceRoots>> {
        let file = root.join("lakefile.toml");
        load_workspace(
            file.try_exists().map_err(Into::into),
            || {
                Ok(single_package(
                    root.join("Meta/tools-release.json").try_exists()?,
                    false,
                    false,
                    &|pin| root.join(pin).try_exists(),
                    &|| root.join("src/D5Checks/host_lake.py").is_file(),
                )?)
            },
            || {
                let package: Package = toml::from_str(&fs::read_to_string(file)?)?;
                SourceRoots::resolve(&root.canonicalize()?, &package, &git_sources)
            },
        )
    }

    // git status already covers *.lean below the current Lake workspace.
    // verus-boundary f9a9099047a0720c82daed414e5a7a99729de7f0ce746832c0119dac7a6be5ca Pass the workspace lookup result to outer_patterns, retaining its original IO error.
    pub(crate) fn outer_lean_paths(root: &Path) -> Result<Vec<String>> {
        outer_patterns(workspace_sources(root))
    }

    // Resolve the checkout once per capture or read, never once per module.
    pub(crate) type ModuleSources = SourceCache<PathBuf>;

    impl ModuleSources {
        // verus-boundary e7152f9a85f958657e4740385a4db64f70233eff4008fb235669bd162eed1d34 Project the native path to UTF-8 and its initial component, supplying filesystem readers to SourceCache::validate.
        pub(crate) fn check(&mut self, name: &str, path: &Path) -> Result<()> {
            self.validate(
                name,
                path.to_str().ok_or("non-UTF8 source")?,
                path.starts_with(".."),
                || clean_path(path),
                || workspace_sources(Path::new(".")),
            )
        }
    }

    // Keep the inventory decision with the graph, outside its public JSON.
    #[derive(Debug)]
    pub(crate) struct PackageLayout {
        pub(crate) single: bool,
        pub(crate) config_dir: PathBuf,
    }

    struct Inventory {
        modules: BTreeMap<String, Value>,
        release_roots: Names,
        layout: PackageLayout,
    }

    // verus-boundary b8b264dacc6185ce043ba1b30ee46942d5527d4f66b62133507dcdc6b3fb1ce8 Observe the checkout's existing overlay marker as a regular file, as in inventory.
    pub(crate) fn overlay_present() -> bool {
        Path::new("src/OmegaChecks/strict_lake.py").is_file()
    }

    // verus-boundary 8da18038b17f8a1c8a060a2067207d1188dd5f4f85a07997e8ac94d3639d1a18 Wire filesystem, environment, pin and binding reads to inventory_manifest, inventory_packages, single_package and load_packages. Convert the ordered package rows into the native BTreeMap for collect.
    fn inventory(planning: bool) -> Result<Inventory> {
        let root = env::current_dir()?.canonicalize()?;
        let manifest = inventory_manifest::<PathBuf, _, _, _, _>(
            overlay_present(),
            planning,
            &regular_pin,
            || env::var_os("TRURETURING_CACHE_RUNTIME_HOST").is_some_and(|p| Path::new(&p) == root),
            || plan_files(&root),
            || Ok(env::var("TRURETURING_CACHE_RUNTIME_FILES")?),
        );
        let (manifest, binding, single, rows) = inventory_packages(
            manifest,
            || interface_binding(&root),
            |archive, has_manifest, bound| {
                single_package(archive, has_manifest, bound, &regular_pin, &|| {
                    Path::new("src/D5Checks/host_lake.py").is_file()
                })
            },
            |single, bound| load_packages(single, bound, &Package::load),
        )?;
        let packages = rows.into_iter().collect();
        collect(
            &root,
            &packages,
            single,
            manifest.as_deref(),
            binding,
            git_sources,
        )
    }

    // verus-boundary 60ae687a1cd8e75e0f085c9bcfdfa4b9104cc54ae8b8b572d9891aef04c084f3 Run Git with the supplied argument list, passing its actual status and UTF-8 conversion to git_output.
    fn git_sources(args: &[&str]) -> Result<String> {
        let git = Command::new("git").args(args).output()?;
        git_output(
            git.status.success(),
            || "failed to read workspace sources".into(),
            || Ok(String::from_utf8(git.stdout)?),
        )
    }

    struct ListSources<'a, F> {
        root: &'a Path,
        packages: &'a BTreeMap<&'a str, (Package, PathBuf)>,
        manifest: Option<&'a str>,
        git: F,
    }
    impl<F: Fn(&[&str]) -> Result<String>> Collection<PathBuf> for ListSources<'_, F> {
        type Files = std::collections::btree_set::IntoIter<PathBuf>;
        type Table = BTreeMap<String, Value>;
        // verus-boundary e12a03d6a4300322ff64f957fb85f6b2dbdc73bc580b34f6e33fc35995b91f10 Supply the native source set to inspector_sources with the original manifest and binding flag.
        fn bundle(&self, bound: bool) -> PathResult<PathBuf, (bool, Collected<PathBuf>)> {
            let mut sources = BTreeSet::new();
            let used = inspector_sources(self.root, &mut sources, bound, self.manifest)?;
            Ok((used, sources))
        }
        // verus-boundary 140389485c3df6d9209a1ad39d7165ff069a02ace08f8f32abf7a6cced6798a8 Wire the native root package and Git callback to the existing workspace resolver.
        fn resolve(&self) -> PathResult<PathBuf, Option<Layout<PathBuf>>> {
            SourceRoots::resolve(self.root, &self.packages["."].0, &self.git)
        }
        // verus-boundary 2ac8c4f677f7df388b445dadbaa49ec9e475a433d01838ca659f625c8317081f Invoke the supplied native Git callback on the selected argument sequence.
        fn list(&self, args: &[&str]) -> PathResult<PathBuf, String> {
            (self.git)(args)
        }
        // verus-boundary 6cdc482411e5e33c75c08e6408ce7b506021bee4cd0ee11254e531370613d486 Extend the native BTreeSet with the bound paths.
        fn merge(sources: &mut Collected<PathBuf>, paths: &[PathBuf]) -> () {
            sources.extend(paths.iter().cloned());
        }
        // verus-boundary 8d7f863ba7e4b6256a4164b91d04bad16eab0ba1832b52fcc3b972df5004fe81 Merge NUL-separated Git records into the native BTreeSet and expose its sorted owning iterator.
        fn ordered(mut sources: Collected<PathBuf>, listed: String) -> Self::Files {
            sources.extend(
                listed
                    .split('\0')
                    .filter(|n| !n.is_empty())
                    .map(PathBuf::from),
            );
            sources.into_iter()
        }
        // verus-boundary 4dd0e890f5b6e7d7270af793a25d16f3b0a22a0bc3a5ba157d9cbb22b04ffcc2 Observe the next path in the original ordered set iterator.
        fn take(files: &mut Self::Files) -> Option<PathBuf> {
            files.next()
        }
        // verus-boundary 22c3a33778aeb97d0b0e520472d6df6220be41f8cc36f3d78909ca16caf080b0 Project the ordered release_globs result into the verified selector loop.
        fn globs(&self) -> PathResult<PathBuf, Vec<String>> {
            Ok(self.packages["."].0.release_globs()?.into_iter().collect())
        }
        // verus-boundary ff20ab682878c0822319a057b284a44bb6fad0ee4589caebebd865324ff536f9 Look up the already loaded package and build path by the selected native key.
        fn lookup(&self, owner: &str) -> &(LakePackage<PathBuf>, PathBuf) {
            &self.packages[owner]
        }
        // verus-boundary b929d42a47b1d93b811079d5cb30f36d3284a76d6cb167c75107e3309c27bde1 Create the original empty map of JSON module rows.
        fn empty_table() -> Self::Table {
            BTreeMap::new()
        }
        // verus-boundary 142c6c484b2f9098c5c9bd93a4911b1aede261435e139a24af6b9de830e5978e Serialize one original JSON row and return the previous-key observation from BTreeMap::insert.
        fn write(
            table: &mut Self::Table,
            name: &String,
            package: &str,
            build: &PathBuf,
            source: &PathBuf,
        ) -> bool {
            let row = json!({"package":package,"build":build,"source":source,"extra_builds":[],"shared_builds":[],"report":false,"report_utility":null,"conditional_backends":false,"plugin_input":false});
            table.insert(name.clone(), row).is_some()
        }
        // verus-boundary 835c6f9767a9c7cc0adf5bb13e772e474da89eb485c96350aa33612ea75a1f75 Format the original diagnostic containing the duplicate module name.
        fn collision(name: &String) -> Box<dyn Error> {
            format!("ambiguous module ownership: {name}").into()
        }
        // verus-boundary 0a7d45176da6a45e960c2ce1f1520e01ef2ff269fb04ce0846c8a25423a61163 Format the original diagnostic containing the missing requested root.
        fn unresolved(name: &String) -> Box<dyn Error> {
            format!("unknown Lean module: {name}").into()
        }
        // verus-boundary 9b208240063f91e3f771c979b64c92b467c32552aed88454e06ef057fb92f4f3 Forward the selected name to the existing ordered release set insertion.
        fn publish(roots: &mut Names, name: String) -> () {
            Inventory::add(roots, name);
        }
        // verus-boundary 4016183e7f9cc54c633c6467f9450c6602da37c6b7779e998c6d087b3440f414 Observe the native ordered release set through the existing membership operation.
        fn includes(roots: &Names, name: &String) -> bool {
            Inventory::contains(roots, name)
        }
        // verus-boundary b3496c44e2091fef8ff208442b57f529bedc3bd9c816370a99332bd213f28979 Compare native paths by their standard component equality.
        fn same(path: &PathBuf, other: &PathBuf) -> bool {
            path == other
        }
    }

    // verus-boundary 04dab2a1b52e5ae257d35ed63865284d198f34ccd3d58180f20458fe0497557e Pass native references and Git callback to assemble_inventory and keep the single-package decision and interface path with the resulting inventory.
    fn collect(
        root: &Path,
        packages: &BTreeMap<&str, (Package, PathBuf)>,
        single: bool,
        manifest: Option<&str>,
        binding: Option<Binding>,
        git: impl Fn(&[&str]) -> Result<String>,
    ) -> Result<Inventory> {
        let input = ListSources {
            root,
            packages,
            manifest,
            git,
        };
        let (modules, release_roots, config_dir) =
            assemble_inventory(&input, &root.to_owned(), single, &binding)?;
        Ok(Inventory {
            modules,
            release_roots,
            layout: PackageLayout { single, config_dir },
        })
    }

    #[derive(Deserialize)]
    struct Readings {
        imports: Vec<Reading>,
    }

    type Reading = ObservedHeader<Value>;
    impl SourceIndex for Inventory {
        type Fault = Box<dyn Error>;
        type Diagnostic = Value;
        // verus-boundary 5e08adf67af64372d433cf483acb272d8bbb3136153ef8c471f7578b991f77c5 Insert one owned BTreeMap adjacency row at the supplied key.
        fn store(rows: &mut Imports, name: &String, deps: Names) -> () {
            rows.insert(name.clone(), deps);
        }
        // verus-boundary b52017d64e6245de9bb1113bb8fc9056deda19bcfd767540c9967921fcd065ad Copy the original ordered module name set.
        fn clone_names(names: &Names) -> Names {
            names.clone()
        }
        // verus-boundary dc9a7c6cbccd9f7a3e955e967796007790f339a11cdfd0735eac4e0e54db9823 Read native BTreeSet emptiness.
        fn no_names(names: &Names) -> bool {
            names.is_empty()
        }
        // verus-boundary 4f6b6966c09d760f39f1a1ff577afa09f306471553c985b12fa980937808aef7 Drain the native BTreeSet once, in its key order, into a duplicate-free vector.
        fn take_wave(names: &mut Names) -> Vec<String> {
            std::mem::take(names).into_iter().collect()
        }
        // verus-boundary f7084a8a25cad78c47ef83955168479934139e7c92dcd6d9e88b70e0328bc0e0 Collect references to the existing native BTreeMap keys without copying strings.
        fn keys(&self) -> Vec<&String> {
            self.modules.keys().collect()
        }
        // verus-boundary 4879b39d4b566717b0bc9cec4328e155470cba4d2bf60d2267f0a71d65a459f7 Observe source inventory release set membership.
        fn release(&self, name: &String) -> bool {
            self.release_roots.contains(name)
        }
        // verus-boundary 8f0ce1fcbc4d40a442679aa3953482f0fec6ea8ef2b3fa3b914fc1bbaa60b71b Collect requested arguments into the ordered, deduplicated BTreeSet.
        fn names(rows: &[String]) -> Names {
            rows.iter().cloned().collect()
        }
        // verus-boundary 398f059f2e2fd20c945f5e7bb5b4b936f883c45cea11d93ff3cba5be60eb74ca Expose native BTreeSet order without cloning module names.
        fn ordered(keys: &Names) -> Vec<&String> {
            keys.iter().collect()
        }
        // verus-boundary 204632ce1b440f2f0a7c0cfeaa80f1d5d74a2729e80d261da6a97336b45739a4 Format the existing unknown root diagnostic.
        fn unknown_root(name: &String) -> Self::Fault {
            format!("unknown Lean module: {name}").into()
        }
        // verus-boundary 205df7afee7fb03b67eafd74bb8dc301eebccb615709cc8d2300064824dda816 Observe BTreeMap membership of the exact module name.
        fn known(&self, name: &String) -> bool {
            self.modules.contains_key(name)
        }
        // verus-boundary 4372f585857ae160381f115ec7b97f73c153b0f53184fe6a7253ecb0f1fd52be Observe membership of the exact name in the native BTreeSet.
        fn contains(set: &Names, name: &String) -> bool {
            set.contains(name)
        }
        // verus-boundary 2dcc1b13397bfe2dba69a2cb9071dac54b065b8cf1641b2e2e84cfaa69dd4cfd Insert the supplied module name into the BTreeSet with native duplicate handling.
        fn add(set: &mut Names, name: String) {
            set.insert(name);
        }
        // verus-boundary dbda94aa97700d1acb0b9f2e494bbc3196a59899a1c9279c2bdac9883de4afcf Format the name of the invalid Lean header in the original error.
        fn invalid_header(name: &String) -> Self::Fault {
            format!("invalid Lean header: {name}").into()
        }
        // verus-boundary 6079cce75bdb9399366c2aa560d080e028e5205a589f78720051da4f2694fe71 Box the supplied static message as a std error.
        fn error(message: &'static str) -> Self::Fault {
            message.into()
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;

        #[test]
        fn collection_preserves_selection_and_ownership() {
            let dir = Scratch::named(&env::temp_dir(), "source-groups").unwrap();
            let root = dir.0.canonicalize().unwrap();
            let package = |name: &str, build: &str, extra: &str| {
                (
                    toml::from_str::<Package>(&format!("name='{name}'\n{extra}")).unwrap(),
                    PathBuf::from(build),
                )
            };
            let packages = BTreeMap::from([
                (".", package("main", ".", "")),
                ("Reg", package("registry", "Reg", "")),
                (
                    REG,
                    package(
                        "producerReg",
                        "registry-out",
                        "[[lean_lib]]\nname='Registration'",
                    ),
                ),
                (INTERFACE, package("interface", "interface-out", "")),
            ]);
            let inputs = [
                "D5/First.lean",
                "Reg/Second.lean",
                "Trureturing.lean",
                "src/Third.lean",
                "tools/lean-inspector/Registration/Test.lean",
                "tools/lean-inspector/Local.lean",
                "tools/lean-inspector-interface/Bridge.lean",
            ];
            for p in inputs {
                file(&root, p);
            }
            let base = [
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "D5",
                "Reg",
                "src",
                "Trureturing.lean",
            ];
            let inv = collect(&root, &packages, false, None, None, |args| {
                assert_eq!(&args[..base.len()], &base);
                assert_eq!(&args[base.len()..], &[INSPECTOR, INTERFACE]);
                Ok(format!("{}\0src/Third.lean\0\0README\0", inputs.join("\0")))
            })
            .unwrap();
            assert_eq!(inv.modules.len(), 7);
            assert!(!inv.layout.single);
            assert_eq!(inv.layout.config_dir, Path::new(INTERFACE));
            assert_eq!(
                inv.release_roots,
                Names::from(["D5.First".into(), "Reg.Second".into(), "Trureturing".into()])
            );
            for (name, pkg, build, index) in [
                ("D5.First", "main", ".", 0),
                ("Reg.Second", "registry", "Reg", 1),
                ("Trureturing", "main", ".", 2),
                ("Third", "main", ".", 3),
                ("Registration.Test", "producerReg", "registry-out", 4),
                ("Local", "leanInspector", "lean-inspector/producer", 5),
                ("Bridge", "interface", "interface-out", 6),
            ] {
                assert_eq!(
                    inv.modules[name],
                    json!({"package":pkg,"build":build,"source":inputs[index],
                    "extra_builds":[],"shared_builds":[],"report":false,"report_utility":null,
                    "conditional_backends":false,"plugin_input":false})
                );
            }
            file(&root, "custom/Bound.lean");
            let binding = || Binding {
                revision: "c".repeat(40),
                source_dir: "custom".into(),
                config_dir: "cfg".into(),
                build: "lean-inspector/compiled".into(),
                sources: vec!["custom/Bound.lean".into()],
            };
            for bundled in [true, false] {
                let manifest = bundled.then_some(
                    "tools/lean-inspector/Local.lean\ntools/lean-inspector-interface/Bridge.lean",
                );
                let inv = collect(&root, &packages, false, manifest, Some(binding()), |args| {
                    assert_eq!(&args[..base.len()], &base);
                    if bundled {
                        assert_eq!(args.len(), base.len());
                    } else {
                        assert_eq!(&args[base.len()..], &[INSPECTOR]);
                    }
                    Ok(String::new())
                })
                .unwrap();
                assert!(!inv.layout.single);
                assert_eq!(inv.layout.config_dir, Path::new("cfg"));
                assert_eq!(inv.modules["Bound"]["package"], "leanInspectorInterface");
                assert_eq!(inv.modules["Bound"]["build"], "lean-inspector/compiled");
                assert_eq!(inv.modules.contains_key("Local"), bundled);
                assert!(!inv.modules.contains_key("Bridge"));
            }
            file(&root, "src/Clash.lean");
            file(&root, "tools/lean-inspector/Clash.lean");
            let err = collect(&root, &packages, false, None, None, |_| {
                Ok("src/Clash.lean\0tools/lean-inspector/Clash.lean\0zMissing.lean".into())
            })
            .err()
            .unwrap();
            assert_eq!(err.to_string(), "ambiguous module ownership: Clash");
            let err = collect(
                &root,
                &packages,
                false,
                Some("tools/lean-inspector/Absent.lean"),
                None,
                |_| panic!("failed before Git"),
            )
            .err()
            .unwrap();
            assert_eq!(
                err.to_string(),
                "missing or redirected source tools/lean-inspector/Absent.lean"
            );
            let bad = "name='demo'\ndefaultTargets=['NoSuchTarget']";
            assert_eq!(
                scan(&root, bad, |_| Err("list failed".into()))
                    .err()
                    .unwrap()
                    .to_string(),
                "list failed"
            );
            let config = "name='demo'\ndefaultTargets=['Lib']\n[[lean_lib]]\nname='Lib'\nglobs=['MissingZ','A.*','MissingB']";
            let missing = scan(&root, config, |args| {
                assert_eq!(
                    args,
                    &[
                        "ls-files",
                        "-z",
                        "--cached",
                        "--others",
                        "--exclude-standard",
                        "--",
                        "*.lean"
                    ]
                );
                Ok(String::new())
            })
            .err()
            .unwrap();
            assert_eq!(missing.to_string(), "unknown Lean module: MissingB");
        }

        #[test]
        fn inspector_sources_check_archive_and_manifest() {
            use flate2::{Compression, write::GzEncoder};
            let dir = Scratch::named(&env::temp_dir(), "source-archive").unwrap();
            let root = dir.0.canonicalize().unwrap();
            let main = "tools/lean-inspector/First.lean";
            let api = "tools/lean-inspector-interface/Second.lean";
            for p in [main, api] {
                file(&root, p);
            }
            let manifest = format!(
                "unrelated/No.lean\n{main}\r\n{main}\n{api}\ntools/lean-inspector/lakefile.lean\n"
            );
            let mut picked = BTreeSet::new();
            let inspect =
                |set: &mut BTreeSet<_>, bound, files| inspect_at(&root, &root, set, bound, files);
            assert!(!inspect(&mut picked, false, None).unwrap());
            assert!(inspect(&mut picked, true, Some(&manifest)).unwrap());
            assert_eq!(picked, BTreeSet::from([PathBuf::from(main)]));
            assert!(inspect(&mut picked, false, Some(&manifest)).unwrap());
            let both = BTreeSet::from([PathBuf::from(main), PathBuf::from(api)]);
            assert_eq!(picked, both);
            picked.clear();
            file(&root, "Meta/tools-release.json");
            let pin = root.join("Meta/tools-release.json");
            for (value, why) in [
                (json!({}), "missing release digest"),
                (json!({"sha256":"B".repeat(64)}), "invalid release digest"),
                (json!({"sha256":"a".repeat(63)}), "invalid release digest"),
            ] {
                fs::write(&pin, value.to_string()).unwrap();
                assert_eq!(
                    inspect(&mut picked, false, Some(&manifest))
                        .unwrap_err()
                        .to_string(),
                    why
                );
                assert!(picked.is_empty());
            }
            let path = |sha: &str| root.join(format!("build/tools-releases/{sha}.tar.gz"));
            let select = |sha: &str| fs::write(&pin, json!({"sha256":sha}).to_string()).unwrap();
            fs::create_dir_all(root.join("build/tools-releases")).unwrap();
            let wrong = "a".repeat(64);
            select(&wrong);
            fs::write(path(&wrong), b"wrong").unwrap();
            assert_eq!(
                inspect(&mut picked, false, Some(&manifest))
                    .unwrap_err()
                    .to_string(),
                "incorrect release archive"
            );
            assert!(picked.is_empty());
            let archive = |last: tar::EntryType| {
                let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
                for (name, kind) in [
                    ("skip/Other.lean", tar::EntryType::Regular),
                    (main, tar::EntryType::Regular),
                    (api, last),
                ] {
                    let mut header = tar::Header::new_gnu();
                    header.set_size(0);
                    header.set_entry_type(kind);
                    header.set_cksum();
                    tar.append_data(&mut header, name, io::empty()).unwrap();
                }
                let bytes = tar.into_inner().unwrap().finish().unwrap();
                let sha = digest(&bytes[..]).unwrap();
                fs::write(path(&sha), bytes).unwrap();
                select(&sha);
            };
            archive(tar::EntryType::Regular);
            assert!(inspect(&mut picked, false, None).unwrap());
            assert_eq!(picked, both);
            picked.clear();
            fs::write(root.join(api), "changed").unwrap();
            let changed = format!("changed Inspector input {api}");
            assert_eq!(
                inspect(&mut picked, false, Some(&manifest))
                    .unwrap_err()
                    .to_string(),
                changed
            );
            assert_eq!(picked, BTreeSet::from([PathBuf::from(main)]));
            picked.clear();
            assert!(inspect(&mut picked, true, Some(&manifest)).unwrap());
            assert_eq!(picked, BTreeSet::from([PathBuf::from(main)]));
            archive(tar::EntryType::Directory);
            file(&root, api);
            assert_eq!(
                inspect(&mut picked, false, None).unwrap_err().to_string(),
                changed
            );
            fs::remove_file(root.join(api)).unwrap();
            assert_eq!(
                inspect(&mut picked, false, None).unwrap_err().to_string(),
                format!("missing or redirected source {api}")
            );
        }

        #[test]
        fn plan_files_preserve_registration_and_manifest_order() {
            use std::ffi::OsStr;
            use std::os::unix::fs::symlink;
            let dir = Scratch::named(&env::temp_dir(), "source-manifest").unwrap();
            let root = dir.0.canonicalize().unwrap();
            let default = root.join("Meta/checkpoint-workspace");
            let install = |profile: &PathBuf| {
                assert_eq!(profile, &default);
                let commands = PlanCommands::new(&root, profile)?;
                let cmd = commands.register();
                assert_eq!(cmd.get_program(), "mise");
                assert!(cmd.get_args().eq([
                    "-C",
                    default.to_str().unwrap(),
                    "exec",
                    "http:trureturing-compiled-judge-runtime",
                    "--",
                    "trureturing-compiled-judge-runtime",
                    "--host-root",
                    root.to_str().unwrap(),
                    "register-workspace"
                ]));
                for cmd in [cmd, commands.select()] {
                    let env: BTreeMap<_, _> = cmd.get_envs().collect();
                    assert_eq!(
                        env[OsStr::new("MISE_OVERRIDE_CONFIG_FILENAMES")],
                        Some(OsStr::new("mise.toml"))
                    );
                    assert_eq!(
                        env[OsStr::new("MISE_ACTIVATE_AGGRESSIVE")],
                        Some(OsStr::new("1"))
                    );
                    assert_eq!(
                        env[OsStr::new("MISE_CEILING_PATHS")],
                        Some(root.join("Meta").as_os_str())
                    );
                    let paths =
                        env::split_paths(env[OsStr::new("MISE_TRUSTED_CONFIG_PATHS")].unwrap());
                    assert!(paths.eq([default.clone(), root.join(".config/mise/conf.d")]));
                    for key in [
                        "TRURETURING_CACHE_RUNTIME_HOST",
                        "TRURETURING_CACHE_RUNTIME_PACKAGE",
                        "TRURETURING_CACHE_RUNTIME_FILES",
                    ] {
                        assert_eq!(env[OsStr::new(key)], None);
                    }
                }
                Ok((true, commands))
            };
            assert_eq!(
                registered_files(&root, |_| panic!("missing pin"), |_: ()| panic!("no query"))
                    .unwrap_err()
                    .to_string(),
                "missing or redirected source Meta/checkpoint-workspace/mise.toml"
            );
            file(&root, "Meta/checkpoint-workspace/mise.toml");
            assert_eq!(
                registered_files(
                    &root,
                    |_| Ok((false, ())),
                    |_| panic!("registration failed")
                )
                .unwrap_err()
                .to_string(),
                "cannot register the source Inspector workspace"
            );
            assert_eq!(
                registered_files(
                    &root,
                    |_| Err("spawn".into()),
                    |_: ()| panic!("not started")
                )
                .unwrap_err()
                .to_string(),
                "spawn"
            );
            assert!(
                registered_files(&root, install, |_| Ok((false, vec![255], vec![])))
                    .unwrap_err()
                    .is::<std::str::Utf8Error>()
            );
            for (status, name) in [
                (true, "relative"),
                (false, "/absolute"),
                (true, root.to_str().unwrap()),
            ] {
                assert_eq!(
                    registered_files(&root, install, |_| Ok((
                        status,
                        name.as_bytes().to_vec(),
                        vec![]
                    )))
                    .unwrap_err()
                    .to_string(),
                    "cannot resolve the source Inspector runtime"
                );
            }
            file(&root, "tools/runtime");
            symlink("tools/runtime", root.join("selected")).unwrap();
            let read = || {
                registered_files(&root, install, |commands| {
                    let cmd = commands.select();
                    assert_eq!(cmd.get_program(), "mise");
                    assert!(cmd.get_args().eq([
                        "-q",
                        "-C",
                        default.to_str().unwrap(),
                        "which",
                        "--tool",
                        "http:trureturing-compiled-judge-runtime",
                        "trureturing-compiled-judge-runtime"
                    ]));
                    Ok((
                        true,
                        format!("{}/selected \r\n", root.display()).into_bytes(),
                        vec![],
                    ))
                })
            };
            let manifest = root.join("tools/runtime-files.txt");
            assert!(read().unwrap_err().is::<std::io::Error>());
            let invalid = "tools/lean-inspector-interface/A.lean\ntools/lean-inspector/lakefile.lean\ntools/lean-inspector/X.txt\n";
            fs::write(&manifest, invalid).unwrap();
            assert_eq!(
                read().unwrap_err().to_string(),
                "missing Inspector sources in file manifest"
            );
            let valid = format!("{invalid}tools/lean-inspector/X.lean\r\n");
            fs::write(&manifest, &valid).unwrap();
            assert_eq!(read().unwrap(), valid);
            fs::rename(&manifest, root.join("tools/preserved")).unwrap();
            symlink("preserved", &manifest).unwrap();
            assert_eq!(
                read().unwrap_err().to_string(),
                "invalid Inspector file manifest"
            );
        }

        #[test]
        fn interface_binding_checks_selection_and_files() {
            use std::os::unix::fs::symlink;
            let dir = Scratch::named(&env::temp_dir(), "source-inventory").unwrap();
            let root = dir.0.canonicalize().unwrap();
            assert!(
                interface_input(
                    &root,
                    &|_| panic!("no env"),
                    &|_, _, _| panic!("no lookup"),
                    &|_, _| panic!("no inventory")
                )
                .unwrap()
                .is_none()
            );
            file(&root, ".config/mise/conf.d/reg-interface.toml");
            file(&root, "pkg/Core.lean");
            file(&root, "cfg/lakefile.toml");
            let data = json!({"revision":"a".repeat(40),"source_dir":"pkg","config_dir":"cfg",
                            "build":"lean-inspector/artifacts","sources":["pkg/Core.lean"]});
            let chosen = |key: &str| {
                assert_eq!(key, "TRURETURING_INTERFACE_INVENTORY");
                Some(PathBuf::from("direct"))
            };
            let direct = |data: &Value| {
                interface_input(
                    &root,
                    &chosen,
                    &|_, _, _| panic!("explicit binary"),
                    &|binary, checkout| {
                        assert_eq!(binary, Path::new("direct"));
                        assert_eq!(checkout, &root);
                        Ok((true, serde_json::to_vec(data)?, vec![]))
                    },
                )
            };
            let selected = direct(&data).unwrap().unwrap();
            assert_eq!(selected.sources, [PathBuf::from("pkg/Core.lean")]);
            for custom in [true, false] {
                let config = if custom {
                    root.join("cfg")
                } else {
                    root.join(".config/mise/conf.d")
                };
                let vars = |key: &str| match key {
                    "TRURETURING_INTERFACE_INVENTORY" => Some(PathBuf::new()),
                    "TRURETURING_REG_CONFIG_DIR" => custom.then(|| config.clone()),
                    _ => panic!("unexpected env"),
                };
                let lookup = |dir: &PathBuf, parent: &PathBuf, profile: &str| {
                    assert_eq!(dir, &config);
                    assert_eq!(parent, config.parent().unwrap());
                    assert_eq!(profile, "reg-interface.toml");
                    let cmd = inventory_query(dir, parent, profile);
                    assert_eq!(cmd.get_program(), "mise");
                    assert!(cmd.get_args().eq([
                        "-C",
                        dir.to_str().unwrap(),
                        "which",
                        "trureturing-interface-inventory",
                        "--tool",
                        "http:trureturing-interface-inventory"
                    ]));
                    let env: BTreeMap<_, _> = cmd.get_envs().collect();
                    assert_eq!(
                        env[std::ffi::OsStr::new("MISE_OVERRIDE_CONFIG_FILENAMES")],
                        Some(std::ffi::OsStr::new(profile))
                    );
                    assert_eq!(
                        env[std::ffi::OsStr::new("MISE_CEILING_PATHS")],
                        Some(parent.as_os_str())
                    );
                    Ok((true, b"path with space\n\n".to_vec(), vec![]))
                };
                assert!(
                    interface_input(&root, &vars, &lookup, &|binary, checkout| {
                        assert_eq!(binary, Path::new("path with space"));
                        assert_eq!(checkout, &root);
                        Ok((true, serde_json::to_vec(&data)?, vec![]))
                    })
                    .unwrap()
                    .is_some()
                );
            }
            let error = interface_input(
                &root,
                &|_| None,
                &|_, _, _| Ok((false, vec![255], vec![])),
                &|_, _| panic!("failed selection"),
            )
            .unwrap_err();
            assert_eq!(error.to_string(), "cannot resolve the Reg inventory");
            let error = interface_input(&root, &chosen, &|_, _, _| panic!(), &|_, _| {
                Ok((false, b"{".to_vec(), b"stop".to_vec()))
            })
            .unwrap_err();
            assert_eq!(error.to_string(), "Reg inventory failed: stop");
            assert!(
                inventory_reply(&root, Ok((true, b"{".to_vec(), vec![])))
                    .unwrap_err()
                    .is::<serde_json::Error>()
            );
            for (field, value, expected) in [
                (
                    "revision",
                    json!("B".repeat(40)),
                    "invalid Reg interface package",
                ),
                (
                    "revision",
                    json!("a".repeat(39)),
                    "invalid Reg interface package",
                ),
                (
                    "build",
                    json!("lean-inspector-other"),
                    "invalid Reg interface package",
                ),
                (
                    "source_dir",
                    json!(INSPECTOR),
                    "invalid Reg interface package",
                ),
                ("source_dir", json!("../pkg"), "invalid source path ../pkg"),
                ("sources", json!([]), "invalid Reg interface package"),
                (
                    "sources",
                    json!(["pkg/Core.lean", "pkg/Core.lean"]),
                    "invalid Reg interface source",
                ),
                (
                    "sources",
                    json!(["pkgX/Core.lean"]),
                    "invalid Reg interface source",
                ),
                (
                    "sources",
                    json!(["pkg/lakefile.lean"]),
                    "invalid Reg interface source",
                ),
                (
                    "sources",
                    json!(["pkg/File.md"]),
                    "invalid Reg interface source",
                ),
                (
                    "sources",
                    json!(["pkg/Missing.lean", "outside"]),
                    "missing or redirected source pkg/Missing.lean",
                ),
            ] {
                let mut changed = data.clone();
                changed[field] = value;
                assert_eq!(direct(&changed).unwrap_err().to_string(), expected);
            }
            let mut redirected = data.clone();
            redirected["sources"] = json!(["pkg/Redirect.lean"]);
            symlink("Core.lean", root.join("pkg/Redirect.lean")).unwrap();
            assert_eq!(
                direct(&redirected).unwrap_err().to_string(),
                "missing or redirected source pkg/Redirect.lean"
            );
            // The published probe uses cwd for lakefile.lean and the
            // configured checkout for validating the selected file.
            file(&root, "cfg/lakefile.lean");
            symlink("lakefile.lean", root.join("cfg/redirect.toml")).unwrap();
            fs::rename(
                root.join("cfg/redirect.toml"),
                root.join("cfg/lakefile.toml"),
            )
            .unwrap();
            assert_eq!(
                direct(&data).unwrap_err().to_string(),
                "missing or redirected source cfg/lakefile.toml"
            );
        }

        #[test]
        fn header_graph_separates_local_and_external_imports() {
            use std::cell::RefCell;
            let decode = |s: &&str| (!s.is_empty()).then(|| s.to_string());
            assert_eq!(root_args::<Inventory, _, _>(&[], decode).unwrap(), None);
            assert_eq!(
                root_args::<Inventory, _, _>(&["C", "A", "C"], decode).unwrap(),
                Some(vec!["C".to_owned(), "A".to_owned(), "C".to_owned()])
            );
            assert_eq!(
                root_args::<Inventory, _, _>(&["C", ""], decode)
                    .unwrap_err()
                    .to_string(),
                "invalid root"
            );
            let fixture = |names: &[&str], roots: &[&str]| Inventory {
                modules: names
                    .iter()
                    .map(|n| (n.to_string(), json!({"source":format!("{n}.lean")})))
                    .collect(),
                release_roots: roots.iter().map(|n| n.to_string()).collect(),
                layout: PackageLayout {
                    single: true,
                    config_dir: "fixture".into(),
                },
            };
            let read = |imports: &[&str]| Reading {
                errors: Vec::new(),
                result: Some(Header {
                    imports: imports
                        .iter()
                        .map(|d| Import {
                            module: d.to_string(),
                        })
                        .collect(),
                }),
            };
            let calls = RefCell::new(Vec::new());
            let inv = fixture(&["A", "B", "C", "Unused", TEMPLATE], &["A"]);
            let (data, config) = graph_from(inv, None, |batch, _| {
                calls.borrow_mut().push(batch.to_vec());
                Ok(batch
                    .iter()
                    .map(|name| match name.as_str() {
                        "A" => read(&["B", "External", "C", "B", "External"]),
                        "B" => read(&["A", "C"]),
                        "C" => read(&["Other"]),
                        TEMPLATE => read(&["B"]),
                        _ => panic!("unexpected dependency"),
                    })
                    .collect())
            })
            .unwrap();
            assert!(config.single);
            assert_eq!(config.config_dir, Path::new("fixture"));
            assert_eq!(
                json!(calls.into_inner()),
                json!([["A", TEMPLATE], ["B", "C"]])
            );
            assert_eq!(
                data["graph"],
                json!({"A":["B","C"],"B":["A","C"],"C":[],"LeanInformationAudit.TemplateEnrollment":["B"]})
            );
            assert_eq!(
                data["external"],
                json!({"A":["External"],"B":[],"C":["Other"],"LeanInformationAudit.TemplateEnrollment":[]})
            );
            assert_eq!(data["roots"], json!(["A", TEMPLATE]));
            assert_eq!(data["requested"], Value::Null);
            let wanted = Some(vec!["C".into(), "C".into()]);
            let inv = fixture(&["A", "C", TEMPLATE], &["A"]);
            let (data, _) = graph_from(inv, wanted, |batch, _| {
                assert_eq!(batch, ["C"]);
                Ok(vec![read(&[])])
            })
            .unwrap();
            assert_eq!(data["requested"], json!(["C", "C"]));
            assert_eq!(data["roots"], json!(["C"]));
            assert_eq!(data["graph"], json!({"C":[]}));
            let inv = fixture(&["A"], &[]);
            assert_eq!(
                graph_from(inv, Some(vec!["missing".into()]), |_, _| panic!(
                    "unknown root"
                ))
                .unwrap_err()
                .to_string(),
                "unknown Lean module: missing"
            );
            for (failure, message) in [
                ("read", "reader error"),
                ("errors", "invalid Lean header: A"),
                ("missing", "missing Lean header"),
                ("empty", "empty imported module name"),
            ] {
                let err = graph_from(fixture(&["A"], &["A"]), None, |_, _| match failure {
                    "read" => Err("reader error".into()),
                    "errors" => Ok(vec![Reading {
                        errors: vec![Value::Null],
                        result: None,
                    }]),
                    "missing" => Ok(vec![Reading {
                        errors: vec![],
                        result: None,
                    }]),
                    _ => Ok(vec![read(&[""])]),
                })
                .unwrap_err();
                assert_eq!(err.to_string(), message);
            }
            let roots: Vec<_> = (0..513).map(|i| format!("M{i:03}")).collect();
            let refs: Vec<_> = roots.iter().map(String::as_str).collect();
            let batches = RefCell::new(Vec::new());
            let (data, _) = graph_from(fixture(&refs, &refs), None, |batch, _| {
                batches.borrow_mut().push(batch.len());
                Ok(batch.iter().map(|_| read(&[])).collect())
            })
            .unwrap();
            assert_eq!(batches.into_inner(), [512, 1]);
            assert_eq!(data["graph"].as_object().unwrap().len(), 513);
            // A shared dependency first seen in the full batch and repeated
            // in the tail must be read only once, in the next wave.
            let mut all = refs.clone();
            all.extend(["Tail", "Unrelated"]);
            let calls = RefCell::new(Vec::new());
            let (data, _) = graph_from(fixture(&all, &refs), None, |batch, _| {
                calls.borrow_mut().push((batch[0].clone(), batch.len()));
                Ok(batch
                    .iter()
                    .map(|name| match name.as_str() {
                        "M000" => read(&["Tail", "First"]),
                        "M511" => read(&["M512", "Tail"]),
                        "M512" => read(&["Tail", "Last"]),
                        "Tail" => read(&["M000"]),
                        _ => read(&[]),
                    })
                    .collect())
            })
            .unwrap();
            assert_eq!(
                calls.into_inner(),
                [("M000".into(), 512), ("M512".into(), 1), ("Tail".into(), 1)]
            );
            assert_eq!(data["graph"].as_object().unwrap().len(), 514);
            assert_eq!(data["graph"]["M511"], json!(["M512", "Tail"]));
            assert_eq!(data["graph"]["M512"], json!(["Tail"]));
            assert_eq!(data["external"]["M000"], json!(["First"]));
            assert_eq!(data["external"]["M512"], json!(["Last"]));
            assert!(data["graph"].get("Unrelated").is_none());
            let (empty, _) = graph_from(fixture(&["A"], &[]), None, |_, _| {
                panic!("no requested roots")
            })
            .unwrap();
            assert_eq!(empty["graph"], json!({}));
        }

        #[test]
        fn inventory_preserves_overlay_and_selection_order() {
            use std::cell::RefCell;
            let picked = inventory_packages::<_, _, &str, _, _, _>(
                Ok((false, Some("data".into()))),
                || Ok(Some("binding")),
                |archive, manifest, bound| {
                    assert!(!archive && manifest && bound);
                    Ok(false)
                },
                |single, bound| {
                    assert!(!single && bound);
                    Ok("packages")
                },
            )
            .unwrap();
            assert_eq!(
                picked,
                (Some("data".into()), Some("binding"), false, "packages")
            );
            for fault in ["register", "binding", "mode", "read"] {
                let got = inventory_packages(
                    if fault == "register" {
                        Err(fault)
                    } else {
                        Ok((false, None))
                    },
                    || {
                        assert_ne!(fault, "register");
                        if fault == "binding" {
                            Err(fault)
                        } else {
                            Ok(None::<()>)
                        }
                    },
                    |_, _, _| {
                        assert!(fault == "mode" || fault == "read");
                        if fault == "mode" {
                            Err(fault)
                        } else {
                            Ok(true)
                        }
                    },
                    |_, _| {
                        assert_eq!(fault, "read");
                        Err::<(), _>(fault)
                    },
                );
                assert_eq!(got.unwrap_err(), fault);
            }
            let calls = RefCell::new(Vec::<String>::new());
            let choice = |overlay, planning, archive, registered, bound| {
                calls.borrow_mut().clear();
                inventory_manifest::<PathBuf, _, _, _, _>(
                    overlay,
                    planning,
                    &|p| {
                        calls.borrow_mut().push(p.to_owned());
                        match p {
                            "Meta/tools-release.json" => Ok(archive),
                            "Meta/checkpoint-workspace/mise.toml" => Ok(registered),
                            _ => panic!("unexpected pin {p}"),
                        }
                    },
                    || bound,
                    || {
                        calls.borrow_mut().push("register".into());
                        Ok("registered".into())
                    },
                    || {
                        calls.borrow_mut().push("inherit".into());
                        Ok("inherited".into())
                    },
                )
            };
            assert_eq!(
                choice(true, true, true, true, true)
                    .unwrap_err()
                    .to_string(),
                "Omega workspaces require the overlay planner"
            );
            assert!(calls.borrow().is_empty());
            assert_eq!(choice(false, true, true, true, true).unwrap(), (true, None));
            assert_eq!(*calls.borrow(), ["Meta/tools-release.json"]);
            assert_eq!(
                choice(false, true, false, true, true).unwrap(),
                (false, Some("registered".into()))
            );
            assert_eq!(
                *calls.borrow(),
                [
                    "Meta/tools-release.json",
                    "Meta/checkpoint-workspace/mise.toml",
                    "register"
                ]
            );
            assert_eq!(
                choice(false, false, false, true, true).unwrap(),
                (false, Some("inherited".into()))
            );
            assert_eq!(*calls.borrow(), ["Meta/tools-release.json", "inherit"]);
            assert_eq!(
                choice(false, true, false, false, true).unwrap(),
                (false, None)
            );
            assert_eq!(
                choice(false, false, false, true, false).unwrap(),
                (false, None)
            );
            let failed = inventory_manifest::<PathBuf, _, _, _, _>(
                false,
                true,
                &|pin| {
                    if pin == "Meta/tools-release.json" {
                        Ok(false)
                    } else {
                        Err("unreadable".into())
                    }
                },
                || panic!("unexpected host lookup"),
                || panic!("register"),
                || panic!("inherit"),
            );
            assert_eq!(failed.unwrap_err().to_string(), "unreadable");
            for (single, bound, expected) in [
                (true, false, vec!["."]),
                (true, true, vec!["."]),
                (false, false, vec![".", "Reg", REG, INTERFACE]),
                (false, true, vec![".", "Reg", REG]),
            ] {
                calls.borrow_mut().clear();
                let load = |dir: &str| -> Result<Package> {
                    calls.borrow_mut().push(dir.to_owned());
                    let mut pkg: Package = toml::from_str("name='fixture'")?;
                    let up = if dir == "." {
                        ""
                    } else if dir == "Reg" {
                        "../"
                    } else {
                        "../../"
                    };
                    pkg.build = Some(PathBuf::from(format!("{up}.lake/build")));
                    Ok(pkg)
                };
                let packages = load_packages(single, bound, &load).unwrap();
                assert_eq!(*calls.borrow(), expected);
                assert_eq!(
                    packages.iter().map(|row| row.0).collect::<Vec<_>>(),
                    expected
                );
                assert!(
                    packages
                        .iter()
                        .all(|(_, (_, build))| build == Path::new("."))
                );
            }
            calls.borrow_mut().clear();
            let load = |dir: &str| -> Result<Package> {
                calls.borrow_mut().push(dir.to_owned());
                if dir == "Reg" {
                    return Err("read Reg".into());
                }
                Ok(toml::from_str("name='fixture'")?)
            };
            assert_eq!(
                load_packages(false, false, &load)
                    .err()
                    .unwrap()
                    .to_string(),
                "read Reg"
            );
            assert_eq!(*calls.borrow(), [".", "Reg"]);
            calls.borrow_mut().clear();
            let bad_dir = |dir: &str| -> Result<Package> {
                calls.borrow_mut().push(dir.to_owned());
                Ok(toml::from_str("name='fixture'\nbuildDir='../escape'")?)
            };
            assert_eq!(
                load_packages(false, false, &bad_dir)
                    .err()
                    .unwrap()
                    .to_string(),
                "invalid package build directory"
            );
            assert_eq!(*calls.borrow(), ["."]);
        }

        #[test]
        fn lean_headers_preserve_order_and_fail_closed() {
            assert_eq!(
                joined_output::<(), _>(Err("writer"), Err("wait")),
                Err("writer")
            );
            assert_eq!(joined_output::<(), _>(Ok(()), Err("wait")), Err("wait"));
            assert_eq!(joined_output(Ok::<(), &str>(()), Ok(37)), Ok(37));
            let mut output = None;
            assert_eq!(
                emit(
                    Ok::<_, &str>(("data", "config")),
                    |data| output = Some(data),
                    |_| panic!("unexpected stderr")
                ),
                0
            );
            assert_eq!(output, Some("data"));
            let mut diagnostic = None;
            assert_eq!(
                emit(
                    Err::<(&str, &str), _>("failure"),
                    |_| panic!("unexpected stdout"),
                    |e| diagnostic = Some(e)
                ),
                1
            );
            assert_eq!(diagnostic, Some("failure"));
            let inventory = Inventory {
                modules: BTreeMap::from([
                    ("A".to_owned(), json!({"source":"../../src/A.lean"})),
                    ("B".to_owned(), json!({"source":"src/B.lean"})),
                    ("missing".to_owned(), json!({})),
                ]),
                release_roots: Names::new(),
                layout: PackageLayout {
                    single: true,
                    config_dir: PathBuf::new(),
                },
            };
            let names = ["B".to_owned(), "A".to_owned()];
            let first = json!({"errors":[],"result":{"imports":[{"module":"A"}]}});
            let second = json!({"errors":[],"result":{"imports":[]}});
            let output = json!({"imports":[first,second]}).to_string().into_bytes();
            let readings = headers(&names, &inventory, |cmd, args, stdin| {
                assert_eq!(cmd, "lean");
                assert_eq!(args, ["--deps-json", "--stdin"]);
                assert_eq!(stdin, "src/B.lean\n../../src/A.lean\n");
                Ok((true, output.clone()))
            })
            .unwrap();
            assert_eq!(readings[0].result.as_ref().unwrap().imports[0].module, "A");
            assert!(readings[1].result.as_ref().unwrap().imports.is_empty());
            let err = |result: Result<Vec<Reading>>| {
                result
                    .err()
                    .expect("unexpected header acceptance")
                    .to_string()
            };
            assert_eq!(
                err(headers(
                    &["A".to_owned(), "missing".to_owned()],
                    &inventory,
                    |_, _, _| panic!("must not spawn with missing source")
                )),
                "missing module source"
            );
            assert_eq!(
                err(headers(&names, &inventory, |_, _, _| Err(
                    "mock pipe error".into()
                ))),
                "mock pipe error"
            );
            assert_eq!(
                err(headers(&names, &inventory, |_, _, _| Ok((
                    false,
                    b"{".to_vec()
                )))),
                "Lean header reader failed"
            );
            let malformed = headers(&names, &inventory, |_, _, _| Ok((true, b"{".to_vec())))
                .err()
                .unwrap();
            assert!(malformed.is::<serde_json::Error>());
            assert_eq!(
                err(headers(&names[..1], &inventory, |_, _, _| Ok((
                    true,
                    output.clone()
                )))),
                "wrong number of Lean headers"
            );
            assert_eq!(
                err(headers(
                    &[names[0].clone(), names[1].clone(), names[0].clone()],
                    &inventory,
                    |_, _, _| Ok((true, output.clone()))
                )),
                "wrong number of Lean headers"
            );
            for n in [1, 512, 513, 0] {
                assert_eq!(batch_size(n), n.min(512));
                let batch = vec!["B".to_owned(); n];
                let data = json!({"imports":vec![second.clone();n]})
                    .to_string()
                    .into_bytes();
                let result = headers(&batch, &inventory, |_, _, input| {
                    assert_eq!(input, "src/B.lean\n".repeat(n));
                    Ok((true, data))
                });
                if (1..=512).contains(&n) {
                    assert_eq!(result.unwrap().len(), n);
                } else {
                    assert!(result.is_err(), "accepted {n} headers");
                    assert_eq!(err(result), "wrong number of Lean headers");
                }
            }
        }

        fn scan(
            root: &Path,
            toml: &str,
            git: impl Fn(&[&str]) -> Result<String>,
        ) -> Result<Inventory> {
            let package: Package = toml::from_str(toml)?;
            let build = package.output(".")?;
            collect(
                root,
                &BTreeMap::from([(".", (package, build))]),
                true,
                None,
                None,
                git,
            )
        }

        fn file(root: &Path, name: &str) {
            let source = root.join(name);
            fs::create_dir_all(source.parent().unwrap()).unwrap();
            fs::write(source, "").unwrap();
        }

        #[test]
        fn module_sources_reject_redirects_and_collisions() {
            use std::os::unix::fs::symlink;
            let dir = Scratch::named(&env::temp_dir(), "lake-source-limits").unwrap();
            let top = dir.0.canonicalize().unwrap();
            let root = top.join("work/check");
            file(&top, "src/A.lean");
            assert_eq!(
                digest(fs::File::open(top.join("src/A.lean")).unwrap()).unwrap(),
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            );
            assert_eq!(
                digest("abc".as_bytes()).unwrap(),
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
            );
            struct ReadFailure;
            impl io::Read for ReadFailure {
                fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                    Err(io::Error::other("read failure"))
                }
            }
            assert_eq!(digest(ReadFailure).unwrap_err().to_string(), "read failure");
            file(&top, "src/Outside.lean");
            file(&root, "src/A.lean");
            let config =
                "name='sample'\ndefaultTargets=['A']\n[[lean_lib]]\nname='A'\nsrcDir='../../src'";
            let git = |args: &[&str]| -> Result<String> {
                assert_eq!(
                    args,
                    ["-C", root.to_str().unwrap(), "rev-parse", "--show-toplevel"]
                );
                Ok(format!("{}\n", top.display()))
            };
            let resolve = |src: &str| {
                SourceRoots::resolve(
                    &root,
                    &toml::from_str(&config.replace("../../src", src)).unwrap(),
                    &git,
                )
            };
            // Git must name the canonical enclosing checkout. A readable
            // sibling, a relative spelling, or an unsuccessful lookup cannot
            // authorize the cross-workspace root.
            let pkg = toml::from_str(config).unwrap();
            for bad in [".".to_string(), top.join("src").display().to_string()] {
                let err = SourceRoots::resolve(&root, &pkg, &|_| Ok(bad.clone()))
                    .err()
                    .unwrap();
                assert_eq!(err.to_string(), "invalid compiler checkout root");
            }
            assert_eq!(
                SourceRoots::resolve(&root, &pkg, &|_| Err("lookup failed".into()))
                    .err()
                    .unwrap()
                    .to_string(),
                "lookup failed",
            );
            let scope = resolve("../../src").unwrap().unwrap();
            assert_eq!(scope.paths(true).unwrap(), ["../../src/*.lean"]);
            let mut sources = SourceCache(Some(scope));
            sources.check("A", Path::new("../../src/A.lean")).unwrap();
            for (name, p) in [
                ("A", "../../../src/A.lean"),
                ("B", "../../src/A.lean"),
                ("A", "../../src/./A.lean"),
                ("A", "../../src//A.lean"),
                ("A", "../../src/A.txt"),
                ("Outside", "../../src/Outside.lean"),
                ("A", "../../src/../src/A.lean"),
                ("A", "../../work/check/src/A.lean"),
                ("A", "../../src/../work/check/src/A.lean"),
                ("A", "/src/A.lean"),
            ] {
                assert!(sources.check(name, Path::new(p)).is_err(), "{p}");
            }
            assert!(resolve("../../../src").is_err());
            assert!(resolve(top.join("src").to_str().unwrap()).is_err());
            let duplicate = format!("{config}\n[[lean_exe]]\nname='app'\nroot='A'\nsrcDir='src'");
            let err = scan(&root, &duplicate, |args| {
                if args[2] == "rev-parse" {
                    return git(args);
                }
                Ok("src/A.lean\0work/check/src/A.lean\0".into())
            })
            .err()
            .unwrap();
            assert_eq!(err.to_string(), "ambiguous module ownership: A");
            symlink(top.join("src"), top.join("redirect")).unwrap();
            assert!(resolve("../../redirect").is_err());
            assert_eq!(
                resolve("../../redirect/../src")
                    .err()
                    .expect("intermediate symlink accepted")
                    .to_string(),
                "redirected Lake source directory"
            );
            let alias = top.join("linked-checkout");
            symlink(&top, &alias).unwrap();
            assert_eq!(
                SourceRoots::resolve(&root, &pkg, &|_| Ok(alias.display().to_string()))
                    .err()
                    .unwrap()
                    .to_string(),
                "invalid compiler checkout root",
            );
            symlink(top.join("src/A.lean"), top.join("src/A.Link.lean")).unwrap();
            assert!(
                sources
                    .check("A.Link", Path::new("../../src/A.Link.lean"))
                    .is_err()
            );
            assert!(outer_lean_paths(&root.join("absent")).unwrap().is_empty());
            assert!(outer_lean_paths(&root).unwrap().is_empty());
            fs::write(root.join("lakefile.toml"), "broken = [").unwrap();
            assert!(outer_lean_paths(&root).is_err());
            // Multi-package pins take precedence over parsing this workspace.
            file(&root, "Reg/lakefile.toml");
            assert!(outer_lean_paths(&root).unwrap().is_empty());
        }

        #[test]
        fn lake_source_directories_follow_targets() {
            let dir = Scratch::named(&env::temp_dir(), "lake-package-roots").unwrap();
            let root = dir.0.canonicalize().unwrap();
            let config = r#"
                name="demo"
                srcDir="lean"
                defaultTargets=["Lib","tool"]
                [[lean_lib]]
                name="Lib"
                roots=["Util.Entry"]
                srcDir="./core"
                [[lean_exe]]
                name="tool"
                root="Cli.Main"
                srcDir="bin"
            "#;
            let files = [
                "lean/core/Util/Entry.lean",
                "lean/core/Util/Entry/Sub.lean",
                "lean/bin/Cli/Main.lean",
                "out/Util/Entry.lean",
            ];
            for f in files {
                file(&root, f);
            }
            let found = scan(&root, config, |args| {
                assert_eq!(
                    args,
                    [
                        "ls-files",
                        "-z",
                        "--cached",
                        "--others",
                        "--exclude-standard",
                        "--",
                        "*.lean"
                    ]
                );
                Ok(files.join("\0") + "\0")
            })
            .unwrap();
            assert_eq!(
                found.modules["Util.Entry"]["source"],
                "lean/core/Util/Entry.lean"
            );
            assert_eq!(
                found.modules["Cli.Main"]["source"],
                "lean/bin/Cli/Main.lean"
            );
            assert_eq!(found.modules["Cli.Main"]["build"], ".");
            // With no srcDir, keep the original single-package naming:
            // "src" remains part of the module and lakefile.lean is ignored.
            file(&root, "src/Raw.lean");
            let direct = scan(&root, "name='plain'", |args| {
                assert_eq!(args[0], "ls-files");
                Ok("src/Raw.lean\0lakefile.lean\0README.md\0".into())
            })
            .unwrap();
            assert_eq!(direct.modules.len(), 1);
            assert!(direct.layout.single);
            assert_eq!(direct.modules["src.Raw"]["source"], "src/Raw.lean");
            let mut package: Package = toml::from_str(config).unwrap();
            // Build directories stay under the workspace's own .lake/build
            // even when the package reads source files from elsewhere.
            package.build = Some("../.lake/build/lib/../tool".into());
            assert_eq!(package.output("part").unwrap(), Path::new("tool"));
            assert_eq!(
                package.output(".").unwrap_err().to_string(),
                "invalid package build directory"
            );
            package.build = Some("/.lake/build".into());
            assert_eq!(
                package.output(".").unwrap_err().to_string(),
                "invalid package build directory"
            );
            for bad in [".lake/building", ".lake/build/../other", "build"] {
                package.build = Some(bad.into());
                assert!(package.output(".").is_err(), "{bad}");
            }
            assert_eq!(found.modules.len(), 3);
            assert_eq!(
                found.release_roots,
                Names::from(["Util.Entry".into(), "Cli.Main".into()])
            );
        }

        #[test]
        fn nested_lake_sources_stay_in_checkout() {
            let dir = Scratch::named(&env::temp_dir(), "lake-nested-roots").unwrap();
            let top = dir.0.canonicalize().unwrap();
            let root = top.join("work/check");
            let config = r#"
                name="nested"
                defaultTargets=["Core","Other"]
                [[lean_lib]]
                name="Core"
                srcDir="../../src"
                [[lean_lib]]
                name="Other"
                srcDir="src"
            "#;
            file(&top, "src/Core.lean");
            file(&top, "src/Other.lean");
            file(&root, "src/Other.lean");
            let found = scan(&root, config, |args| {
                if args[2] == "rev-parse" {
                    assert_eq!(
                        args,
                        ["-C", root.to_str().unwrap(), "rev-parse", "--show-toplevel"]
                    );
                    return Ok(format!("{}\n", top.display()));
                }
                assert_eq!(
                    args,
                    [
                        "-C",
                        top.to_str().unwrap(),
                        "ls-files",
                        "-z",
                        "--cached",
                        "--others",
                        "--exclude-standard",
                        "--",
                        "src/*.lean",
                        "work/check/src/*.lean"
                    ]
                );
                Ok("src/Core.lean\0src/Other.lean\0work/check/src/Other.lean\0".into())
            })
            .unwrap();
            assert_eq!(found.modules["Core"]["source"], "../../src/Core.lean");
            assert_eq!(found.modules["Other"]["source"], "src/Other.lean");
            assert_eq!(found.modules["Core"]["build"], ".");
            // A homonymous file in the shared directory cannot satisfy the
            // required local module when the local source is absent.
            let err = scan(&root, config, |args| {
                if args[2] == "rev-parse" {
                    return Ok(format!("{}\n", top.display()));
                }
                Ok("src/Core.lean\0src/Other.lean\0".into())
            })
            .err()
            .unwrap();
            assert_eq!(err.to_string(), "unknown Lean module: Other");
            assert_eq!(found.modules.len(), 2);
        }
    }

    // verus-boundary 25b41d64228f096f67621f05fabd836a830462d235902381544f1930635abe92 Supply BTreeMap and JSON source observations, the process handle and serde imports decoder to query_headers.
    fn headers(
        names: &[String],
        inventory: &Inventory,
        run: impl FnOnce(&str, [&str; 2], &str) -> Result<(bool, Vec<u8>)>,
    ) -> Result<Vec<Reading>> {
        query_headers(
            names,
            |name| inventory.modules[name]["source"].as_str(),
            run,
            |bytes| Ok(serde_json::from_slice::<Readings>(bytes)?.imports),
            |msg| msg.into(),
        )
    }

    // verus-boundary 5fe41de7deedc1bff5a27974fe9fb867edd6efb99aca93a1816a9f9d832665c9 Spawn the supplied command, write its piped stdin, join the scoped writer and wait for stdout and exit status. Route the two IO results through joined_output.
    fn lean_output(cmd: &str, args: [&str; 2], input: &str) -> Result<(bool, Vec<u8>)> {
        let mut child = Command::new(cmd)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdin = child.stdin.take().ok_or("missing Lean input pipe")?;
        let output = std::thread::scope(|scope| -> Result<_> {
            let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
            let out = child.wait_with_output();
            let write = writer.join().map_err(|_| "header writer failed")?;
            Ok(joined_output(write, out)?)
        })?;
        Ok((output.status.success(), output.stdout))
    }

    // verus-boundary 2230f4c7b6d9db34626af24dddf012a9b040f1be7710fa425e6573b5fb3b79c5 Call graph_for in non-planning mode and project the public graph and interface path.
    pub(crate) fn graph(args: &[OsString]) -> Result<(Value, PathBuf)> {
        graph_for(args, false).map(|(data, layout)| (data, layout.config_dir))
    }

    // verus-boundary 63ba562c4b8a8d054cf334923f359425dc63780958f9a443e8f43b0069301236 Pass the inventory, OS argument decoder and native Lean reader to root_args and graph_from, preserving lookup errors.
    pub(crate) fn graph_for(args: &[OsString], planning: bool) -> Result<(Value, PackageLayout)> {
        let inv = inventory(planning)?;
        let requested = root_args::<Inventory, _, _>(args, |a| a.to_str().map(str::to_owned))?;
        graph_from(inv, requested, |names, inv| {
            headers(names, inv, lean_output)
        })
    }

    // verus-boundary 127b907dea775fbc3411b1abccc14b64a51be42dbe8ced994708fd6f779087f5 Pass the checked query_headers reader to scan_headers, serialize the original graph fields with serde and return the inventory layout separately.
    fn graph_from(
        inv: Inventory,
        requested: Option<Vec<String>>,
        read: impl Fn(&[String], &Inventory) -> Result<Vec<Reading>>,
    ) -> Result<(Value, PackageLayout)> {
        let (roots, graph, external) = scan_headers(&inv, &requested, &read)?;
        Ok((
            json!({"modules":inv.modules,"release_roots":inv.release_roots,"requested":requested,
            "roots":roots,"graph":graph,"external":external}),
            inv.layout,
        ))
    }

    // verus-boundary 580d3748a1a45baada6d13ca139a5ccfb91c509be96193dd7bce66c6769df068 Connect the graph result and native output streams to emit and convert its verified status to ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(emit(
            graph(args),
            |data| println!("{data}"),
            |err| eprintln!("{err}"),
        ))
    }
}
