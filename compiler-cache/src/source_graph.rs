//! Source inventory and scoped import readings for the publication planner.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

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
        path.clean()?;
        if !self.base.file(&path) || !self.base.same_file(&path)? {
            return Err(path.missing_source());
        }
        Ok(())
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
    type Names = BTreeSet<String>;
    pub(crate) const INSPECTOR: &str = "tools/lean-inspector";
    const INTERFACE: &str = "tools/lean-inspector-interface";
    pub(crate) const REG: &str = "tools/lean-inspector-reg";
    const TEMPLATE: &str = "LeanInformationAudit.TemplateEnrollment";

    #[derive(Deserialize)]
    struct Library {
        #[serde(rename = "srcDir")]
        src_dir: Option<PathBuf>,
        name: String,
        roots: Option<Vec<String>>,
        globs: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct Executable {
        #[serde(rename = "srcDir")]
        src_dir: Option<PathBuf>,
        name: String,
        root: Option<String>,
    }

    #[derive(Deserialize)]
    struct Package {
        #[serde(rename = "srcDir")]
        src_dir: Option<PathBuf>,
        name: String,
        #[serde(default, rename = "defaultTargets")]
        defaults: Vec<String>,
        #[serde(rename = "buildDir")]
        build: Option<PathBuf>,
        #[serde(default)]
        lean_lib: Vec<Library>,
        #[serde(default)]
        lean_exe: Vec<Executable>,
    }

    impl Package {
        // verus-boundary de8019470c59ea932f91f0d253327b8348ebb7558ca7ce71dae834e9bfc2b0fc Read and decode the selected directory's lakefile.toml through serde.
        fn load(dir: &str) -> Result<Self> {
            Ok(toml::from_str(&fs::read_to_string(
                Path::new(dir).join("lakefile.toml"),
            )?)?)
        }

        fn output(&self, dir: &str) -> Result<PathBuf> {
            let build = self.build.as_deref().unwrap_or(Path::new(".lake/build"));
            let mut normalized = PathBuf::new();
            for part in Path::new(dir).join(build).components() {
                match part {
                    Component::CurDir => {}
                    Component::Normal(p) => normalized.push(p),
                    Component::ParentDir if normalized.pop() => {}
                    _ => return Err("invalid package build directory".into()),
                }
            }
            let rel = normalized.strip_prefix(".lake/build")?;
            Ok(if rel.as_os_str().is_empty() {
                ".".into()
            } else {
                rel.to_owned()
            })
        }

        fn owns(&self, name: &str) -> bool {
            self.lean_exe
                .iter()
                .any(|e| e.root.as_ref().unwrap_or(&e.name) == name)
                || self.lean_lib.iter().any(|lib| {
                    let roots = lib
                        .roots
                        .as_deref()
                        .unwrap_or(std::slice::from_ref(&lib.name));
                    roots.iter().any(|r| {
                        name == r || name.strip_prefix(r).is_some_and(|s| s.starts_with('.'))
                    }) || lib
                        .globs
                        .as_deref()
                        .unwrap_or_default()
                        .iter()
                        .any(|glob| matches_glob(glob, name))
                })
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

    #[derive(Deserialize)]
    struct Binding {
        revision: String,
        source_dir: PathBuf,
        config_dir: PathBuf,
        build: PathBuf,
        sources: Vec<PathBuf>,
    }

    pub(crate) fn interface_config(root: &Path) -> Result<PathBuf> {
        Ok(interface_binding(root)?.map_or_else(|| PathBuf::from(INTERFACE), |b| b.config_dir))
    }

    fn interface_binding(root: &Path) -> Result<Option<Binding>> {
        let default = root.join(".config/mise/conf.d");
        let profile = "reg-interface.toml";
        if !default.join(profile).is_file() {
            return Ok(None);
        }
        let binary = match env::var_os("TRURETURING_INTERFACE_INVENTORY").filter(|s| !s.is_empty())
        {
            Some(binary) => binary,
            None => {
                let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
                    .filter(|v| !v.is_empty())
                    .map(PathBuf::from)
                    .unwrap_or(default)
                    .canonicalize()?;
                let selection = Command::new("mise")
                    .arg("-C")
                    .arg(&config)
                    .args([
                        "which",
                        "trureturing-interface-inventory",
                        "--tool",
                        "http:trureturing-interface-inventory",
                    ])
                    .env("MISE_OVERRIDE_CONFIG_FILENAMES", profile)
                    .env(
                        "MISE_CEILING_PATHS",
                        config.parent().ok_or("missing config parent")?,
                    )
                    .output()?;
                if !selection.status.success() {
                    return Err("cannot resolve the Reg inventory".into());
                }
                OsString::from(std::str::from_utf8(&selection.stdout)?.trim_end_matches('\n'))
            }
        };
        let result = Command::new(binary).arg(root).output()?;
        if !result.status.success() {
            return Err(format!(
                "Reg inventory failed: {}",
                String::from_utf8_lossy(&result.stderr)
            )
            .into());
        }
        let binding: Binding = serde_json::from_slice(&result.stdout)?;
        for dir in [&binding.source_dir, &binding.config_dir, &binding.build] {
            clean_path(dir)?;
        }
        if !crate::publication_policy::commit_id(binding.revision.as_bytes())
            || binding.sources.is_empty()
            || !binding.build.starts_with("lean-inspector")
            || binding.source_dir.starts_with(INSPECTOR)
        {
            return Err("invalid Reg interface package".into());
        }
        let mut seen = BTreeSet::new();
        for source in &binding.sources {
            if !interface_member(
                source.starts_with(&binding.source_dir),
                lean_file(source),
                !seen.insert(source),
            ) {
                return Err("invalid Reg interface source".into());
            }
            installed(root, source)?;
        }
        let dsl = binding.config_dir.join("lakefile.lean");
        let config = if dsl.is_file() {
            dsl
        } else {
            binding.config_dir.join("lakefile.toml")
        };
        installed(root, &config)?;
        Ok(Some(binding))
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

    fn plan_files(root: &Path) -> Result<String> {
        let profile = root.join("Meta/checkpoint-workspace");
        installed(root, Path::new("Meta/checkpoint-workspace/mise.toml"))?;
        let trusted = env::join_paths([&profile, &root.join(".config/mise/conf.d")])?;
        let mise = || {
            let mut cmd = Command::new("mise");
            cmd.env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
                .env("MISE_TRUSTED_CONFIG_PATHS", &trusted)
                .env("MISE_CEILING_PATHS", root.join("Meta"))
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .env_remove("TRURETURING_CACHE_RUNTIME_HOST")
                .env_remove("TRURETURING_CACHE_RUNTIME_PACKAGE")
                .env_remove("TRURETURING_CACHE_RUNTIME_FILES");
            cmd
        };
        const TOOL: &str = "http:trureturing-compiled-judge-runtime";
        const DRIVER: &str = "trureturing-compiled-judge-runtime";
        if !mise()
            .arg("-C")
            .arg(&profile)
            .args(["exec", TOOL, "--", DRIVER, "--host-root"])
            .arg(root)
            .arg("register-workspace")
            .stdout(Stdio::null())
            .status()?
            .success()
        {
            return Err("cannot register the source Inspector workspace".into());
        }
        let selected = mise()
            .args(["-q", "-C"])
            .arg(&profile)
            .args(["which", "--tool", TOOL, DRIVER])
            .output()?;
        let runtime = PathBuf::from(std::str::from_utf8(&selected.stdout)?.trim_end());
        if !selected.status.success() || !runtime.is_absolute() || !runtime.is_file() {
            return Err("cannot resolve the source Inspector runtime".into());
        }
        let manifest = runtime.canonicalize()?.with_file_name("runtime-files.txt");
        if !manifest.symlink_metadata()?.is_file() {
            return Err("invalid Inspector file manifest".into());
        }
        let files = fs::read_to_string(manifest)?;
        if !files
            .lines()
            .any(|s| Path::new(s).starts_with(INSPECTOR) && lean_file(Path::new(s)))
        {
            return Err("missing Inspector sources in file manifest".into());
        }
        Ok(files)
    }

    fn inspector_sources(
        root: &Path,
        sources: &mut BTreeSet<PathBuf>,
        bound: bool,
        manifest: Option<&str>,
    ) -> Result<bool> {
        let pin = Path::new("Meta/tools-release.json");
        let inspector = |p: &Path| {
            lean_file(p) && from_bundle(p.starts_with(INSPECTOR), p.starts_with(INTERFACE), bound)
        };
        if pin.is_file() {
            let release: Value = serde_json::from_slice(&fs::read(pin)?)?;
            let sha = release["sha256"].as_str().ok_or("missing release digest")?;
            if !crate::publication_policy::lowercase_hex(sha.as_bytes(), 64) {
                return Err("invalid release digest".into());
            }
            let mut file = fs::File::open(format!("build/tools-releases/{sha}.tar.gz"))?;
            if digest(&file)? != sha {
                return Err("incorrect release archive".into());
            }
            file.rewind()?;
            let mut archive = tar::Archive::new(GzDecoder::new(file));
            for item in archive.entries()? {
                let member = item?;
                let p = member.path()?.into_owned();
                if !inspector(&p) {
                    continue;
                }
                installed(root, &p)?;
                if !member.header().entry_type().is_file()
                    || digest(member)? != digest(fs::File::open(&p)?)?
                {
                    return Err(format!("changed Inspector input {}", p.display()).into());
                }
                sources.insert(p);
            }
        } else if let Some(files) = manifest {
            for line in files.lines() {
                let p = Path::new(line);
                if inspector(p) {
                    installed(root, p)?;
                    sources.insert(p.to_owned());
                }
            }
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    type SourceRoots = Layout<PathBuf>;
    impl LakePath for PathBuf {
        type Fault = Box<dyn Error>;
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
        fn resolve(
            root: &Path,
            pkg: &Package,
            git: &impl Fn(&[&str]) -> Result<String>,
        ) -> Result<Option<Self>> {
            // Lake resolves each target below the package source directory.
            // Roots own their descendants, even if only the root is a default
            // release target. Globs also claim modules outside that prefix.
            let mut dirs = BTreeMap::<PathBuf, Vec<String>>::new();
            let package = pkg.src_dir.as_deref().unwrap_or(Path::new("."));
            for lib in &pkg.lean_lib {
                let dir = package.join(lib.src_dir.as_deref().unwrap_or(Path::new(".")));
                let patterns = dirs.entry(dir).or_default();
                for prefix in lib
                    .roots
                    .as_deref()
                    .unwrap_or(std::slice::from_ref(&lib.name))
                {
                    patterns.push(format!("{prefix}.*"));
                }
                patterns.extend(lib.globs.iter().flatten().cloned());
            }
            for exe in &pkg.lean_exe {
                let dir = package.join(exe.src_dir.as_deref().unwrap_or(Path::new(".")));
                dirs.entry(dir)
                    .or_default()
                    .push(exe.root.as_ref().unwrap_or(&exe.name).clone());
            }
            if dirs.is_empty() {
                dirs.insert(package.to_owned(), Vec::new());
            }
            if dirs
                .keys()
                .all(|p| p == Path::new(".") || p.as_os_str().is_empty())
            {
                return Ok(None);
            }
            let nested = dirs
                .keys()
                .any(|p| p.components().any(|c| c == Component::ParentDir));
            let base = if nested {
                let top = git(&[
                    "-C",
                    root.to_str().ok_or("invalid Lake directory")?,
                    "rev-parse",
                    "--show-toplevel",
                ])?;
                let path = PathBuf::from(top.trim_end_matches('\n'));
                if !path.is_absolute() || path.canonicalize()? != path || !root.starts_with(&path) {
                    return Err("invalid compiler checkout root".into());
                }
                path
            } else {
                root.to_owned()
            };
            let workspace = root.strip_prefix(&base)?.to_owned();
            let mut patterns = BTreeMap::<PathBuf, Vec<String>>::new();
            for (dir, selectors) in dirs {
                let raw = dir.to_str().ok_or("non-UTF8 Lake source directory")?;
                if dir.is_absolute() || raw.contains(['\n', '\r']) {
                    return Err("invalid Lake source directory".into());
                }
                let prefix = workspace
                    .iter()
                    .map(|part| part.to_str().ok_or("invalid Lake directory"))
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                let pieces = raw.split('/').collect::<Vec<_>>();
                let normalized: PathBuf = normalize_source(prefix, &pieces)
                    .ok_or("Lake source outside checkout")?
                    .into_iter()
                    .collect();
                let expected = base.join(&normalized);
                let mut step = root.to_owned();
                for part in dir.components() {
                    step.push(part);
                    if step.is_symlink() {
                        return Err("redirected Lake source directory".into());
                    }
                }
                if !expected.is_dir() || root.join(&dir).canonicalize()? != expected {
                    return Err("missing or redirected Lake source directory".into());
                }
                patterns.entry(normalized).or_default().extend(selectors);
            }
            Ok(Some(Self {
                base,
                workspace,
                patterns: patterns.into_iter().collect(),
            }))
        }
    }

    fn workspace_sources(root: &Path) -> Result<Option<SourceRoots>> {
        let file = root.join("lakefile.toml");
        if !file.try_exists()?
            || !single_package(
                root.join("Meta/tools-release.json").try_exists()?,
                false,
                false,
                &|pin| root.join(pin).try_exists(),
                &|| root.join("src/D5Checks/host_lake.py").is_file(),
            )?
        {
            return Ok(None);
        }
        let package: Package = toml::from_str(&fs::read_to_string(file)?)?;
        SourceRoots::resolve(&root.canonicalize()?, &package, &git_sources)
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

    struct Inventory {
        modules: BTreeMap<String, Value>,
        release_roots: Names,
        config_dir: PathBuf,
    }

    fn inventory(planning: bool) -> Result<Inventory> {
        let root = env::current_dir()?.canonicalize()?;
        if Path::new("src/OmegaChecks/strict_lake.py").is_file() {
            return Err("Omega workspaces require the overlay planner".into());
        }
        let archive = regular_pin("Meta/tools-release.json")?;
        let (register, inherit) = inspector_inputs(
            planning,
            archive,
            planning && !archive && regular_pin("Meta/checkpoint-workspace/mise.toml")?,
            env::var_os("TRURETURING_CACHE_RUNTIME_HOST").is_some_and(|p| Path::new(&p) == root),
        );
        // Registration supplies the ignored Lake package declarations used below.
        let manifest = if register {
            Some(plan_files(&root)?)
        } else if inherit {
            Some(env::var("TRURETURING_CACHE_RUNTIME_FILES")?)
        } else {
            None
        };
        let binding = interface_binding(&root)?;
        let single = single_package(
            archive,
            manifest.is_some(),
            binding.is_some(),
            &regular_pin,
            &|| Path::new("src/D5Checks/host_lake.py").is_file(),
        )?;
        let mut packages = BTreeMap::new();
        let dirs: &[&str] = if single {
            &["."]
        } else {
            &[".", "Reg", REG, INTERFACE]
        };
        for &dir in dirs {
            if dir == INTERFACE && binding.is_some() {
                continue;
            }
            let pkg = Package::load(dir)?;
            let build = pkg.output(dir)?;
            packages.insert(dir, (pkg, build));
        }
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

    fn collect(
        root: &Path,
        packages: &BTreeMap<&str, (Package, PathBuf)>,
        single: bool,
        manifest: Option<&str>,
        binding: Option<Binding>,
        git: impl Fn(&[&str]) -> Result<String>,
    ) -> Result<Inventory> {
        let interface = binding
            .as_ref()
            .map_or(Path::new(INTERFACE), |b| b.source_dir.as_path());
        let mut sources = BTreeSet::new();
        let mut roots = if single {
            vec!["*.lean"]
        } else {
            vec!["D5", "Reg", "src", "Trureturing.lean"]
        };
        if !single && !inspector_sources(root, &mut sources, binding.is_some(), manifest)? {
            roots.push(INSPECTOR);
            if binding.is_none() {
                roots.push(INTERFACE);
            }
        }
        if let Some(binding) = &binding {
            sources.extend(binding.sources.iter().cloned());
        }
        let layout = if single {
            SourceRoots::resolve(root, &packages["."].0, &git)?
        } else {
            None
        };
        let mut args = Vec::new();
        let scoped;
        if let Some(scope) = &layout {
            if !scope.workspace.as_os_str().is_empty() {
                args.extend([
                    "-C",
                    scope
                        .base
                        .to_str()
                        .ok_or("invalid compiler checkout root")?,
                ]);
                scoped = scope.paths(false)?;
                roots = scoped.iter().map(String::as_str).collect();
            }
        }
        args.extend([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
        ]);
        args.extend(roots);
        sources.extend(
            git(&args)?
                .split('\0')
                .filter(|n| !n.is_empty())
                .map(PathBuf::from),
        );
        let mut modules = BTreeMap::new();
        let mut release_roots = Names::new();
        let globs = single
            .then(|| packages["."].0.release_globs())
            .transpose()?;
        for p in sources {
            if !lean_file(&p) {
                continue;
            }
            let (p, name) = if let Some(scope) = &layout {
                clean_path(&p)?;
                let Some(name) = scope.module(&p)? else {
                    continue;
                };
                installed(&scope.base, &p)?;
                (scope.workspace.relative(&p), name)
            } else {
                installed(root, &p)?;
                let relative = if single {
                    &p
                } else {
                    p.strip_prefix("src")
                        .or_else(|_| p.strip_prefix(INSPECTOR))
                        .or_else(|_| p.strip_prefix(interface))
                        .unwrap_or(&p)
                };
                let name = relative
                    .with_extension("")
                    .to_str()
                    .ok_or("non-UTF8 source")?
                    .replace('/', ".");
                (p, name)
            };
            let owner = if single {
                "."
            } else if p.starts_with(INSPECTOR) {
                if packages[REG].0.owns(&name) {
                    REG
                } else {
                    INSPECTOR
                }
            } else if p.starts_with(interface) {
                INTERFACE
            } else if p.starts_with("Reg") {
                "Reg"
            } else {
                "."
            };
            let (package, build) = if owner == INSPECTOR {
                ("leanInspector", Path::new("lean-inspector/producer"))
            } else if let (INTERFACE, Some(binding)) = (owner, &binding) {
                ("leanInspectorInterface", binding.build.as_path())
            } else {
                let (pkg, build) = &packages[owner];
                (pkg.name.as_str(), build.as_path())
            };
            let row = json!({"package":package,"build":build,"source":p,"extra_builds":[],"shared_builds":[],
                "report":false,"report_utility":null,"conditional_backends":false,"plugin_input":false});
            if modules.insert(name.clone(), row).is_some() {
                return Err(format!("ambiguous module ownership: {name}").into());
            }
            if let Some(globs) = &globs {
                if globs.iter().any(|glob| matches_glob(glob, &name)) {
                    release_roots.insert(name);
                }
            } else if p.starts_with("D5")
                || p.starts_with("Reg")
                || p == Path::new("Trureturing.lean")
            {
                release_roots.insert(name);
            }
        }
        if let Some(globs) = globs {
            for glob in globs {
                if !glob_suffix(glob.as_bytes()) && !release_roots.contains(&glob) {
                    return Err(format!("unknown Lean module: {glob}").into());
                }
            }
        }
        Ok(Inventory {
            modules,
            release_roots,
            config_dir: binding.map_or_else(|| PathBuf::from(INTERFACE), |b| b.config_dir),
        })
    }

    #[derive(Deserialize)]
    struct Readings {
        imports: Vec<Reading>,
    }

    #[derive(Deserialize)]
    struct Reading {
        errors: Vec<Value>,
        result: Option<Header>,
    }

    #[derive(Deserialize)]
    struct Header {
        imports: Vec<Import>,
    }

    #[derive(Deserialize)]
    struct Import {
        module: String,
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;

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
            assert!(resolve("../../redirect/../src").is_err());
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
            assert_eq!(found.modules.len(), 2);
        }
    }

    fn headers(names: &[String], inventory: &Inventory) -> Result<Vec<Reading>> {
        let mut input = String::new();
        for name in names {
            input.push_str(
                inventory.modules[name]["source"]
                    .as_str()
                    .ok_or("missing module source")?,
            );
            input.push('\n');
        }
        let mut child = Command::new("lean")
            .args(["--deps-json", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdin = child.stdin.take().ok_or("missing Lean input pipe")?;
        let output = std::thread::scope(|scope| -> Result<_> {
            let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
            let out = child.wait_with_output();
            writer.join().map_err(|_| "header writer failed")??;
            Ok(out?)
        })?;
        if !output.status.success() {
            return Err("Lean header reader failed".into());
        }
        let data: Readings = serde_json::from_slice(&output.stdout)?;
        if !complete(names.len(), data.imports.len()) {
            return Err("wrong number of Lean headers".into());
        }
        Ok(data.imports)
    }

    pub(crate) fn graph(args: &[OsString]) -> Result<(Value, PathBuf)> {
        graph_for(args, false)
    }

    pub(crate) fn graph_for(args: &[OsString], planning: bool) -> Result<(Value, PathBuf)> {
        let inv = inventory(planning)?;
        let requested: Option<Vec<String>> = if args.is_empty() {
            None
        } else {
            Some(
                args.iter()
                    .map(|a| a.to_str().map(str::to_owned).ok_or("invalid root"))
                    .collect::<std::result::Result<_, _>>()?,
            )
        };
        let roots: Names = if let Some(names) = &requested {
            names.iter().cloned().collect()
        } else {
            inv.modules
                .keys()
                .filter(|name| {
                    default_root(inv.release_roots.contains(*name), name.as_str() == TEMPLATE)
                })
                .cloned()
                .collect()
        };
        for root in &roots {
            if !inv.modules.contains_key(root) {
                return Err(format!("unknown Lean module: {root}").into());
            }
        }
        let mut graph = BTreeMap::new();
        let mut external = BTreeMap::new();
        let mut pending = roots.clone();
        let mut seen = roots.clone();
        while !pending.is_empty() {
            let wave: Vec<_> = std::mem::take(&mut pending).into_iter().collect();
            for batch in wave.chunks(batch_size(wave.len())) {
                let readings = headers(batch, &inv)?;
                for (name, header) in batch.iter().zip(readings) {
                    if !header.errors.is_empty() {
                        return Err(format!("invalid Lean header: {name}").into());
                    }
                    let mut local = Names::new();
                    let mut outside = Names::new();
                    for import in header.result.ok_or("missing Lean header")?.imports {
                        let dep = import.module;
                        if dep.is_empty() {
                            return Err("empty imported module name".into());
                        }
                        let internal = inv.modules.contains_key(&dep);
                        if discover(internal, seen.contains(&dep)) {
                            seen.insert(dep.clone());
                            pending.insert(dep.clone());
                        }
                        if internal {
                            local.insert(dep);
                        } else {
                            outside.insert(dep);
                        }
                    }
                    graph.insert(name.clone(), local);
                    external.insert(name.clone(), outside);
                }
            }
        }
        Ok((
            json!({"modules":inv.modules,"release_roots":inv.release_roots,"requested":requested,
            "roots":roots,"graph":graph,"external":external}),
            inv.config_dir,
        ))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match graph(args) {
            Ok((data, _)) => {
                println!("{data}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{err}");
                ExitCode::FAILURE
            }
        }
    }
}
