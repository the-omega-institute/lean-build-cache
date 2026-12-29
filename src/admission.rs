//! Compiler-cache branch of the existing publisher and assignment checks.
//! Copyright 2026 The Omega Institute. Apache-2.0.
//! Translated from .github/actions/lean-cache-shards/run.mjs:357–372,760–762,789–792
//! at 22368a348c494f2659568ee1ad264788e1609cbf. The host supplies its protected
//! branch and workflow filenames. Only compiler and untyped operations enter here.
//! This check runs in addition to the workflow's active parent verification.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Trusted branch ref and filenames from the host's workflow configuration.
pub struct PublisherRefs<'a> {
    pub branch: &'a str,
    pub publisher: &'a str,
    pub child: &'a str,
}

/// GitHub environment strings. Missing variables are empty, never truthy.
pub struct PublisherEnv<'a> {
    pub repository: &'a str,
    pub event: &'a str,
    pub git_ref: &'a str,
    pub workflow_ref: &'a str,
    pub ref_protected: &'a str,
    pub cache_writes: &'a str,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Denied {
    PublisherRequired,
    CompilerChildRequired,
}

pub open spec fn workflow_ref(repo: &str, file: &str, branch: &str) -> Seq<char> {
    repo@ + "/.github/workflows/"@ + file@ + "@"@ + branch@
}

fn matches_workflow(env: &PublisherEnv, file: &str, branch: &str) -> (matches: bool)
    ensures matches == (env.workflow_ref@ == workflow_ref(env.repository, file, branch)),
{
    let mut path = String::new();
    path.push_str(env.repository);
    path.push_str("/.github/workflows/");
    path.push_str(file);
    path.push_str("@");
    path.push_str(branch);
    env.workflow_ref == path.as_str()
}

pub open spec fn compiler_child(refs: &PublisherRefs, env: &PublisherEnv) -> bool {
    env.event@ == "workflow_dispatch"@ && env.workflow_ref@ == workflow_ref(env.repository, refs.child, refs.branch)
}

pub open spec fn permitted(
    refs: &PublisherRefs, env: &PublisherEnv, kind: Option<&str>, allow_compiler_child: bool,
) -> bool {
    let compiler = kind is Some && kind->Some_0@ == "compiler"@;
    (kind.is_none() || compiler)
    && env.git_ref@ == refs.branch@
    && env.ref_protected@ == "true"@ && env.cache_writes@ == "true"@
    && (env.event@ == "schedule"@ || env.event@ == "workflow_dispatch"@
        || (compiler && env.event@ == "push"@))
    && (env.workflow_ref@ == workflow_ref(env.repository, refs.publisher, refs.branch)
        || (allow_compiler_child && compiler && compiler_child(refs, env)))
}

/// The untyped generation write passes None. Only an explicit compiler write
/// adds push as a trigger. Report publication remains with the host.
pub fn require_publisher(
    refs: &PublisherRefs, env: &PublisherEnv, kind: Option<&str>, allow_compiler_child: bool,
) -> (result: Result<(), Denied>)
    ensures
        result == if permitted(refs, env, kind, allow_compiler_child) {
            Ok(())
        } else {
            Err(Denied::PublisherRequired)
        },
{
    let compiler = match kind {
        None => false,
        Some(name) => {
            if name != "compiler" {
                return Err(Denied::PublisherRequired);
            }
            true
        },
    };
    let event = env.event == "schedule" || env.event == "workflow_dispatch"
        || (compiler && env.event == "push");
    let worker = allow_compiler_child && compiler && env.event == "workflow_dispatch"
        && matches_workflow(env, refs.child, refs.branch);
    if !event || env.git_ref != refs.branch || env.ref_protected != "true"
        || env.cache_writes != "true" || (!worker && !matches_workflow(env, refs.publisher, refs.branch)) {
        return Err(Denied::PublisherRequired);
    }
    Ok(())
}

/// runCompilerDispatch first calls requirePublisher, then enforces the
/// child-only rule specifically for compiler-assigned.
pub fn require_compiler_dispatch(
    refs: &PublisherRefs, env: &PublisherEnv, assigned: bool,
) -> (result: Result<(), Denied>)
    ensures
        result == if !permitted(refs, env, Some("compiler"), assigned) {
            Err(Denied::PublisherRequired)
        } else if assigned && !compiler_child(refs, env) {
            Err(Denied::CompilerChildRequired)
        } else {
            Ok(())
        },
{
    require_publisher(refs, env, Some("compiler"), assigned)?;
    if assigned && (env.event != "workflow_dispatch" || !matches_workflow(env, refs.child, refs.branch)) {
        return Err(Denied::CompilerChildRequired);
    }
    Ok(())
}

}
