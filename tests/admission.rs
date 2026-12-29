// Copyright 2026 The Omega Institute. Apache-2.0.
// Rust translation of the compiler publisher cases in lean-cache-shards/test-generation.mjs
// at 22368a348c494f2659568ee1ad264788e1609cbf (lines 365–409, 436–490 and 513–552).
use lean_build_cache::admission::{
    Denied::{CompilerChildRequired, PublisherRequired},
    PublisherEnv, PublisherRefs, require_compiler_dispatch, require_publisher,
};

const CHILD: &str = "owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev";
const REFS: PublisherRefs<'static> = PublisherRefs {
    branch: "refs/heads/dev",
    publisher: "cache-release-publish.yml",
    child: "ci-lean-generation-compile.yml",
};

const ENV: PublisherEnv<'static> = PublisherEnv {
    repository: "owner/repo",
    event: "push",
    git_ref: REFS.branch,
    workflow_ref: "owner/repo/.github/workflows/cache-release-publish.yml@refs/heads/dev",
    ref_protected: "true",
    cache_writes: "true",
};

#[test]
fn only_explicit_compiler_writes_add_push_to_generation_events() {
    for (event, generic, compiler) in [
        ("schedule", Ok(()), Ok(())),
        ("workflow_dispatch", Ok(()), Ok(())),
        ("push", Err(PublisherRequired), Ok(())),
        (
            "pull_request",
            Err(PublisherRequired),
            Err(PublisherRequired),
        ),
        (
            "workflow_run",
            Err(PublisherRequired),
            Err(PublisherRequired),
        ),
        ("", Err(PublisherRequired), Err(PublisherRequired)),
    ] {
        let env = PublisherEnv { event, ..ENV };
        assert_eq!(require_publisher(&REFS, &env, None, false), generic);
        assert_eq!(require_compiler_dispatch(&REFS, &env, false), compiler);
        assert_eq!(
            require_publisher(&REFS, &env, Some("report"), false),
            Err(PublisherRequired)
        );
    }
}

#[test]
fn assignment_requires_a_dispatched_compiler_child_even_for_a_valid_publisher() {
    let parent = PublisherEnv {
        event: "workflow_dispatch",
        ..ENV
    };
    let child = PublisherEnv {
        workflow_ref: CHILD,
        ..parent
    };
    assert_eq!(
        require_compiler_dispatch(&REFS, &parent, true),
        Err(CompilerChildRequired)
    );
    assert_eq!(require_compiler_dispatch(&REFS, &child, true), Ok(()));
    assert_eq!(
        require_compiler_dispatch(&REFS, &child, false),
        Err(PublisherRequired)
    );
    assert_eq!(
        require_publisher(&REFS, &child, None, true),
        Err(PublisherRequired)
    );
    for event in ["push", "schedule", "pull_request", "workflow_run"] {
        let wrong_event = PublisherEnv { event, ..child };
        assert_eq!(
            require_compiler_dispatch(&REFS, &wrong_event, true),
            Err(PublisherRequired)
        );
    }
}

#[test]
fn protected_ref_exact_workflow_and_opt_in_are_all_required() {
    for env in [
        PublisherEnv {
            ref_protected: "false",
            ..ENV
        },
        PublisherEnv {
            ref_protected: "1",
            ..ENV
        },
        PublisherEnv {
            cache_writes: "",
            ..ENV
        },
        PublisherEnv {
            cache_writes: "True",
            ..ENV
        },
        PublisherEnv {
            git_ref: "refs/heads/topic",
            ..ENV
        },
        PublisherEnv {
            repository: "other/repo",
            ..ENV
        },
        PublisherEnv {
            workflow_ref: "other/repo/.github/workflows/cache-release-publish.yml@refs/heads/dev",
            ..ENV
        },
        PublisherEnv {
            workflow_ref: "owner/repo/.github/workflows/ci-current.yml@refs/heads/dev",
            ..ENV
        },
        PublisherEnv {
            workflow_ref: "owner/repo/.github/workflows/cache-release-publish.yml@refs/heads/dev2",
            ..ENV
        },
        PublisherEnv {
            workflow_ref: CHILD,
            event: "workflow_dispatch",
            ref_protected: "false",
            ..ENV
        },
        PublisherEnv {
            workflow_ref: CHILD,
            event: "workflow_dispatch",
            cache_writes: "false",
            ..ENV
        },
    ] {
        assert_eq!(
            require_publisher(&REFS, &env, Some("compiler"), true),
            Err(PublisherRequired)
        );
    }
}

#[test]
fn same_checks_apply_to_another_host_without_reusing_the_first_hosts_refs() {
    let other = PublisherRefs {
        branch: "refs/heads/main",
        ..REFS
    };
    let env = PublisherEnv {
        repository: "org/project",
        git_ref: other.branch,
        workflow_ref: "org/project/.github/workflows/cache-release-publish.yml@refs/heads/main",
        ..ENV
    };
    assert_eq!(require_compiler_dispatch(&other, &env, false), Ok(()));
    assert_eq!(
        require_compiler_dispatch(&REFS, &env, false),
        Err(PublisherRequired)
    );
    assert_eq!(
        require_compiler_dispatch(&other, &ENV, false),
        Err(PublisherRequired)
    );
}
