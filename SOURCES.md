# Compiler cache sources

Copyright 2026 The Omega Institute. The following ports use the [Apache License 2.0](.chrono-harness/licenses/trureturing-Apache-2.0.txt).
The [compiler publication](https://github.com/the-omega-institute/trureturing-harness-lean/blob/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/Cargo.toml#L6)
and [module plan](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/Cargo.toml#L6)
packages both declare that license.

[Run 52521946171](https://github.com/the-omega-institute/trureturing/actions/runs/52521946171)
selected [compiler-pin](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/Meta/compiler-pin/mise.toml)
and [module-plan](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/Meta/module-plan/mise.toml)
at different revisions. The links below identify the code used for each step.
These links supply source attribution only. Running this library needs no access to those repositories.

| Local module | Original | Scope and changes |
| --- | --- | --- |
| [admission](src/admission.rs) | [Publisher](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L357-L372) and [assignment](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L760-L792), [license](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/LICENSE) | Translate compiler and untyped checks to Rust. The host supplies the branch and workflow names. Keep the active parent and attempt checks in the workflow. |
| [module_publication](src/module_publication.rs) | [Publisher](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/src/module_publication.rs#L1-L24) and [promotion status](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/src/module_publication.rs#L81-L100) | Expose the existing decisions from the [release pin](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/Meta/module-promotion/mise.toml) under the [package license](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/Cargo.toml#L6). |
| [module_promotion](src/module_promotion.rs) | [Index transfer](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/src/module_promotion.rs#L1-L131) and [confirmation](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/src/staged_compiler.rs#L84-L102) | Retain the compiler decisions and proofs. Supply the nonempty expected repository from trusted host policy. Reuse the shared byte and digest comparisons. |
| [Admission tests](tests/admission.rs) and [promotion tests](tests/module_promotion.rs) | [Action](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/test-generation.mjs#L365-L408), [publisher](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/tests/publication.rs#L34-L68), [status](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/tests/publication.rs#L194-L231) and [staged index](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/tests/staged_compiler.rs#L49-L96) | Use decoded Rust inputs for the compiler cases. Actual asset reads, workflow permissions and publication require independent evidence. |
| [compiler_pin](src/compiler_pin.rs) | [c37db215](https://github.com/the-omega-institute/trureturing-harness-lean/blob/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/src/compiler_pin.rs#L1-L144) | Protected tip, artifact, retry and history decisions. Expose original functions and fields to Rust callers. |
| [pin_selection](src/pin_selection.rs) | [c37db215](https://github.com/the-omega-institute/trureturing-harness-lean/blob/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/src/pin_selection.rs#L1-L490) | Select from first-parent history via caller-supplied observations. Export types and specifications. Mark the three specifications referring to callback postconditions as prophetic for the pinned Verus compiler. |
| [publication_policy](src/publication_policy.rs) | [c37db215](https://github.com/the-omega-institute/trureturing-harness-lean/blob/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/src/publication_policy.rs) lines 1–80, 154–226, 292–325 | Shared comparisons, checkout, tags, releases, inputs and physical ownership also used by [0932320c](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/publication_policy.rs). Express sequence equality with the vstd macro. Retain the distinction between compiler and report labels. |
| [policy](src/policy.rs) | [0932320c](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/policy.rs) | Share the same byte comparison. This step compares already decoded identities, membership and archive readings. [Publication and input validation](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/main.rs#L195-L259) must precede it. |
| [Rust tests](tests/compiler.rs) | [pin](https://github.com/the-omega-institute/trureturing-harness-lean/blob/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/src/compiler_pin.rs#L498-L612), [history](https://github.com/the-omega-institute/trureturing-harness-lean/blob/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/src/pin_selection.rs#L887-L1056), [archive](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/main.rs#L26-L54), [admission](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/tests/admission.py#L161-L206) | Feed decoded observations to the original decisions, preserving the three archive inputs and hashing their actual bytes. Transport, parsing and installation are separate steps. |

The [checkpoint code](src/transport.rs) ports the [download budget](https://github.com/the-omega-institute/trureturing-harness-lean/blob/da8716313f1d27c0ddf4d7dee3299e275fb01a2f/compiler-cache/src/module_promotion.rs#L329-L343)
and [GET handling](https://github.com/the-omega-institute/trureturing-harness-lean/blob/da8716313f1d27c0ddf4d7dee3299e275fb01a2f/compiler-cache/src/module_promotion.rs#L2685-L2848).
The [Rust tests](tests/transport.rs) supply command, clock and filesystem observations in place of external programs.
Checkpoint admission, addresses, lookup and inventory follow the [original action](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L567-L686)
and its [tests](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/test-generation.mjs#L513-L635).
The host supplies its protected ref. The SDK still owns archive I/O at this boundary.

Module imports use the shared library path under both Cargo and Verus. The proof root
enables the original loop attribute support only for verification. The CLI still
performs the local Lake inspection described in the [README](README.md).

## Compiler key inputs

[compiler_keys.rs](src/compiler_keys.rs) uses [module-plan at 0932320c](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/compiler_keys.rs#L215-L235).
The proof expands the first component of an import and the original string patterns.
The three package fingerprints come from the caller.
[The eight fields of keyed_targets](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/compiler_keys.rs#L636-L675)
are exposed as the tuple for one target. Its serialized JSON retains dependency order.
The [environment](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/bin/trureturing-compiler-publication.rs#L255-L294)
and the publication checks for unique Mathlib resolution, overrides and leaf identity
come from that same version. The Mathlib lookup is specific to that reader.

[observer_io.rs](src/observer_io.rs) uses the [deployed encoder](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/staged_compiler.rs#L521-L540),
now in [observer_io.rs upstream](https://github.com/the-omega-institute/trureturing-harness-lean/blob/58fe3106681442791fa5456c1f05ea80080e5e6f/compiler-cache/src/observer_io.rs#L20-L46).
The verified loop receives UTF-16 words in order and spells out the original lowercase
four-digit formatting. The external operations are serde_json serialization, standard
Unicode conversion and SHA-256. The [Rust tests](tests/compiler_keys.rs) compare the
bytes with the original formatter and exercise the [original source key cases](https://github.com/the-omega-institute/trureturing-harness-lean/blob/58fe3106681442791fa5456c1f05ea80080e5e6f/compiler-cache/tests/compiler_checkout.rs#L195-L272)
at the decoded input boundary.

The [fixture](tests/compiler-inputs.json) uses the [published compiler index](https://github.com/the-omega-institute/trureturing/releases/tag/lean-modules-22368a348c494f2659568ee1ad264788e1609cbf),
asset 965171248, SHA-256 `8ab9b33d4180343e811eb0b9aa0c85f97218960600e61c9e80d3fc95ac65d387`.
Module paths identify the corresponding files at the recorded source revision.
The sample contains their SHA-256 readings, imports, index keys and ordered dependency
keys. The package and settings arrays are projections of the [lock](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/lake-manifest.json)
and [configuration](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/lakefile.toml).
The fixture supplies these projections. It covers neither live graph discovery nor authorization.

## Compiler publication package

The [initial import](https://github.com/the-omega-institute/lean-build-cache/commit/ff5eddadfdd585ff01ebae7dc3acc8ccdc9414a7)
preserves all 111 entries in the [#631 package](https://github.com/the-omega-institute/trureturing-harness-lean/tree/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache),
including the Cargo manifest, lockfile, binary entry points, Lean resources and tests.
Its Git tree is `18ae4d4be826c0da5d805795d892a5037f33fcae`. The publisher also
includes [scoped_install.rs](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/tools/shared/scoped_install.rs),
blob `5216b42c4651af9bdc87833245df1d656b989e8f`. The package declares Apache-2.0.

The [deployed command inventory](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1105#issuecomment-8190797248)
for run 52521946171 used several releases. Planning used #631. The assignment
launcher selected [#563](https://github.com/the-omega-institute/trureturing-harness-lean/blob/e4ba6ef27a9a8d3cd08393fa7b6ea619f13b36b6/compiler-cache/src/assigned_units.rs).
Shards used [#589](https://github.com/the-omega-institute/trureturing-harness-lean/blob/da8716313f1d27c0ddf4d7dee3299e275fb01a2f/compiler-cache/src/module_promotion.rs)
and staging used [#347](https://github.com/the-omega-institute/trureturing-harness-lean/blob/9e0b4f33b95583dc05dc4871a33267b11b6c38ec/compiler-cache/src/module_promotion.rs).
Promotion used [#334](https://github.com/the-omega-institute/trureturing-harness-lean/blob/59438b06dd7779568a9fbdfe5bb41d8554d8fa51/compiler-cache/src/module_promotion.rs).
The local package uses one publication binary.

| Local path under `compiler-cache` | Fixed source and scope |
| --- | --- |
| `src/compiler_pin.rs`, `src/pin_*.rs`, catalog transport, rate, operation budget and sparse manifest | [#1003](https://github.com/the-omega-institute/trureturing-harness-lean/tree/c37db21571d9cdfb19f13b6555ed7540a2c382b0/compiler-cache/src) with the configured repository and branch. The compiler-only history decision follows [history_plan](https://github.com/the-omega-institute/trureturing-harness-lean/blob/1dd1368b5113f7c990177e7be35c3371b225f10b/compiler-cache/src/pin_transport.rs#L83-L116). |
| `src/release_catalog.rs`, `src/staged_asset.rs`, `src/staged_compiler.rs` | [#668](https://github.com/the-omega-institute/trureturing-harness-lean/tree/5bdfac718488eae3e01a57d9006974351505405b/compiler-cache/src) supplies the Rust observer. Verify optional cached bytes against the Release metadata. Its staged check does not install Lean files. |
| `src/compiler_checkout.rs`, `src/module_promotion.rs`, `src/module_publication.rs`, `tests/compiler_checkout.rs` | The compiler branch of [#1116](https://github.com/the-omega-institute/trureturing-harness-lean/tree/66a89cea83ebcce496b8e896594716f85606db3b/compiler-cache) binds replay and cold planning to one source. Keep the host operation name `module-plan`, the original checkout commands and the #631 layout, recovery and persistence APIs. The standalone replay returns 3 for a confirmed miss. |
| `src/compiler_receipts.rs` | Reuse [physical receipt selection and recording](https://github.com/the-omega-institute/trureturing-harness-lean/blob/66a89cea83ebcce496b8e896594716f85606db3b/compiler-cache/src/receipt_selection.rs) and the [worker prerequisite cases](https://github.com/the-omega-institute/trureturing-harness-lean/blob/66a89cea83ebcce496b8e896594716f85606db3b/compiler-cache/src/compiler_receipts.rs) in the original #631 module. |
| `src/plan_action.rs`, `src/dispatch_action.rs`, `src/compiler_checkpoint.rs`, `src/checkpoint_sdk.rs` | Shared process I/O and Rust translations of the compiler operations in [run.mjs](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L357-L942), using the root library's admission and transport decisions. |
| `src/publication_action.rs`, `tests/fixtures/promotion.rs` | Translate the compiler [stage](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L944-L957) and [promotion](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L1179-L1192) operations. Run the [original transfer cases](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/tests/staged_compiler.rs#L8441-L8736) with Git and GitHub responses supplied by Rust doubles. |
| `src/module_shard.rs` | The [#641 route](https://github.com/the-omega-institute/trureturing-harness-lean/blob/e4453739eb25d4e8df63fc94afa1b7ae93bb88b5/tools/compiled-judge-runtime/src/runtime/native/module_shard.rs#L199-L301) and its [addressed compiler restore](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_module_cache.py#L1104-L1172) use the #668 candidate reader and the #631 installer. Retain the installer's clean checkout requirement. Only compiler targets supplied in a file are supported here. |
| `src/bin/compiler-release-coordinator.rs` | The [Python coordinator](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/scripts/compiler-release-coordinator.py) and its [tests](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/scripts/test-compiler-release-coordinator.py) translated to Rust. Resolve the publisher and dispatch classifier beside the coordinator. |
| `src/source_graph.rs`, `src/compiler_keys.rs`, `src/module_page.rs`, `src/assigned_units.rs` | Bind the root Lake package and its declared targets. Accept an exact mathlib input revision only when it equals the resolved commit. Run the original batches of Lake targets in the prepared root. Omit the original host's report links for bound compiler releases. |
| `tests/compiler_checkout.rs`, `tests/fixtures/` | Use the [upstream Rust doubles](https://github.com/the-omega-institute/trureturing-harness-lean/blob/d082fbc40245173028bf205046e9b2c0085e3449/compiler-cache/tests/compiler_checkout.rs) and [staged scenarios](https://github.com/the-omega-institute/trureturing-harness-lean/blob/1dd1368b5113f7c990177e7be35c3371b225f10b/compiler-cache/tests/staged_compiler.rs). Keep subprocess responses in Rust. |

For [#83](https://github.com/the-omega-institute/lean-build-cache/issues/83)
the [assignment launcher](https://github.com/the-omega-institute/trureturing-harness-lean/blob/e2098ebffbec3d09d835c4e963a72765d6ccd96d/tools/compiled-judge-runtime/src/runtime.rs#L718-L729) uses the
[exit 5 rule](https://github.com/the-omega-institute/trureturing-harness-lean/blob/e2098ebffbec3d09d835c4e963a72765d6ccd96d/tools/compiled-judge-runtime/src/policy.rs#L109-L113) and the
[Tools revision in its package](https://github.com/the-omega-institute/trureturing-harness-lean/blob/e2098ebffbec3d09d835c4e963a72765d6ccd96d/tools/compiled-judge-runtime/package.py#L13-L29)
([Apache-2.0](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/LICENSE)).
The direct worker retains exit 5. After that exit, `dispatch_action.rs`
can resume the same coherent assignment in Rust when its plan includes
legacy checkpoints and needs no special builds.

For [#90](https://github.com/the-omega-institute/lean-build-cache/issues/90)
the same launcher also returns a completed assignment when the DAG omits
`coherent` or sets it to `false` and `legacy` is absent or null.
After [checking all receipts](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_module_dag.py#L369-L401)
and [assignment prerequisites](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_module_dag.py#L471-L492),
`assigned_units.rs` follows the [completed-unit branch](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_module_dag.py#L665-L688)
for every assigned key. It publishes only those checked rows through the
usual authorization and checkout checks, without starting a workspace
worker. The Rust handoff tests extend the original receipt reuse case
below to both flag forms, partial batches and invalid receipts. Other
unsupported plans keep their original error.

| Rust code under `compiler-cache/src` | Original behavior and tests |
| --- | --- |
| `assigned_units.rs`, `module_promotion.rs` | The [unit loop](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_module_dag.py#L607-L688) tries historical frames after ordinary seeds. The Rust assignment tests cover [receipt reuse](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/test_lean_module_cache.py#L739) and [frame selection](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/test_lean_module_cache.py#L1000), including continued Lake work after a failed seed. |
| `legacy_receipt.rs`, `legacy_frames.rs`, `legacy_install.rs` | Keep the [requested subset](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_module_cache.py#L628-L649), [physical order and install scope](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_cache_generation.py#L184-L243) and [frame inventory](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_release_index.py#L217-L257). Frame and installation tests exercise the reader side of [inherited volumes](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/test_lean_cache_generation.py#L113) and [bad digests](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/test_lean_cache_generation.py#L614). |
| `legacy_discovery.rs`, `staged_asset.rs` | Resolve the [volume](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_generation_remote.py#L93-L111) and [read its byte range](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_generation_objects.py#L130-L215). Rust doubles cover [redirects, explicit ranges and short reads](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/test_lean_cache_generation.py#L207-L360). |

For [#93](https://github.com/the-omega-institute/lean-build-cache/issues/93),
`compiler_pending.rs` keeps the [batch launcher's installation check](https://github.com/the-omega-institute/trureturing-harness-lean/blob/da8716313f1d27c0ddf4d7dee3299e275fb01a2f/compiler-cache/src/compiler_pending.rs#L501-L582).
Ordinary compiler DAGs with missing or false `coherent` follow the
[historical worker](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L960-L1097)
in Rust when a [worker snapshot](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_dag.py#L177-L213)
is present. Any of `environment`, `files` or `modules` starts validation,
including null or incomplete input. The checkout still handles layouts
without any snapshot fields and snapshots with
[extra or shared build directories](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L210-L252).
`assigned_units.rs` restores [owned members and rebuilds misses](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_dag.py#L473-L604).
`module_promotion.rs` preserves the [split address](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_remote.py#L1077-L1089)
and [Release then Actions writes](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_remote.py#L891-L910)
without adding assembly data. [Timeout validation](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_remote.py#L308-L327)
precedes reading the receipt file. The legacy session sees the same setting
and has no volume requests for an empty unit assignment. Every valid lane
prepares its output directory. Only a saved group updates `worker.json`.
The proof models the observed snapshot, receipt,
free space, Lake, filesystem and publication results. Native adapters supply
those observations and encode the worker counters.
[Tools license, Apache-2.0](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/LICENSE)

For [#96](https://github.com/the-omega-institute/lean-build-cache/issues/96),
the same Tools revision and Apache-2.0 license apply to the ordinary
[matrix worker](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L960-L1097).
The existing batch accepts typed compiler plans. An absent `compiler_dag`
selects this path only when `legacy` is absent or null and the checkout lacks
the [overlay marker](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L49-L148)
observed by `source_graph.rs`. A present null DAG still goes through the
original launcher. A plan without `kind` still fails batch admission.

| Rust file | Original behavior and verification scope |
| --- | --- |
| `compiler_pending.rs` | After assignment, installation and output checks, recheck plan identity. Apply the [256 lane limit](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_remote.py#L308-L327) before the timeout and receipt reads. Use the existing duplicate-rejecting decoder for the [bounded worker reads](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_generation_index.py#L24-L35). Expand splits, compare checkout, read the specified base and resolve completed rows in that order. Keep the [partial index](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L666-L668) across groups even after low-space eviction. Checkpoint counts after saving the entire group. |
| `compiler_keys.rs`, `source_graph.rs` | Recompute [checkout targets](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L327-L426) with the compiled package settings and compare every row, omitting only the planned top-level `shard`. Reads follow the existing Rust graph order. Error order among simultaneous failures in multiple packages can differ from Python set iteration. |
| `module_promotion.rs` | Resolve the [explicit base](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_remote.py#L783-L808) in the configured repository. An invalid index cache entry falls back to the same Release asset. [Restore](https://github.com/the-omega-institute/trureturing-tools/blob/865a9dbfa61b368ce78cde0dca1eda9e8f088400/tools/scripts/worktree/lean_module_cache.py#L755-L830) matching members from partial rows first, then request only missing members from the base. Preserve physical owners. A failed selected archive stops the batch. The current Rust transport, ref checks and published-owner requirements apply. |
| `assigned_units.rs` | Reuse the bound Lake launcher. Only terminal missing roots are passed for this ordinary path. The [incremental regression](https://github.com/the-omega-institute/trureturing-tools/blob/579eb97458c8ea2f1eb3b3571cae19fe3ba8cb1d/tools/scripts/worktree/test_lean_module_cache.py#L795-L822) supplies the A, B and C reuse pattern. The checkout test uses the deployed revision's effective lock projection for its actual keys. |

The worker proof covers selection, call order, error propagation, missing
roots and counters over observed results. Its assumptions include ordered
JSON and set iteration, native encoding and decoding, checkout observations,
archive and cache transports, installation, file operations and process
results. A completed-group receipt skips that group without downloading its
payload. The batch receipt alone cannot certify payload recovery.

The strict publication proof covers decisions over observed worker exits,
read progress, frame selection and install outcomes. Its external assumptions
include process and clock observations, JSON and HTTP decoding, gzip, tar,
hashing and filesystem operations. Each native boundary records its reason
and source digest. For [legacy intervals](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/worktree/lean_generation_objects.py#L97-L116),
the reader observes progress on the local socket carrying unbuffered curl
output. Each receive can wait up to 120 seconds. The remaining assignment
budget limits the entire request. A stalled stream keeps only committed
blocks and consumes the usual retry budget. Whole-asset requests retain
their 120-second total cap.

For [#19](https://github.com/the-omega-institute/lean-build-cache/issues/19)
the port raises the original 128 MiB limit to 1 GiB for `compiler-plan-v2.json`
alone. The writer, pin selector and Release reader share the exact name and
size policy in [publication_policy.rs](compiler-cache/src/publication_policy.rs).
The staged reader accounts for the single LF appended to the local plan by
the checkout operation. v1 plans, indexes, layouts, catalogs and shard
manifests retain the 128 MiB limit. Readers still verify the original asset
format, length and digest. [v2 size change and boundary tests](https://github.com/the-omega-institute/lean-build-cache/commit/b21e5ff50d4dc26b7b4feff3ed7f0ce0f787cb89)

The [#13 checkout and prepare work](https://github.com/the-omega-institute/lean-build-cache/issues/13)
uses the production package in this repository. The installed publisher
provides `module-plan`, `replay-compiler-plan` and `compiler-coordinate-prepare`.
The root-crate planner proposed in PR #30 preserves earlier source and
regression evidence for the compiler predicates and the original launcher.
Its public `PlanPublisher` is exercised by that PR's Rust tests. The checked
gln and Trureturing workflows call their pinned publisher binaries.
[PR #30 fixed source](https://github.com/the-omega-institute/lean-build-cache/commit/304e251002427ea7aae76c8324b070bedfbbfae0)
· [Installed planner and replay cases](https://github.com/the-omega-institute/lean-build-cache/commit/9bdeb2fb13da2e8ccb61175d1abbeb2e63d86a46)

The host supplies Git, gh, curl, the pinned Lean and Lake toolchain and the
resolved package dependencies. Put [chrono-ci 0.2.0](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/Meta/publisher-dispatch/mise.toml)
beside the two binaries for dispatch. Set `TRURETURING_COMPILER_SHARD_STAGER`
to the absolute path of the verified [chrono-host-release 0.2.3](https://github.com/chrono-harness/chrono-harness-host-release/releases/tag/v0.2.3)
binary for shard uploads.

Set `LEAN_CACHE_ACTION_PATH` to an absolute checkout of [actions/cache](https://github.com/actions/cache/tree/3edfce9056124e459a23f683a21433670d47daca).
The bound publisher checks the restore-only and save-only bundles and runs
them under Node 24 with the Actions v2 runtime. The original script imported
`@actions/cache` 5.3.0. These unmodified bundles use 6.2.0 and do not return
the numeric save ID. Confirm the original key by reading the bytes back.
Mocked responses cannot demonstrate interoperability with the hosted service.
