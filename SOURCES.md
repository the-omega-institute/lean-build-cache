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

**Compiler planning and replay**

The module-plan recipe above pins [compiler-cache 133.pr.631](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/Cargo.toml).
These 17 files under `src/` take 57 decisions and their Verus contracts from
[the same filenames under compiler-cache/src](https://github.com/the-omega-institute/trureturing-harness-lean/tree/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src).
They expose the functions and import the shared publication policy through
the library. The original runtime modules remain outside this port.

| Decisions | Local files |
| --- | --- |
| Source, graph and reuse | [compiler_checkout](src/compiler_checkout.rs), [source_graph](src/source_graph.rs), [compiler_selection](src/compiler_selection.rs), [compiler_imports](src/compiler_imports.rs), [compiler_archive](src/compiler_archive.rs) |
| Physical shards, units and workers | [compiler_layout](src/compiler_layout.rs), [shard_plan](src/shard_plan.rs), [compiler_schedule](src/compiler_schedule.rs), [compiler_workers](src/compiler_workers.rs) |
| Recovery and publication | [compiler_recovery](src/compiler_recovery.rs), [compiler_pending](src/compiler_pending.rs), [compiler_receipts](src/compiler_receipts.rs), [compiler_writer](src/compiler_writer.rs) |
| Earlier checkpoint format | [legacy_keys](src/legacy_keys.rs), [legacy_discovery](src/legacy_discovery.rs), [legacy_receipt](src/legacy_receipt.rs), [compiler_legacy](src/compiler_legacy.rs) |

[Request checks](src/plan/module_publication.rs) take the compiler branch of
[module_publication.rs](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/module_publication.rs#L33-L55)
(lines 33–55, 145–179, 297–331 and 419–432). The host supplies the protected
workflow, decoded numbers and layout observations.
[Replay checks](src/plan/module_promotion.rs) carry over
[missing_plan and saved_plan](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/module_promotion.rs#L231-L243).
The [original replay command](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/module_promotion.rs#L5162-L5224)
also authenticates the checkout and reads the Release. Those operations remain
the caller's responsibility.

[plan.rs](src/plan.rs) translates the compiler planning branch of
[run.mjs](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L844-L942) and its
[fallback](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/run.mjs#L958-L965) into Rust.
The caller provides command results, JSON decoding and file operations.
Only replay status 3 selects a cold planner.

[Decision tests](tests/plan.rs) use inputs from
[staged_compiler.rs](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/tests/staged_compiler.rs)
and the [measured split case](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/src/shard_plan.rs#L319-L326).
[Action tests](tests/plan_action.rs) adapt
[publication.rs](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/tests/publication.rs#L34-L132),
[checkout](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/tests/staged_compiler.rs#L3563-L3606),
[replay](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0932320c4d359c3a8f4b163cf10eb75c6f08add1/compiler-cache/tests/staged_compiler.rs#L5542-L5608) and
[test-generation.mjs](https://github.com/the-omega-institute/trureturing/blob/22368a348c494f2659568ee1ad264788e1609cbf/.github/actions/lean-cache-shards/test-generation.mjs#L944-L1069)
with Rust command and filesystem substitutes.
The [later checkout tests](https://github.com/the-omega-institute/trureturing-harness-lean/blob/58fe3106681442791fa5456c1f05ea80080e5e6f/compiler-cache/tests/compiler_checkout.rs)
were used for comparison only. The recipe still selects 0932320c.

Module imports use the shared library path under both Cargo and Verus. The proof root
enables the original loop attribute support only for verification. The CLI still
performs the local Lake inspection described in the [README](README.md).
