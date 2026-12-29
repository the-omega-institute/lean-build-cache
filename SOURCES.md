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

Module imports use the shared library path under both Cargo and Verus. The proof root
enables the original loop attribute support only for verification. The CLI still
performs the local Lake inspection described in the [README](README.md).
