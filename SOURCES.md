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
