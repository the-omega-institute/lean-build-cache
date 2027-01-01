# lean-build-cache

[简体中文](README.zh-CN.md) · [Roadmap](https://github.com/the-omega-institute/lean-build-cache/issues/1)

## Compiler publication candidate

The [compiler-cache port](compiler-cache/) is under [integration testing](https://github.com/the-omega-institute/lean-build-cache/issues/19).
The registered strict Verus checks cover the Rust publication and coordinator
decision paths. The checks use designated boundaries for OS, Git, GitHub and
Lean/Lake I/O and rely on those observations. Keep the tool checkout at a
fixed revision outside the Lean workspace. The trusted workflow must set
`LEAN_CACHE_REPOSITORY` to the intended owner/repository and
`LEAN_CACHE_BRANCH` to its protected branch name at **build time**.
Omitting both retains the original upstream installation. A partial binding
fails to build. Values supplied at execution cannot change this policy.

For a published binary pair, see the [compiler tools installation guide](compiler-cache/TOOLS.md).

From the library checkout in a Linux runner with those settings, build both
binaries in one directory.

```sh
cd compiler-cache
cargo build --release --locked --target-dir "$RUNNER_TEMP/target" \
  --bin trureturing-compiler-publication --bin compiler-release-coordinator
PUBLISHER="$RUNNER_TEMP/target/release/trureturing-compiler-publication"
```

From the prepared Lake root, `"$PUBLISHER" compiler-source-graph` and
`"$PUBLISHER" compiler-source-keys` read the declared default targets.
Pass module names as separate arguments to inspect a subset. Both write JSON
to stdout. Check the exit code before consuming the file.

For compiler inputs without Mathlib, use a plain `lakefile.toml` and an explicit
`packages` array in `lake-manifest.json`. An empty lock with no requirements keeps
the `no-packages` partition. For direct Git dependencies, match every requirement
to one lock row by name, Git URL, scope and requested revision. Each row needs
a full resolved commit. This path excludes inherited dependencies, subdirectories,
path requirements and executable Lake configurations. The host must verify the
actual checkouts. The compiler uses the existing complete lock digest as its
partition, sorting package rows by name and preserving requirement order.
A change to this digest invalidates all module keys in the workspace.
Roots with Mathlib keep their existing revision and release naming rules.

When a repository publishes from several Lake workspaces, choose a stable
`LEAN_COMPILER_WORKSPACE` for each named workspace. Use 1–48 lowercase ASCII
letters, digits or underscores. Run each operation from its prepared Lake
workspace and pass the same name to the planner, workers, staging, verifier
and promotion. The root keeps the existing `lean-modules-<source>` address
when the variable is unset. Named workspaces use
`lean-modules-<source>-workspace-<name>`. Supply the complete tag when an
operation asks for it. Upload the pin as
`generation-pin-<run-id>-workspace-<name>` for named workspaces and
`generation-pin-<run-id>` for the root.

The protected host owns credentials, concurrency, source checkout, dependency
preparation and active parent verification. It runs the following operations
through the publisher with the real Actions environment and `INPUT_KIND=compiler`.

| Operation | Handoff |
| --- | --- |
| `pin-compiler` | Read the selected source or skip state from the step outputs. Preserve the pin artifact for retries. |
| `module-plan` | Set `LEAN_MODULE_ACTIONS_CACHE=1`. Replay the plan for the pinned source. Only a missing Release, a missing plan asset or an empty `starter` permits cold planning. This step can write the catalog and Release assets. It rechecks the checkout before replacing `$RUNNER_TEMP/module-plan.json`. |
| `compiler-coordinate-prepare` | Read the plan and inventory. Preserve `compiler-resume/module-plan.json` and `compiler-resume/pending.json` under the runner temporary directory. |
| `compiler-coordinate` | Call the sibling coordinator to dispatch pending work and reconcile results. |
| `compiler-coordinate-local` | Run one ready batch at a time on the protected parent runner. Check each result before selecting the next batch. |
| `compiler-assigned` | The verified child uses the supplied plan and assignment. Forward `compiler-result/result.json` to the parent. |
| `module-stage` | The protected parent reads `$RUNNER_TEMP/module-plan.json`. Only a successful stage renames `module-index.json.partial` to `module-index.json` in that directory. |
| `module-shard-recovery restore compiler STAGED TAG targets-file FILE` | Pass `true` for a staged index and `false` for a published one. Use a clean checkout. A missing index returns 3. A partial restore returns 1. |
| `module-promote` | Supply `INPUT_VERSION` and the independent verifier's `LEAN_COMPILER_VERIFIED_INDEX_SHA256` (64 lowercase hex digits). The protected publisher checks the staged bytes and shards, then reads back the final index before accepting its label. |

For a small package, use `compiler-coordinate-local` in place of
`compiler-coordinate` after the same prepare step. Both tools must support this
command. The v0.3.14 pair predates it. The parent needs the pinned source,
Lean toolchain, Actions cache runtime and shard uploader used by the workers.
The local command keeps the plan and batch sizes, always uses one slot and
submits no child workflows. A warm inventory needs no worker. On a worker or
receipt error, inspect `$RUNNER_TEMP/compiler-local-batches-<pid>/<batch>/`
and refresh the inventory before retrying. A result file alone does not
establish acceptance. Staging, independent verification and promotion still apply.

The Release asset `compiler-plan-v2.json` accepts up to 1 GiB (1,073,741,824 bytes).
The local `module-plan.json` can contain one additional trailing LF. The
128 MiB limits on v1 plans, indexes, layouts, catalogs and shard manifests
still apply. Upgrade all readers before publishing a plan over 128 MiB.
Older readers reject it. A size or digest error stops replay and does
not authorize cold planning.

`LEAN_COMPILER_WORKERS` affects new plans and physical lanes. Replaying a
saved plan preserves its lanes. `COMPILER_MAX_ACTIVE` separately limits concurrent
dispatches. Use the [pinned external tools](SOURCES.md#compiler-publication-package).
The first stage can omit the digest output. Verify the staged assets separately.
Exact restore skips an empty targets file. After validating the graph, it
rejects an explicitly requested root absent from the graph with exit 1 and
`unknown Lean module: NAME` before choosing shards. It counts the requested
roots and their transitive dependencies. Verify every intended target with
Lake builds disabled before accepting the digest. A successful plan or
dispatch alone gives no assurance of a published index.

### Read an earlier index after a resource flag change

With a reader that includes [#99](https://github.com/the-omega-institute/lean-build-cache/pull/99),
use the published-index restore command with `false` and the older tag. The
fallback runs across source commits in an unnamed Git root when the current
keys leave a gap. It reads the old `lakefile.toml` and lock from local Git
history and recomputes keys using the current sources and dependency graph.
The entire requested closure must match before the existing shard checks and
local installation. It keeps the published index and keys intact. Use the
[matching build-time key format](compiler-cache/TOOLS.md#install-the-compiler-publication-tools),
including `include-package-version` for indexes that require it.

The decoded lock and all other TOML settings must match. At the package level
and in each `[[lean_lib]]`, `weakLeanArgs` must be absent or contain one
resource flag, `-jN` or `--tstack=N`, with 1–9 decimal digits and no leading
zero. Add or remove one such field, or change its number in place.
Use visible Git inputs and set `packagesDir` to `.lake/packages` in the lock,
with no package overrides. An empty lock must have no package requirements.
A nonempty lock requires matching Git checkouts. Staged indexes, named
workspaces and executable Lake configurations are outside this fallback.

Lake [passes weak arguments to Lean without hashing them in its module trace](https://github.com/leanprover/lean4/blob/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/lake/Lake/Config/LeanConfig.lean#L172-L180).
Use them for resource limits. If compilation observes a value to determine
its output, declare that value as a keyed build input.

In the [offline replay](https://github.com/the-omega-institute/lean-build-cache/pull/99),
adding package-level `-j4` restored all three modules and 21 original files
from the same earlier index of a two-Git-dependency package. Git, Lean header
probes and transport used substitutes. Lake 4.35.0 accepted the restored
modules with rebuilding disabled.

## Local probe

From a trusted Lake workspace with resolved dependencies, run the built
`lean-build-cache Probe.Basic` to check one target. The CLI runs
`lake build --no-cache --no-build Probe.Basic` with closed stdin and a
300-second timeout. It never requests a download of build caches or a rebuild.
Lake can still load project code and write diagnostic traces. Use a prepared
workspace. This command provides no network sandbox or provenance check.

The supported target is one or more nonempty dot-separated components made of
ASCII letters, digits, underscores and apostrophes. Lake resolves the name and
decides whether the target exists. Standard output is a status, a tab, and
the target. Invalid input is escaped. Lake diagnostics go to standard error.

| Status | Exit | Meaning |
| --- | --- | --- |
| ready | 0 | Lake accepted this target without rebuilding. |
| missing | 3 | Lake requires a rebuild. The target or a dependency may be missing or stale. |
| invalid | 2 | No valid single target was supplied. Lake was never called. |
| timeout | 124 | The command deadline expired. |
| failed | 1 | I/O failed, Lake returned another error, or the process was interrupted. |

Rust callers can use the same local adapter or implement `Lake` to supply
observations. The [external caller](tests/probe.rs) exercises both interfaces.

```rust
use lean_build_cache::{LocalLake, probe};
let report = probe("Probe.Basic", &mut LocalLake);
let (label, exit_code) = report.status();
```

## Development

Install mise, then run `mise trust` and `mise run harness-setup`. The
[recipe](.config/mise/conf.d/chrono-harness.toml) pins the tools used on
macOS arm64 and Ubuntu x86_64. Use a registered worktree from `main`.
Commit the candidate and run `mise run harness-check`. The CLI is in
`.chrono-harness/state/cache-target/debug/`. Check the operation results in
`.chrono-harness/state/report.json` and the original paths under
`tests.executed`. The unit runs the registration check, strict Verus proof,
locked build and Rust tests. Verus proves target validation, request formation,
dispatch and status selection. OS execution, argument decoding, terminal I/O
and Lake's answers are external. [Registration](.chrono-harness/FILEMAP.json)
and [tool and maintenance guide](.chrono-harness/USAGE.md).
