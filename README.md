# lean-build-cache

[简体中文](README.zh-CN.md) · [Roadmap](https://github.com/the-omega-institute/lean-build-cache/issues/1)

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
