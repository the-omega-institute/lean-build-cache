# Install the compiler publication tools

A tool archive contains `trureturing-compiler-publication` and
`compiler-release-coordinator`. Install them into the same versioned directory.
Choose the archive by native platform, build-time repository and branch, and
the compiler key format used by the host's published cache.

| Build-time repository and branch | Compiler key format | Qualification targets |
| --- | --- | --- |
| `the-omega-institute/gln`, `main` (default build plan) | Default | Ubuntu 24.04 x86-64 and arm64, macOS 15 arm64 |
| `the-omega-institute/lean-build-cache`, `main` | Default | Ubuntu 24.04 x86-64 |
| `the-omega-institute/omegamath`, `dev` | Default | Ubuntu 24.04 x86-64 |
| `the-omega-institute/omegamath`, `dev` | `include-package-version` | Ubuntu 24.04 x86-64 |
| `the-omega-institute/trureturing`, `dev` | `include-package-version` | Ubuntu 24.04 arm64 |

The download procedure applies once a public release lists a matching archive.
The Linux publisher uses system zlib. For another binding, use a trusted
source build with both `LEAN_CACHE_REPOSITORY` and `LEAN_CACHE_BRANCH` set at
build time. Use the full source commit and locked dependencies from the build
plan. Building with both variables absent selects the original
`the-omega-institute/trureturing` and `dev` binding. A partial binding fails
compilation.

The default key projection excludes the package version. For a historical
cache that used the package version, qualify the separate pair whose trusted
build plan sets `"compiler_key_format": "include-package-version"`. The recipe
sets `LEAN_CACHE_COMPILER_KEY_FORMAT` at build time from that field. It unsets
the variable for a plan that omits the field, and rejects an empty or unknown
field value. The installed tools use the compiled format on every invocation.

## Pin the library

For a Rust consumer, set the Git revision to the **source** commit recorded
in the selected build plan. For example, the plan for the first compiler
tool set uses this dependency.

```toml
[dependencies]
lean-build-cache = { git = "https://github.com/the-omega-institute/lean-build-cache.git", rev = "94397d9410ca431dfedd07318615eb764a9110eb" }
```

Commit the consumer's Cargo.lock and build it with `cargo build --locked`.
The separate recipe commit identifies the installer and packaging inputs.

## Download and verify

Pin `TAG` and the SHA-256 of `versions.json` in your trusted workflow or
version record. Choose `BUNDLE` for the repository, branch and native
platform. For example, the gln Linux x86-64 build uses
`gln-main-linux-x86_64`. The other bindings use the prefixes
`lean-build-cache-main` and `omegamath-dev`. The other platform suffixes
are `linux-aarch64` and `macos-aarch64`. The historical format uses the
qualification bundle names `omegamath-dev-include-package-version-linux-x86_64`
and `trureturing-dev-include-package-version-linux-aarch64`. Use the trusted
version record to check that the intended bundle is available.

Use an empty working directory and a new absolute installation path. This
example uses sh, curl, jq, shasum, unzip, file, realpath and standard Unix
utilities. It downloads public assets without credentials.

```sh
set -eu
: "${TAG:?}" "${VERSIONS_SHA256:?}" "${BUNDLE:?}" "${DESTINATION:?}"
base="https://github.com/the-omega-institute/lean-build-cache/releases/download/$TAG"
fetch_asset() {
    env -i PATH=/usr/bin:/bin curl -q --fail --silent --show-error --location \
        --output "$1" "$base/$1"
    printf '%s  %s\n' "$2" "$1" | shasum -a 256 -c
}
fetch_asset versions.json "$VERSIONS_SHA256"
jq -e --arg t "$TAG" --arg b "$BUNDLE" \
    'select(.tag == $t) | .bundles[$b] // error("unknown bundle")' \
    versions.json > selected.json
plan=$(jq -er .plan selected.json)
archive=$(jq -er .archive selected.json)
fetch_asset candidate.sh "$(jq -er .installer_sha256 versions.json)"
fetch_asset "$plan" "$(jq -er .plan_sha256 selected.json)"
fetch_asset "$archive" "$(jq -er .archive_sha256 selected.json)"
jq -er '.tools | to_entries[] | .value + "  " + .key' selected.json > trusted.sha256
mkdir assets
unzip -q "$archive" -d assets
sh candidate.sh install assets trusted.sha256 "$DESTINATION" "$plan"
(cd "$DESTINATION" && shasum -a 256 -c installed.sha256)
```

The installer checks the native format, both tool digests, the fixed plan, and
the length and digest of each notice. Read the bundled `LICENSE.txt`,
`SOURCES.md`, `THIRD-PARTY-NOTICES.txt` and `RUST-COPYRIGHT-library.html` for
the license, source attribution and dependency notices included with the
archive. [Source attribution](../SOURCES.md)

## Use the bound pair and roll back

The default gln/main pair rejects a different `GITHUB_REPOSITORY` at
`pin-compiler` with exit 1 and `unexpected compiler repository`. Its shared
cache writer rejects the wrong branch with exit 1 and
`shared cache writes require the protected main Release publisher`.
Changing `LEAN_CACHE_REPOSITORY` or `LEAN_CACHE_BRANCH` when running an
installed binary cannot change those decisions. The host must separately
satisfy its normal source, protected-branch and credential checks to write
shared cache data. [Compiler publication workflow](../README.md#compiler-publication-candidate)

Keep the previous verified directory and its plan for the same platform and
binding. Before adopting a historical-format pair, compare its keys against
the published index and verify an actual inherited shard restore, including
the installed bytes and a Lean build with rebuilding disabled.
If you need to revert, restore the previous host pin or point it at that entire
tool directory. Check its own `installed.sha256` and run the host's read-only
qualification before resuming writes. If you rebuild the prior pair, use its
own full source commit, locked dependencies and original binding. Use matching
plan and cache formats when reverting. A tool rollback alone does not make a
newer index readable by an older reader.

## Read a historical release on Linux ARM64

In [Qualify compiler tools](../.github/workflows/compiler-tools-qualification.yml),
select `history` for a read-only run on the public sample from
[issue #38](https://github.com/the-omega-institute/lean-build-cache/issues/38).
Leave it off to build the usual seven tool pairs.

The job prepares the locked dependencies and the Mathlib cache helper, then
checks that Lake rejects the two missing targets with rebuilding disabled.
It installs the published v0.3.15 pair, verifies the old plan and index, and
restores 14 files from the inherited shard. It removes one local copy of
`Core.olean` before each repair, first with v0.2.0 and then with v0.3.15.
Each pass must match the original file digests, pass Lake with rebuilding
disabled and import both modules in Lean. The one-day artifact contains the
command results and costs. The job has no publishing step and does not
change the host's tool pin.

Select `alias` to follow the same run with the [issue #9](https://github.com/the-omega-institute/lean-build-cache/issues/9)
comparison. The installed reader uses the job's existing read-only token for
the public Release API. The checkout and both new commits stay on the runner.
The first commit selects the next Mathlib revision. Exact recovery must
reject both targets before any shard transfer. The second spells the original
tag as its resolved SHA. Both ordinary keys must differ from the published
keys, yet the exact reader must recover the original files, report the
published index digest and pass Lake and Lean without recompiling the targets.
