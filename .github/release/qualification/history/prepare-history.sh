#!/bin/sh
# Prepare the fixed public #38 inputs on ubuntu-24.04-arm.
set -eu
test "$#" -eq 2 || { printf '%s\n' 'usage: prepare-history.sh ABS_TT_ROOT ABS_PRIVATE_OUT' >&2; exit 64; }
: "${RUNNER_TEMP:?}"
umask 077
export LC_ALL=C TZ=UTC
tt=$1
out=$2

test "$(uname -s)/$(uname -m)" = Linux/aarch64
runner_temp=$(cd "$RUNNER_TEMP" && pwd -P)
test "$tt" != "$out"
for path in "$tt" "$out"; do
    case "$path" in "$runner_temp/"*) ;; *) exit 64 ;; esac
    test ! -e "$path"
    test ! -L "$path"
    # Existing physical parents, no symlink or dot-component traversal.
    parent=$(cd "$(dirname "$path")" && pwd -P)
    test "$path" = "$parent/$(basename "$path")"
done

mkdir "$out"
finish() {
    rc=$?
    trap - 0
    printf '%s\n' "$rc" > "$out/prepare.exit"
    date -u +%FT%TZ > "$out/prepare.end"
    exit "$rc"
}
trap finish 0
date -u +%FT%TZ > "$out/prepare.start"
command -v git curl jq sha256sum tar zstd > "$out/host-tools"
test -x /usr/bin/time
mkdir "$tt" "$out/home" "$out/tmp" "$out/cache" "$out/sdk"
export HOME="$out/home" TMPDIR="$out/tmp"
export XDG_CONFIG_HOME="$HOME/config" XDG_CACHE_HOME="$HOME/cache"
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
export GIT_TERMINAL_PROMPT=0 GIT_ASKPASS=/bin/false GIT_ALLOW_PROTOCOL=https
export MATHLIB_CACHE_DIR="$out/cache" MATHLIB_NO_CACHE_ON_UPDATE=1
export STRATALINT_CACHE_WRITES=false LEAN_MODULE_ACTIONS_CACHE=0 LEAN_NUM_THREADS=4

source=efea5bf9486b5d5e913355e8bf3e2da716a0deac
origin=https://github.com/the-omega-institute/trureturing
lock_sha=b088d2bbae4cb5d04d8acf2e7ef58138fdb2881b9b3ee29cbe744cd4a1fe9b93
sdk_name=lean-4.35.0-linux_aarch64.tar.zst
sdk_sha=c8f0f8a3920e839718b1343e6781fd80a3e9b1024fbcd7078eb30f54e806b028
sdk_size=594868592
sdk_url=https://github.com/leanprover/lean4/releases/download/v4.35.0/$sdk_name

# Preserve the command, its two streams, true exit and GNU time observations.
timed() {
    step=$1
    shift
    printf '%s\n' "$@" > "$out/$step.argv"
    rc=0
    /usr/bin/time -v -o "$out/$step.time" "$@" \
        </dev/null > "$out/$step.stdout" 2> "$out/$step.stderr" || rc=$?
    printf '%s\n' "$rc" > "$out/$step.exit"
    if [ "$rc" -ne 0 ]; then
        printf '%s failed (%s), see %s/%s.stderr\n' "$step" "$rc" "$out" "$step" >&2
    fi
    return "$rc"
}

checkout_check() (
    label=$1 path=$2 url=$3 rev=$4 phase=$5
    cd "$path"
    {
        git rev-parse --show-toplevel
        git rev-parse HEAD
        git config --local --get remote.origin.url
        git remote get-url origin
    } > "$out/$label.$phase.identity"
    printf '%s\n' "$path" "$rev" "$url" "$url" > "$out/$label.expected-identity"
    cmp "$out/$label.expected-identity" "$out/$label.$phase.identity"
    git --no-optional-locks status --porcelain --untracked-files=all > "$out/$label.$phase.status"
    test ! -s "$out/$label.$phase.status"
)

checkout() (
    label=$1 path=$2 url=$3 rev=$4
    cd "$path"
    timed "$label.init" git init -q --template=
    timed "$label.origin" git remote add origin "$url"
    timed "$label.fetch" git fetch --progress --depth 1 --no-tags origin "$rev"
    timed "$label.checkout" git checkout --quiet --detach "$rev"
    checkout_check "$label" "$path" "$url" "$rev" before
    git count-objects -v > "$out/$label.git-objects"
)

df -k "$runner_temp" > "$out/df.before"
checkout tt "$tt" "$origin" "$source"
cd "$tt"
printf '%s  %s\n' "$lock_sha" lake-manifest.json > "$out/lock.sha256"
timed lock.before sha256sum -c "$out/lock.sha256"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
test ! -e .lake
test ! -L .lake

# The sole dependency list is the exact checked-in manifest. Reject any other
# lock shape before passing names or origins to Git.
timed lock.entries jq -er '
    select(.packagesDir == ".lake/packages" and .lakeDir == ".lake"
        and (.packages|length) == 10 and (.packages|map(.name)|unique|length) == 10)
    | .packages[]
    | if .type == "git" and .subDir == null
        and (.name|test("^[A-Za-z0-9_-]+$"))
        and (.url|test("^https://github[.]com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$"))
        and (.rev|test("^[0-9a-f]{40}$"))
      then [.name,.url,.rev] | @tsv else error("unexpected Git dependency") end
' lake-manifest.json
test "$(wc -l < "$out/lock.entries.stdout")" -eq 10
mkdir -p .lake/packages
tab=$(printf '\t')
while IFS="$tab" read -r name url rev; do
    path="$tt/.lake/packages/$name"
    mkdir "$path"
    checkout "dep-$name" "$path" "$url" "$rev"
done < "$out/lock.entries.stdout"

# Lake populates ignored directories in dependencies. Keep the freshly
# checked out packages separate for the optional exact reader comparison.
if test "${KEEP_ALIAS_INPUTS:-false}" = true; then
    timed pristine cp -a .lake/packages "$out/pristine"
fi

# Direct official release, no elan bootstrap or inherited toolchain.
timed lean.download curl -q --fail --silent --show-error --location \
    --proto '=https' --proto-redir '=https' --max-filesize "$sdk_size" \
    --output "$out/$sdk_name" --write-out 'http=%{http_code} bytes=%{size_download} seconds=%{time_total}\n' "$sdk_url"
wc -c < "$out/$sdk_name" > "$out/lean-archive.bytes"
test "$(cat "$out/lean-archive.bytes")" -eq "$sdk_size"
printf '%s  %s\n' "$sdk_sha" "$out/$sdk_name" > "$out/lean-archive.sha256"
timed lean.digest sha256sum -c "$out/lean-archive.sha256"
timed lean.extract tar --zstd -xf "$out/$sdk_name" --strip-components=1 -C "$out/sdk"
lean_bin="$out/sdk/bin"
test -x "$lean_bin/lean"
test -x "$lean_bin/lake"
export PATH="$lean_bin:/usr/bin:/bin"
timed lean.version lean --version
grep -F 'Lean (version 4.35.0,' "$out/lean.version.stdout" >/dev/null
grep -F 'commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,' "$out/lean.version.stdout" >/dev/null
timed lake.version lake --version

# The official helper can build its own executable; these are the only cache
# roots. No ordinary Lake update, Omega release or TT target build.
test ! -e .lake/build
test ! -L .lake/build
timed cache.get lake --no-cache exe cache get Mathlib.Data.Set.Basic Mathlib.Logic.Function.Basic
# "get" can return zero when some objects were not served. This fresh cache
# must contain the original 388-object closure for these two fixed roots.
find "$MATHLIB_CACHE_DIR" -type f -name '*.ltar' -printf '%P\t%s\n' > "$out/cache-files.tsv"
LC_ALL=C sort -o "$out/cache-files.tsv" "$out/cache-files.tsv"
if ! awk -F '\t' '{bytes+=$2; if ($2<=0) bad=1}
    END {printf "files\t%d\nbytes\t%.0f\n",NR,bytes; exit !(NR==388 && !bad)}' \
    "$out/cache-files.tsv" > "$out/cache-cost.tsv"; then
    printf '%s\n' 'incomplete Mathlib cache, expected 388 nonempty files' >&2
    exit 1
fi
timed deps.no-build lake --no-cache --no-build build \
    @mathlib/+Mathlib.Data.Set.Basic:olean @mathlib/+Mathlib.Logic.Function.Basic:olean

timed lock.after sha256sum -c "$out/lock.sha256"
checkout_check tt "$tt" "$origin" "$source" after
while IFS="$tab" read -r name url rev; do
    checkout_check "dep-$name" "$tt/.lake/packages/$name" "$url" "$rev" after
done < "$out/lock.entries.stdout"
# The next historical installation expects an absent root build directory.
# Only an actually empty directory can be removed; preserve unexpected files.
if [ -d .lake/build ] && [ ! -L .lake/build ]; then
    rmdir .lake/build
fi
test ! -e .lake/build
test ! -L .lake/build
du -sk "$tt" "$out" > "$out/storage.kib"
du -sk "$out/sdk" "$MATHLIB_CACHE_DIR" >> "$out/storage.kib"
df -k "$runner_temp" > "$out/df.after"
printf '%s\n' "$lean_bin" > "$out/lean-bin"
printf '%s\n' "$lean_bin"
