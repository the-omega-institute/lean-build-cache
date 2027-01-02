#!/bin/sh
# Anonymous consumption of the fixed #38 Linux ARM64 history sample.
set -eu
umask 077

die() {
    printf '%s\n' "$*" >&2
    exit 1
}

test "$#" -eq 2 || die 'usage: consume-history.sh ABSOLUTE_HISTORICAL_ROOT ABSOLUTE_NEW_OUTPUT'
for arg in "$1" "$2" "${HOME:?set HOME to the prepared private home}"; do
    case "$arg" in /*) ;; *) die "expected an absolute path: $arg" ;; esac
done

kit=$(CDPATH= cd -P -- "$(dirname -- "$0")" && pwd -P)
work=$(CDPATH= cd -P -- "$1" && pwd -P)
test ! -e "$2" && test ! -L "$2" || die "output already exists: $2"
parent=$(CDPATH= cd -P -- "$(dirname -- "$2")" && pwd -P)
out=${parent%/}/$(basename -- "$2")
case "$out/" in "$work/"*) die 'output must be outside the historical checkout' ;; esac
mkdir -- "$out"
started=$(date +%s)
finish() {
    rc=$?
    trap - 0
    printf '%s\n' "$rc" > "$out/run.exit"
    printf '%s\n' "$(($(date +%s) - started))" > "$out/run.seconds"
    df -k "$work" "$out" > "$out/df.after" 2> "$out/df.after.err" || :
    exit "$rc"
}
trap finish 0
trap 'exit 130' INT
trap 'exit 143' TERM
mkdir "$out/tmp" "$out/cache" "$out/history"
df -k "$work" "$out" > "$out/df.before"

source=efea5bf9486b5d5e913355e8bf3e2da716a0deac
version=lean-modules-$source
owner=lean-modules-ad653c9183be609d7bd58c80280216b288550a80
shard=compiler-shard-abbf5d7a4d2c70983fbd675732f63825cfc328707dab706139ad4b7b6474c2e5.tar.gz
shard_sha=67c9cbb57203ddaca3a3e8ed462496b61b7366e34a6f5fb65e8e9ece2c3098b1
tt_repo=the-omega-institute/trureturing
tool_repo=the-omega-institute/lean-build-cache
release_url=https://github.com
prefix=D5.S3.ConceptDynamics.GovernanceFixedPoint
core=$prefix.Core
blind=$prefix.BlindGateUnique
core_file=lib/lean/D5/S3/ConceptDynamics/GovernanceFixedPoint/Core.olean
lock_sha=b088d2bbae4cb5d04d8acf2e7ef58138fdb2881b9b3ee29cbe744cd4a1fe9b93
ref="$out/reference.sha256"
build="$work/.lake/build"
index="$out/history/index.json"
plan="$out/history/compiler-plan-v2.json"
archive="$out/history/$shard"
publisher=trureturing-compiler-publication
coordinator=compiler-release-coordinator
bundle=trureturing-dev-include-package-version-linux-aarch64
zip=compiler-tools-$bundle.zip
tool_plan=plan-trureturing-dev-include-package-version.json
installer_sha=fdb64b6ebcfe11e160ea0ca69606077112a5901599ebc61a4b9e7194875ebc5c
new="$out/v0.3.15/installed"
prior="$out/v0.2.0/installed"

capture() (
    step=$1
    shift
    printf '%s\n' "$step" > "$out/last-step"
    printf '%s\n' "$@" > "$out/$step.argv"
    status=0
    /usr/bin/time -p -o "$out/$step.time" /usr/bin/env -i \
        "PATH=$PATH" "HOME=$HOME" \
        "TMPDIR=$out/tmp" "RUNNER_TEMP=$out/tmp" "XDG_CACHE_HOME=$out/cache" LC_ALL=C TZ=UTC \
        GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_OPTIONAL_LOCKS=0 \
        GIT_NO_REPLACE_OBJECTS=1 GIT_TERMINAL_PROMPT=0 GIT_ASKPASS=/bin/false GIT_ALLOW_PROTOCOL= \
        STRATALINT_CACHE_WRITES=false LEAN_MODULE_ACTIONS_CACHE=0 MATHLIB_NO_CACHE_ON_UPDATE=1 \
        "$@" < /dev/null > "$out/$step.stdout" 2> "$out/$step.stderr" || status=$?
    printf '%s\n' "$status" > "$out/$step.exit"
    exit "$status"
)

checked() (
    status=0
    capture "$@" || status=$?
    if test "$status" -ne 0; then
        cat "$out/$1.stderr" >&2
        printf '%s exited %s\n' "$1" "$status" >&2
    fi
    exit "$status"
)

sha_check() {
    printf '%s  %s\n' "$1" "$2" | sha256sum --strict -c -
}

download() (
    step=$1 url=$2 size=$3 digest=$4 file=$5
    checked "$step" curl -q --fail --silent --show-error --location \
        --proto '=https' --proto-redir '=https' --max-filesize "$size" \
        --write-out '%{http_code}\t%{size_download}\t%{time_total}\n' \
        --output "$file.partial" "$url"
    test "$(wc -c < "$file.partial")" -eq "$size" || die "$step: asset length differs"
    sha_check "$digest" "$file.partial" >> "$out/downloaded.sha.check"
    mv -- "$file.partial" "$file"
    printf '%s\t%s\t%s\t' "$step" "$size" "$digest" >> "$out/downloads.tsv"
    cat "$out/$step.stdout" >> "$out/downloads.tsv"
)

install_release() (
    release=$1 manifest_size=$2 manifest_sha=$3 tool_source=$4 recipe=$5 zip_size=$6
    base="$release_url/$tool_repo/releases/download/compiler-tools-$release"
    dest="$out/$release"
    mkdir "$dest" "$dest/assets"
    cd "$dest"
    download "$release-manifest" "$base/versions.json" "$manifest_size" "$manifest_sha" versions.json
    checked "$release-select" jq -ce --arg tag "compiler-tools-$release" \
        --arg repo "$tool_repo" --arg source "$tool_source" --arg recipe "$recipe" \
        --arg installer "$installer_sha" --arg bundle "$bundle" --arg tt "$tt_repo" \
        --arg plan "$tool_plan" --arg zip "$zip" --arg pub "$publisher-linux-aarch64" \
        --arg co "$coordinator-linux-aarch64" '
        select(.tag==$tag and .repository==$repo and .source==$source and .recipe==$recipe
            and .installer_sha256==$installer)
        | .bundles[$bundle]
        | select(.platform=="linux-aarch64" and .binding=={repository:$tt,branch:"dev"}
            and .compiler_key_format=="include-package-version" and .plan==$plan and .archive==$zip
            and (.tools|keys)==([$pub,$co]|sort))
        ' versions.json
    row="$out/$release-select.stdout"
    download "$release-installer" "$base/candidate.sh" 7639 "$installer_sha" candidate.sh
    download "$release-plan" "$base/$tool_plan" 1535 "$(jq -er .plan_sha256 "$row")" "$tool_plan"
    download "$release-zip" "$base/$zip" "$zip_size" "$(jq -er .archive_sha256 "$row")" "$zip"
    jq -er '.tools | to_entries[] | .value + "  " + .key' "$row" > trusted.sha256
    checked "$release-unzip" unzip -q "$zip" -d assets
    checked "$release-install" /bin/sh candidate.sh install assets trusted.sha256 "$dest/installed" "$tool_plan"
    cd "$dest/installed"
    checked "$release-installed" sha256sum --strict -c installed.sha256
)

check_root() (
    cd "$work"
    checked "$1-head" git rev-parse --show-toplevel HEAD
    printf '%s\n%s\n' "$work" "$source" | cmp - "$out/$1-head.stdout" ||
        die 'expected the fixed historical Git root and HEAD'
    checked "$1-status" git status --porcelain=v1 --untracked-files=all
    test ! -s "$out/$1-status.stdout" || die 'historical checkout is not clean'
    sha_check "$lock_sha" lake-manifest.json > "$out/$1-lock.check"
)

# Include any Lake diagnostics in the inventory without counting them as restored files.
paths() (
    if test -d "$build"; then
        test ! -L "$build" || die 'build directory is a symlink'
        find "$build" -mindepth 1 ! -type d -printf '%P\n'
    else
        test ! -e "$build" && test ! -L "$build" || die 'invalid build directory'
    fi
)

check_members() (
    cd "$build"
    while read -r digest file; do
        test -f "$file" && test "$(realpath -e -- "$file")" = "$build/$file" ||
            die "missing or redirected compiler output: $file"
    done < "$ref"
    checked "$1-members" sha256sum --strict -c "$ref"
)

unchanged_members() (
    cd "$build"
    while read -r digest file; do
        test "$file" = "$core_file" || stat -c '%d:%i %a %s %y %n' -- "$file"
    done < "$ref"
)

lake_check() {
    capture "$1" lake --no-cache --no-build build "+$core:olean" "+$blind:olean"
}

restore() (
    step=$1 installed=$2 expected_added=$3
    (cd "$installed" && checked "$step-installed" sha256sum --strict -c installed.sha256)
    paths > "$out/$step.before.paths"
    checked "$step" "$installed/$publisher" restore-compiler-archive \
        "$plan" "$out/receipts.json" "$owner/$shard" "$archive" "$out/request.json" "$build"
    checked "$step-selection" jq -er --arg digest "$shard_sha" --arg core "$core" --arg blind "$blind" '
        select(.sha256==$digest and .conflicts==[] and .skipped==[] and
            (.selected|keys)==([$core,$blind]|sort))
        | [.selected[][]] | sort | .[]
        ' "$out/$step.stdout"
    cmp "$out/expected.paths" "$out/$step-selection.stdout" ||
        die "$step: selected paths differ from the 14 original files"
    paths > "$out/$step.after.paths"
    LC_ALL=C sort "$out/$step.before.paths" > "$out/$step.before.sorted"
    LC_ALL=C sort "$out/$step.after.paths" > "$out/$step.after.sorted"
    LC_ALL=C comm -13 "$out/$step.before.sorted" "$out/$step.after.sorted" > "$out/$step.added"
    LC_ALL=C comm -23 "$out/$step.before.sorted" "$out/$step.after.sorted" > "$out/$step.removed"
    cmp "$expected_added" "$out/$step.added" ||
        die "$step: newly installed paths differ from the expected paths"
    test ! -s "$out/$step.removed" || die "$step: restore removed an existing file"
    check_members "$step"
)

check_lake_after_restore() (
    checked "$1" lake --no-cache --no-build build "+$core:olean" "+$blind:olean"
    checked "$1-import" lake --no-cache env lean "$out/import.lean"
    check_members "$1"
    paths > "$out/$1.paths"
)

cd "$work"
checked platform uname -s -m
test "$(cat "$out/platform.stdout")" = 'Linux aarch64' || die 'expected Linux aarch64'
lean_bin=$(realpath -e -- "$(command -v lean)")
lake_bin=$(realpath -e -- "$(command -v lake)")
lean_dir=${lean_bin%/*}
test "${lake_bin%/*}" = "$lean_dir" && test -f "$lean_dir/../lib/lean/Init.olean" ||
    die 'put the prepared native Lean toolchain bin directory before any Elan shims'
test -d .lake && test ! -L .lake || die 'expected a local, prepared .lake directory'
test ! -e "$build" && test ! -L "$build" || die 'expected a cold root without .lake/build'
check_root before
checked raw-origin git config --get-all remote.origin.url
checked effective-origin git remote get-url --all origin
for origin_record in raw-origin effective-origin; do
    origin=$(cat "$out/$origin_record.stdout")
    test "${origin%.git}" = "$release_url/$tt_repo" || die "unexpected $origin_record"
done
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0 || die 'unexpected lean-toolchain'
checked lean lean --version
grep -Fq 'version 4.35.0,' "$out/lean.stdout" &&
    grep -Fq 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/lean.stdout" ||
    die 'unexpected Lean version or revision'
checked lake lake --version
grep -Fq '(Lean version 4.35.0)' "$out/lake.stdout" || die 'unexpected Lake toolchain'

# Check the caller's materialization. No Git fetch, checkout or Lake update.
checked packages jq -er '
    select(.packagesDir==".lake/packages" and (.packages|length)==10
        and all(.packages[]; .type=="git"))
    | .packages[] | [.name,.rev,.configFile] | @tsv
    ' lake-manifest.json
tab=$(printf '\t')
while IFS="$tab" read -r package revision config; do
    package_dir="$work/.lake/packages/$package"
    test -e "$package_dir/.git" && test -f "$package_dir/$config" ||
        die "missing prepared Git dependency: $package"
    test "$(realpath -e -- "$package_dir")" = "$package_dir" ||
        die "prepared package path is redirected: $package"
    checked "package-$package" git -C "$package_dir" rev-parse --verify HEAD
    test "$(cat "$out/package-$package.stdout")" = "$revision" ||
        die "prepared Git dependency differs from the lock: $package"
done < "$out/packages.stdout"

cp -- "$kit/reference.sha256" "$ref"
sha_check 85f33fd886d41f3388d228ea4a1265ab3216b5f6fe2e4b8d1e6ad1d1f94617db "$ref" \
    > "$out/reference.check"
awk '{print $2}' "$ref" | LC_ALL=C sort > "$out/expected.paths"
printf '%s\n' "$core_file" > "$out/core.path"
printf '%s\n' "$core" "$blind" > "$out/roots"
printf 'import %s\n' "$core" "$blind" > "$out/import.lean"
printf '{}\n' > "$out/receipts.json"
jq -Rn '[inputs] | {members: ., candidates: false, verify_outputs: true}' \
    < "$out/roots" > "$out/request.json"
printf 'step\tverified_bytes\tsha256\thttp_code\tdownload_bytes\tseconds\n' > "$out/downloads.tsv"

status=0
lake_check empty || status=$?
cat "$out/empty.stdout" "$out/empty.stderr" > "$out/empty.diagnostics"
if test "$status" -ne 3; then
    cat "$out/empty.diagnostics" >&2
    test "$status" -ne 0 || die 'unexpected Lake success before restoration'
    exit "$status"
fi
# A failed job can replay trace lines before reporting the stale target.
if ! awk -v core="$core" -v blind="$blind" '
    $2 ~ /^\[[0-9]+\/[0-9]+\]$/ {
        target = ($3 == "Building" ? $4 : "")
        sub(/:olean$/, "", target)
    }
    /^error:/ {
        if ($0 == "error: target is out-of-date and needs to be rebuilt" &&
            (target == core || target == blind)) expected++
        else unexpected++
    }
    END {exit(expected==0 || unexpected!=0)}
' "$out/empty.diagnostics"; then
    cat "$out/empty.diagnostics" >&2
    die 'cold Lake exit 3 did not isolate the expected stale targets'
fi
while IFS= read -r file; do
    test ! -e "$build/$file" && test ! -L "$build/$file" ||
        die "cold Lake created or found an original compiler output: $file"
done < "$out/expected.paths"

install_release v0.3.15 6973 51f50919eae58dd606ba419967e494bbbf7a5d7b4006ebf6e83b6b122ff434c8 \
    8434d7b7605402654f7a8fbea58d70318ec1d02f 9b4676070664b1e475b8bbfdf390b7cf39144bdf 3381127
install_release v0.2.0 6972 6f3d1722be9fec374dbfa9761cebfd0f1490dd739166e4cb36a5c007fc199368 \
    63cba91a163b052227faabd2c512a69a8061b4fa fc1245677932d7b4a5ad696b5eeea98513a00c05 3232929
base="$release_url/$tt_repo/releases/download"
download history-index "$base/$version/index.json" 15739315 \
    2c2c599a78606012d4b8cda693b63ab760b3970d84f035871c1cce5d9d4ed9d9 "$index"
download history-plan "$base/$version/compiler-plan-v2.json" 40101225 \
    883c805cbde39d438e60b9f9b25b732bce2ed27088d6a4518c67467c0e596b60 "$plan"
download history-shard "$base/$owner/$shard" 224842 "$shard_sha" "$archive"
checked history-binding jq -e --arg source "$source" --arg version "$version" --arg owner "$owner" \
    --arg asset "$shard" --arg digest "$shard_sha" --slurpfile published "$index" '
    $published[0] as $i
    | .compiler_dag.seeds.rows[$owner + "/" + $asset] as $seed
    | .source==$source and $i.source==$source and .version==$version and $i.version==$version
      and .kind=="compiler" and $i.kind=="compiler"
      and [$seed.version,$seed.asset,$seed.bytes,$seed.sha256]==[$owner,$asset,224842,$digest]
      and ([$i.shards[] | select([.version,.asset,.bytes,.sha256,.fingerprint] ==
          [$owner,$asset,224842,$digest,$seed.fingerprint])] | length)==1
    ' "$plan"

restore current "$new" "$out/expected.paths"
check_lake_after_restore current-lake

unchanged_members > "$out/other-13.before-rollback"
mv -- "$build/$core_file" "$out/Core.olean.before-rollback"
restore rollback "$prior" "$out/core.path"
unchanged_members > "$out/other-13.rollback"
cmp "$out/other-13.before-rollback" "$out/other-13.rollback"
cmp "$out/Core.olean.before-rollback" "$build/$core_file"
check_lake_after_restore rollback-lake

unchanged_members > "$out/other-13.before-reset"
mv -- "$build/$core_file" "$out/Core.olean.before-reset"
restore reset "$new" "$out/core.path"
unchanged_members > "$out/other-13.reset"
cmp "$out/other-13.before-reset" "$out/other-13.reset"
cmp "$out/Core.olean.before-reset" "$build/$core_file"
check_lake_after_restore reset-lake

check_root after
cmp "$out/before-status.stdout" "$out/after-status.stdout"
awk -F '\t' 'NR>1 {bytes += $5} END {printf "%.0f\n", bytes}' "$out/downloads.tsv" > "$out/downloaded.bytes"
du -sk "$out" "$build" > "$out/disk-final.kib"
printf '%s\n' 'Historical ARM64 restore, rollback and reset passed.'
