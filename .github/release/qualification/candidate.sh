#!/bin/sh
set -eu

fail() {
    printf '%s\n' "$*" >&2
    exit 1
}

digest() {
    result=$(shasum -a 256 < "$1")
    printf '%s\n' "${result%% *}"
}

native_platform() {
    case "$(uname -s)/$(uname -m)" in
        Linux/x86_64) printf '%s\n' linux-x86_64 ;;
        Linux/aarch64) printf '%s\n' linux-aarch64 ;;
        Darwin/arm64) printf '%s\n' macos-aarch64 ;;
        *) fail 'unsupported native platform' ;;
    esac
}

publisher=trureturing-compiler-publication
coordinator=compiler-release-coordinator
notices='LICENSE.txt SOURCES.md THIRD-PARTY-NOTICES.txt RUST-COPYRIGHT-library.html'
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
platform=$(native_platform)
operation=${1:-}
test "$#" = 4 || test "$#" = 5 ||
    fail 'usage: candidate.sh build SOURCE PLATFORM OUTPUT [PLAN] | install ASSETS TRUSTED_SUMS DESTINATION [PLAN]'
plan=$(realpath "${5:-$here/plan.json}")
key_format=$(jq -ers '
    select(length == 1) | .[0] |
    if has("compiler_key_format") then
        .compiler_key_format | select(. == "include-package-version")
    else "" end
' "$plan") || fail 'invalid compiler_key_format in build plan'

verified_source() {
    remote=$(git -C "$1" remote get-url origin)
    test "${remote%.git}" = "https://github.com/$(jq -er .repository "$plan")"
    test "$(git -C "$1" rev-parse HEAD)" = "$(jq -er .source "$plan")"
    test "$(git -C "$1" rev-parse 'HEAD^{tree}')" = "$(jq -er .tree "$plan")"
    test -z "$(git -C "$1" status --porcelain)"
    test "$(digest "$1/Cargo.lock")" = "$(jq -er '.lockfiles["Cargo.lock"]' "$plan")"
    test "$(digest "$1/compiler-cache/Cargo.lock")" = "$(jq -er '.lockfiles["compiler-cache/Cargo.lock"]' "$plan")"
}

verify_notice() {
    test -f "$1" && test ! -L "$1" || fail "missing or nonregular $2"
    expected_bytes=$(jq -er --arg name "$2" '.notices[$name].bytes' "$plan")
    test "$(wc -c < "$1")" -eq "$expected_bytes" || fail "size mismatch for $2"
    expected_sha=$(jq -er --arg name "$2" '.notices[$name].sha256' "$plan")
    test "$(digest "$1")" = "$expected_sha" || fail "SHA-256 mismatch for $2"
}

verify_notices() {
    for notice in $notices; do
        verify_notice "$1/$notice" "$notice"
    done
}

notice_source() {
    source_path=$(jq -er --arg name "$2" '.notices[$name].path' "$plan")
    case "$(jq -er --arg name "$2" '.notices[$name].origin // "source"' "$plan")" in
        source) printf '%s/%s\n' "$1" "$source_path" ;;
        recipe) printf '%s/../../../%s\n' "$here" "$source_path" ;;
        *) fail "invalid origin for $2" ;;
    esac
}

check_executable() {
    test -f "$1" && test ! -L "$1" || fail "missing or nonregular executable $1"
    format=$(LC_ALL=C file -b "$1")
    case "$platform:$format" in
        linux-x86_64:*ELF*64-bit*executable*x86-64*|linux-aarch64:*ELF*64-bit*executable*ARM\ aarch64*|macos-aarch64:*Mach-O*64-bit*executable*arm64*) ;;
        *) fail "executable does not match $platform: $format" ;;
    esac
    printf '%s\n' "$format"
}

stage_assets() {
    source_root=$1
    build_dir=$2
    stage_dir=$3
    mkdir "$stage_dir"
    for tool in "$publisher" "$coordinator"; do
        check_executable "$build_dir/$tool"
        cp "$build_dir/$tool" "$stage_dir/$tool-$platform"
    done > "$stage_dir/executable-types"
    for notice in $notices; do
        input=$(notice_source "$source_root" "$notice")
        verify_notice "$input" "$notice"
        cp "$input" "$stage_dir/$notice"
    done
    verify_notices "$stage_dir"
    cp "$plan" "$stage_dir/build-plan.json"
    (
        cd "$stage_dir"
        shasum -a 256 "$publisher-$platform" "$coordinator-$platform" $notices build-plan.json > SHA256SUMS
    )
}

case "$operation" in
    build)
        source=$(realpath "$2") && out=$4
        test "$platform" = "$3" || fail 'runner platform differs from plan'
        verified_source "$source"
        jq -e '.projects[] | select(.id == "compiler-cache") | .actions.build |
            .operation == "build.compiler-cache" and .tool == "cargo" and
            .argv == ["build","--release","--locked","--manifest-path","compiler-cache/Cargo.toml","--target-dir",".chrono-harness/state/compiler-cache/cargo"]' \
            "$source/.chrono-harness/projects.json" > /dev/null
        if test -n "$key_format"; then
            export LEAN_CACHE_COMPILER_KEY_FORMAT="$key_format"
        else
            unset LEAN_CACHE_COMPILER_KEY_FORMAT
        fi
        export LEAN_CACHE_REPOSITORY LEAN_CACHE_BRANCH
        LEAN_CACHE_REPOSITORY=$(jq -er .binding.repository "$plan")
        LEAN_CACHE_BRANCH=$(jq -er .binding.branch "$plan")
        rust=$(jq -er .rust "$plan")
        test "$(sed -n 's/^channel = "\(.*\)"$/\1/p' "$source/compiler-cache/rust-toolchain.toml")" = "$rust"
        mkdir "$out"
        out=$(realpath "$out")
        (
            cd "$source/compiler-cache"
            rustc "+$rust" -Vv > "$out/toolchain"
            build_exit=0
            cargo "+$rust" build --release --locked --manifest-path Cargo.toml \
                --target-dir "$out/target" --bin "$publisher" --bin "$coordinator" \
                > "$out/build.stdout" 2> "$out/build.stderr" || build_exit=$?
            printf '%s\n' "$build_exit" > "$out/build.exit"
            test "$build_exit" = 0
        )
        stage_assets "$source" "$out/target/release" "$out/assets"
        ;;
    install)
        assets=$(realpath "$2") && trusted=$(realpath "$3") && out=$4
        expected_digest() {
            awk -v name="$1" '
                $2 == name { digest = $1; n++ }
                END {
                    if (n != 1 || length(digest) != 64 || digest ~ /[^0-9a-f]/) exit 1
                    print digest
                }
            ' "$trusted"
        }
        publisher_digest=$(expected_digest "$publisher-$platform") ||
            fail "missing or ambiguous trusted digest for $publisher-$platform"
        coordinator_digest=$(expected_digest "$coordinator-$platform") ||
            fail "missing or ambiguous trusted digest for $coordinator-$platform"
        verify_notices "$assets"
        test -f "$assets/build-plan.json" && test ! -L "$assets/build-plan.json" &&
            cmp -s "$plan" "$assets/build-plan.json" || fail 'candidate plan differs from the fixed source and binding'
        for tool in "$publisher" "$coordinator"; do
            check_executable "$assets/$tool-$platform"
        done > /dev/null
        test "$(digest "$assets/$publisher-$platform")" = "$publisher_digest" || fail "SHA-256 mismatch for $publisher-$platform"
        test "$(digest "$assets/$coordinator-$platform")" = "$coordinator_digest" || fail "SHA-256 mismatch for $coordinator-$platform"
        mkdir -m 700 "$out"
        cp "$assets/$publisher-$platform" "$out/$publisher"
        cp "$assets/$coordinator-$platform" "$out/$coordinator"
        chmod 600 "$out/$publisher" "$out/$coordinator"
        for notice in $notices; do
            cp "$assets/$notice" "$out/$notice"
        done
        cp "$assets/build-plan.json" "$out/"
        test "$(digest "$out/$publisher")" = "$publisher_digest" || fail "SHA-256 mismatch after copying $publisher"
        test "$(digest "$out/$coordinator")" = "$coordinator_digest" || fail "SHA-256 mismatch after copying $coordinator"
        verify_notices "$out"
        cmp -s "$plan" "$out/build-plan.json" || fail 'candidate plan changed while copying'
        chmod 700 "$out/$publisher" "$out/$coordinator"
        (
            cd "$out"
            shasum -a 256 "$publisher" "$coordinator" $notices build-plan.json > installed.sha256
        )
        ;;
    *) fail 'expected build, stage or install' ;;
esac
