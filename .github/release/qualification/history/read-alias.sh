#!/bin/sh
# Continue a successful, disposable ARM64 history job. All commits stay local.
set -eu
umask 077
# Only the installed reader needs the job's read-only credential.
unset read_token
read_token=${GH_TOKEN-}
unset GH_TOKEN GITHUB_TOKEN GITHUB_OUTPUT GITHUB_STEP_SUMMARY
base=${RUNNER_TEMP:?}/compiler-history
out=$base/alias
cd "$base/source"
test "$PWD" = "$(pwd -P)"
test "$(cat "$base/consume/run.exit")" = 0
test "$(git rev-parse --show-toplevel)" = "$PWD"
mkdir "$out" "$out/work"
finish() {
    code=$?
    trap - 0
    printf '%s\n' "$code" > "$out/run.exit"
    date -u +%FT%TZ > "$out/end"
    exit "$code"
}
trap finish 0
test -n "$read_token" || exit 1
date -u +%FT%TZ > "$out/start"
work=$out/work
export HOME="$base/prepare/home" PATH="$base/prepare/sdk/bin:/usr/bin:/bin" LC_ALL=C TZ=UTC
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 GIT_ALLOW_PROTOCOL=https
export MATHLIB_NO_CACHE_ON_UPDATE=1 STRATALINT_CACHE_WRITES=false LEAN_MODULE_ACTIONS_CACHE=0
export LEAN_CACHE_OBSERVE=1 LEAN_MODULE_READ_TRACE=1
source=efea5bf9486b5d5e913355e8bf3e2da716a0deac
tag=lean-modules-$source
group=D5.S3.ConceptDynamics.GovernanceFixedPoint
core=$group.Core
blind=$group.BlindGateUnique
locked=56a005855ea17e0b0958f73ec801ae140b0a1679
changed=1ace980590d0a4e4805bb23478273ca7b6967206
index=2c2c599a78606012d4b8cda693b63ab760b3970d84f035871c1cce5d9d4ed9d9
publisher=$base/consume/v0.3.15/installed/trureturing-compiler-publication
mathlib=.lake/packages/mathlib
ref=$base/consume/reference.sha256

run() (
    label=$1
    shift
    printf '%s\n' "$label" > "$out/last-step"
    printf '%s\n' "$@" > "$out/$label.argv"
    case "$label" in
        *.read) export GH_TOKEN="$read_token" GITHUB_OUTPUT="$out/$label.output" ;;
    esac
    code=0
    # The exact reader can decline a pin before fetching any shard. Keep
    # Git's command names and exits, without argv, URLs or environment.
    if test "$label" = same.read; then
        unset GIT_TRACE2_ENV_VARS GIT_TRACE2_CONFIG_PARAMS
        export GIT_TRACE2_EVENT="$work/git.jsonl"
    fi
    /usr/bin/time -p -o "$out/$label.time" "$@" </dev/null > "$out/$label.stdout" \
        2> "$out/$label.stderr" || code=$?
    printf '%s\n' "$code" > "$out/$label.exit"
    exit "$code"
)

# Use the same locked repositories as the earlier run, before Lake wrote
# any files into them. Keep all warm outputs apart until exact recovery.
mv .lake/build "$work/history"
mv .lake/packages "$work/warm"
mv "$base/prepare/pristine" .lake/packages
while read -r name url sha; do
    pkg=.lake/packages/$name
    test "$(git -C "$pkg" rev-parse HEAD)" = "$sha"
    run "$name.status" git -C "$pkg" status --porcelain=v1 --ignored=matching --untracked-files=all \
        -- . ':(exclude).lake/build'
    test ! -s "$out/$name.status.stdout"
    test ! -e "$pkg/.lake"
    test ! -L "$pkg/.lake"
done < "$base/prepare/lock.entries.stdout"

# Use the interface inventory from the historical Reg profile and just its
# one additional Git dependency. Retain the prepared Omega source and marker.
test "$(git rev-parse HEAD)" = "$source"
test -f src/D5Checks/host_lake.py
printf '%s  %s\n' \
    5f2ff944b317a2c6f4ef24f247c1d47687e4fe069306844fa73ddc55666fee1e "$publisher" \
    32fbcd6462607954a6245277b69f743b63f5c8244089f9a42c5393825f7a1f0a .config/mise/conf.d/reg-interface.toml \
    5e70c2ccd536cda59f8511c6dd7221766baac2847534c69053a00e8efb061187 Reg/lake-manifest.json \
    c29e0fa23139bad3a663cd49cef3d0ac11e5e9d258da6220efa2c30724d692bd lakefile.toml \
    b088d2bbae4cb5d04d8acf2e7ef58138fdb2881b9b3ee29cbe744cd4a1fe9b93 lake-manifest.json |
    sha256sum --strict -c - > "$out/inputs"
profile=.config/mise/conf.d/reg-interface.toml
url=$(sed -n 's/^url = "\(.*linux-aarch64.tar.gz\)"$/\1/p' "$profile")
run inventory.download curl -qfsSL --proto '=https' --proto-redir '=https' --max-filesize 1215134 \
    --output "$work/kit.tar.gz" "$url"
printf '%s  %s\n' 938f384d28f30b5a308cbcaa971122a58314712750e1b77740281b7cf28de16d \
    "$work/kit.tar.gz" | sha256sum --strict -c - >> "$out/inputs"
run inventory.extract tar -xzf "$work/kit.tar.gz" -C "$work" --strip-components=3 \
    trureturing-lean-report/tools/lean-inspector/trureturing-interface-inventory
export TRURETURING_INTERFACE_INVENTORY="$work/trureturing-interface-inventory"
interface=.lake/packages/leanInspectorInterface
repo=$(jq -er '.packages[]|select(.name=="leanInspectorInterface")|.url' Reg/lake-manifest.json)
rev=$(jq -er '.packages[]|select(.name=="leanInspectorInterface")|.rev' Reg/lake-manifest.json)
run interface.init git init -q --template= "$interface"
run interface.origin git -C "$interface" remote add origin "$repo"
run interface.fetch git -C "$interface" fetch --depth 1 --no-tags origin "$rev"
run interface.checkout git -C "$interface" checkout -q --detach "$rev"
test "$(git -C "$interface" rev-parse HEAD)" = "$rev"
run inventory "$TRURETURING_INTERFACE_INVENTORY" "$PWD"

# The historical checkout ignores /tools. Even a two-root graph loads
# the Reg inspector declaration from the pinned checkpoint runtime.
checkpoint=Meta/checkpoint-workspace/mise.toml
declaration=tools/lean-inspector-reg/lakefile.toml
test ! -e tools
test ! -L tools
printf '%s  %s\n' 4a9635bddf511e617319593c44ac4eb648fc70de7933196e457b75a324c221c7 \
    "$checkpoint" | sha256sum --strict -c - >> "$out/inputs"
url=$(sed -n 's/^url = "\(.*linux-aarch64.tar.gz\)"$/\1/p' "$checkpoint")
run checkpoint.download curl -qfsSL --proto '=https' --proto-redir '=https' --max-filesize 7213259 \
    --output "$work/checkpoint.tar.gz" "$url"
printf '%s  %s\n' ceeb38cb972ba2b1328978d5109e8e12c0e21a746bd6ff4b968cebd702b63c02 \
    "$work/checkpoint.tar.gz" | sha256sum --strict -c - >> "$out/inputs"
run checkpoint.extract tar -xzf "$work/checkpoint.tar.gz" "$declaration"
test ! -L tools
test ! -L tools/lean-inspector-reg
test -f "$declaration"
test ! -L "$declaration"
printf '%s  %s\n' 8d20c3caa7fee6aabda4e38570fd6f99687a0d0e3316aab350531bb6fe845d45 \
    "$declaration" | sha256sum --strict -c - >> "$out/inputs"

run original.keys "$publisher" compiler-source-keys "$core" "$blind"
jq -se --arg a "$core" --arg b "$blind" '
    length==1 and (.[0] |
    (.targets|keys)==([$a,$b]|sort) and
    .targets[$a].key=="f14d3cd21d864c561ce39ffe12081c2cf94cea7a8cd2342cad7d2ec94e78cc89" and
    .targets[$b].key=="90a419943842eb9d279af5fd5bb32c9a9b4514344dd9e15692d2280461a0f760" and
    .targets[$a].deps==[] and .targets[$b].deps==[$a])' "$out/original.keys.stdout"

# The official commit immediately following the release changes Lean sources
# only. Try that revision first, without borrowing any of the warm outputs.
run fetch git -C "$mathlib" fetch --depth 1 --no-tags origin "$changed"
cp lakefile.toml "$out/original.toml"
cp lake-manifest.json "$out/original.json"
for mode in different same; do
    rev=$changed
    if test "$mode" = same; then rev=$locked; fi
    run "$mode.checkout" git -C "$mathlib" checkout -q --detach "$rev"
    test "$(git -C "$mathlib" rev-parse HEAD)" = "$rev"
    sed "s/v4[.]35[.]0/$rev/" "$out/original.toml" > lakefile.toml
    sed "25s/v4[.]35[.]0/$rev/;22s/$locked/$rev/" "$out/original.json" > lake-manifest.json
    jq -e --arg rev "$rev" --slurpfile initial "$out/original.json" '
        .==($initial[0] | (.packages[] | select(.name=="mathlib") | .inputRev,.rev)=$rev)
    ' lake-manifest.json
    run "$mode.commit" git -c 'user.name=Compiler qualification' -c user.email=qualification@example.invalid \
        commit -qm "Read historical modules with Mathlib $rev" -- lakefile.toml lake-manifest.json
    run "$mode.head" git rev-parse HEAD
    test "$(cat "$out/$mode.head.stdout")" != "$source"
    run "$mode.diff" git diff "$source" HEAD --
    run "$mode.status" git status --porcelain --untracked-files=all
    test ! -s "$out/$mode.status.stdout"
    run "$mode.keys" "$publisher" compiler-source-keys "$core" "$blind"
    jq -se --slurpfile old "$out/original.keys.stdout" '
        length==1 and (.[0].targets as $rows | $old[0].targets as $before |
        ($rows|keys)==($before|keys) and all($rows|keys[];
          ($rows[.].key|test("^[a-f0-9]{64}$")) and $rows[.].key!=$before[.].key and
          $rows[.].deps==$before[.].deps))' "$out/$mode.keys.stdout"
    test ! -e .lake/build
    rc=0
    run "$mode.read" "$publisher" module-shard-recovery restore compiler false "$tag" \
        targets-file "$base/consume/roots" || rc=$?
    test ! -L .lake
    test ! -L .lake/build
    sed -n 's/^LEAN_CACHE_TRANSFER //p' "$out/$mode.read.stderr" > "$out/$mode.transfers"
    sed -n 's/^LEAN_CACHE_OBSERVATION //p' "$out/$mode.read.stderr" > "$out/$mode.members"
    if test "$mode" = different; then
        test "$rc" -eq 1
        jq -se --arg source "$source" '.==[{requested:2,restored:0,compiler_restored:0,source:$source}]' \
            "$out/different.read.stdout"
        jq -se --arg a "$core" --arg b "$blind" '
            [.[]|select(.kind=="compiler" and .reason=="compiler-key-mismatch")|.module]|sort==([$a,$b]|sort)
        ' "$out/different.members"
        test ! -s "$out/different.transfers"
        test ! -s "$out/different.read.output"
        if test -d .lake/build; then
            find .lake/build ! -type d -print > "$out/different.paths"
            test ! -s "$out/different.paths"
            mv .lake/build "$work/empty"
        fi
    else
        if test -f "$work/git.jsonl"; then
            jq -c 'select(.event=="cmd_name" or .event=="exit") |
                {event,name,code}' "$work/git.jsonl" > "$out/same.git"
        fi
        if test "$rc" -ne 0; then
            # Identify the first missing input without changing the reader's result.
            run prior git --no-replace-objects --no-lazy-fetch ls-tree "$source" -- \
                lakefile.toml lake-manifest.json lakefile.lean || :
            run tag git -C "$mathlib" -c protocol.allow=never -c protocol.https.allow=always \
                -c http.followRedirects=false ls-remote --exit-code --tags origin \
                refs/tags/v4.35.0 'refs/tags/v4.35.0^{}' || :
            for item in LAKE_PKG_URL_MAP LAKE_PACKAGES LEAN_COMPILER_WORKSPACE; do
                if printenv "$item" >/dev/null; then printf '%s\n' "$item"; fi
            done > "$out/overrides"
            if test -e .lake/package-overrides.json; then
                printf '%s\n' package-overrides.json >> "$out/overrides"
            fi
            for dir in . .lake/packages/*; do
                git -C "$dir" ls-files -v > "$work/flags" || exit "$rc"
                awk -v dir="$dir" '/^H /{next} {other++} END{print dir,NR,other+0}' "$work/flags"
                if test "$dir" = .; then continue; fi
                git -C "$dir" status --porcelain=v1 --ignored=matching --untracked-files=all \
                    -- . ':(exclude).lake/build'
            done > "$out/checkout-summary"
            exit "$rc"
        fi
        jq -se --arg source "$source" '.==[{requested:2,restored:2,compiler_restored:2,source:$source}]' \
            "$out/same.read.stdout"
        printf 'published_sha256=%s\n' "$index" | cmp - "$out/same.read.output"
        jq -se --arg group "$group" 'length==1 and (.[0] |
            .kind=="compiler" and .shard==$group and .selected==2 and
            .archive_bytes==224842 and .transport=="github-release" and .status=="completed")
        ' "$out/same.transfers"
    fi
done

# Only the matched revision can use the upstream build prepared by Lake.
unset read_token
mv .lake/packages "$work/checked"
mv "$work/warm" .lake/packages
(
    cd .lake/build
    find . ! -type d -print > "$out/same.files"
    sed 's|^\./||' "$out/same.files" > "$out/same.relative"
    sort "$out/same.relative" > "$out/same.paths"
    cmp "$base/consume/expected.paths" "$out/same.paths"
    while IFS= read -r file; do
        test -f "$file" && test ! -L "$file" || exit 1
    done < "$out/same.paths"
    run installed sha256sum --strict -c "$ref"
)
run lake lake --no-cache --no-build build "+$core:olean" "+$blind:olean"
run import lake --no-cache env lean "$base/consume/import.lean"
(cd .lake/build && run verified sha256sum --strict -c "$ref")
run final git status --porcelain --untracked-files=all
test ! -s "$out/final.stdout"
printf '%s\n' 'Changed Mathlib revision rejected. Equivalent SHA read and Lean imports passed.'
