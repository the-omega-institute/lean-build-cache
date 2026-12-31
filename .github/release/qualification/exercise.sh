#!/bin/sh
set -eu
test "$#" = 2 || test "$#" = 3
script_dir=$(CDPATH="" cd -- "$(dirname -- "$0")" && pwd -P)
tools_dir=$(realpath "$1")
plan=$(realpath "${3:-$script_dir/plan.json}")
mkdir "$2"
cd "$2"
root=$(pwd -P)
publisher="$tools_dir/trureturing-compiler-publication"
coordinator="$tools_dir/compiler-release-coordinator"

capture() {
    name=$1 expected=$2
    shift 2
    printf '%s\n' "$@" > "$name.argv"
    actual=0
    env -i PATH=/usr/bin:/bin "$@" > "$name.stdout" 2> "$name.stderr" || actual=$?
    printf '%s\n' "$actual" > "$name.exit"
    if test "$actual" != "$expected"; then
        cat "$name.stdout" "$name.stderr" >&2
        return 1
    fi
}

printf '%s\n' '{"phase":"shards","assignment":[0,2],"units":{},"receipts":{"lanes":[0,2]}}' > same.json
printf '%s\n' '{"phase":"shards","assignment":[0,2],"units":{},"receipts":{"lanes":[2,0]}}' > wrong.json
capture publisher-valid 0 "$publisher" check-compiler-batch "$root/same.json"
test ! -s publisher-valid.stdout && test ! -s publisher-valid.stderr
capture publisher-invalid 1 "$publisher" check-compiler-batch "$root/wrong.json"
test ! -s publisher-invalid.stdout
grep -Fx 'compiler result differs from assigned batch' publisher-invalid.stderr
capture coordinator-no-plan 2 "$coordinator"
test ! -s coordinator-no-plan.stdout
grep -Fx 'compiler-release-coordinator: expected --plan' coordinator-no-plan.stderr
capture coordinator-prepare-missing 1 "$coordinator" --plan "$root/missing.json" --prepare-only --directory "$root/resume"
test ! -s coordinator-prepare-missing.stdout
grep -Fx 'compiler-release-coordinator: compiler-pending-shards failed: exit status: 1' coordinator-prepare-missing.stderr
test ! -e resume/pending.json && test ! -e resume/module-plan.json

# The pin reader rejects mismatched repositories before creating an API client.
# The correct repository reaches the next required input, which is absent here.
bound_repo=$(jq -er .binding.repository "$plan")
different_repo=qualification/other-repository
test "$different_repo" != "$bound_repo"
capture pin-matches-binding 1 /usr/bin/env RUNNER_TEMP="$root" GITHUB_OUTPUT="$root/pin-match.step" \
    GITHUB_RUN_ID=1 GITHUB_RUN_ATTEMPT=1 GITHUB_REPOSITORY="$bound_repo" "$publisher" pin-compiler
test ! -s pin-matches-binding.stdout && test ! -e pin-match.step
grep -Fx 'environment variable not found' pin-matches-binding.stderr
capture pin-rejects-rebinding 1 /usr/bin/env RUNNER_TEMP="$root" GITHUB_OUTPUT="$root/pin-overridden.step" \
    GITHUB_RUN_ID=1 GITHUB_RUN_ATTEMPT=1 GITHUB_REPOSITORY="$different_repo" \
    LEAN_CACHE_REPOSITORY="$different_repo" LEAN_CACHE_BRANCH=arbitrary "$publisher" pin-compiler
test ! -s pin-rejects-rebinding.stdout && test ! -e pin-overridden.step
grep -Fx 'unexpected compiler repository' pin-rejects-rebinding.stderr

branch=$(jq -er .binding.branch "$plan")
wrong_branch=qualification-invalid
test "$branch" != "$wrong_branch"
capture writer-rejects-rebinding 1 /usr/bin/env RUNNER_TEMP="$root" INPUT_KIND=compiler \
    GITHUB_REPOSITORY="$bound_repo" GITHUB_EVENT_NAME=push GITHUB_REF_PROTECTED=true \
    STRATALINT_CACHE_WRITES=true GITHUB_REF="refs/heads/$wrong_branch" \
    GITHUB_WORKFLOW_REF="$bound_repo/.github/workflows/cache-release-publish.yml@refs/heads/$wrong_branch" \
    LEAN_CACHE_REPOSITORY="$bound_repo" LEAN_CACHE_BRANCH="$wrong_branch" "$publisher" module-stage
test ! -s writer-rejects-rebinding.stdout && test ! -e module-index.json.partial
grep -Fx "shared cache writes require the protected $branch Release publisher" writer-rejects-rebinding.stderr
