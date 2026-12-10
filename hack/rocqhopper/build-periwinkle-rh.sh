#!/bin/bash
# Copyright 2026 PolitePixels Limited
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
# This project stands against fascism, authoritarianism, and all forms of
# oppression. We built this to empower people, not to enable those who would
# strip others of their rights and dignity.

# hack/rocqhopper/build-periwinkle-rh.sh - Build the Periwinkle checker against a local
# RocqHopper checkout.
#
# ROCQHOPPER_DIR falls back to ROCQHOPPER_SRC and then ROCQHOPPER. One of them, or
# --rocqhopper, is required.

# shellcheck source-path=SCRIPTDIR
# shellcheck source=../lib/init.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/../lib/init.sh" || exit 1

# BUILD_WORKSPACE holds the private Go workspace until the script exits.
BUILD_WORKSPACE=""

# STAGED_BINARY names the temporary executable beside its destination.
STAGED_BINARY=""

# show_usage describes the build inputs and optional checks.
show_usage() {
    cat <<EOF
Usage: ${0##*/} [options]

  --rocqhopper DIR  RocqHopper checkout (ROCQHOPPER_DIR)
  --rev COMMIT      Build from a Git archive of this revision (ROCQHOPPER_REV)
  --working-tree    Include local RocqHopper changes (ROCQHOPPER_WORKING_TREE=1)
  --asmast DIR      asmast checkout (ASMAST)
  --out FILE        Destination (default hack/rocqhopper/bin/periwinkle-rh)
  --vet             Vet the Go module before replacing the binary
  --test            Run the module tests before replacing the binary
  --lint            Run golangci-lint on the module before replacing the binary
  --no-publish      Run the requested checks without replacing the binary
  --dry-run         Validate the inputs and show the build without writing files
  -h, --help        Show this help

Without a revision, a modified checkout uses the working tree and a clean one uses HEAD.
EOF
}

# cleanup removes the temporary binary and workspace and exits with the build status.
# A cleanup failure changes a successful build status to 1.
# Arguments:
#   $1 supplies the build status.
cleanup() {
    local status="$1"
    trap '' HUP INT TERM
    if [[ -n "$STAGED_BINARY" ]] && ! rm -f -- "$STAGED_BINARY"; then
        if (( status == 0 )); then status=1; fi
    fi
    if [[ -n "$BUILD_WORKSPACE" ]] && ! rm -rf -- "${BUILD_WORKSPACE:?}"; then
        if (( status == 0 )); then status=1; fi
    fi
    exit "$status"
}

# validate_output exits with status 1 for an invalid output path or parent directory.
# Arguments:
#   $1 names the absolute output path.
validate_output() {
    local destination="$1"
    local parent

    case "$destination" in
        */ | */. | */..) periwinkle::log::fatal "Expected an output file at $destination" ;;
    esac
    if [[ -L "$destination" || ( -e "$destination" && ! -f "$destination" ) ]]; then
        periwinkle::log::fatal "Expected a regular output file at $destination"
    fi
    parent=$(dirname -- "$destination")
    while [[ ! -e "$parent" && ! -L "$parent" ]]; do
        parent=$(dirname -- "$parent")
    done
    [[ -d "$parent" ]] || periwinkle::log::fatal "Expected an output directory at $parent"
}

# select_revision prints the full commit hash or exits with status 1.
# Arguments:
#   $1 names the RocqHopper checkout.
#   $2 selects the Git revision.
select_revision() {
    local checkout="$1"
    local revision="$2"
    local commit

    commit=$(git -C "$checkout" rev-parse --verify --quiet --end-of-options "${revision}^{commit}") ||
        periwinkle::log::fatal "RocqHopper has no commit $revision"
    printf '%s\n' "$commit"
}

# configure_workspace sets GOWORK to a private workspace for the local modules.
# Arguments:
#   $1 names the RocqHopper source directory.
#   $2 optionally names an asmast checkout override.
configure_workspace() {
    local source_directory="$1"
    local asmast_directory="$2"
    local zero_version="v0.0.0-00010101000000-000000000000"

    (
        cd -- "$BUILD_WORKSPACE"
        GOWORK=off go work init "$source_directory" "$source_directory/cmd" \
            "$source_directory/lang/c" "$PERIWINKLE_ROOT/cmd/periwinkle-rh"
    )
    export GOWORK="$BUILD_WORKSPACE/go.work"
    go work edit \
        -replace="piko.sh/periwinkle@v0.0.0=$PERIWINKLE_ROOT" \
        -replace="rocqhopper.sh/rocqhopper@$zero_version=$source_directory" \
        -replace="rocqhopper.sh/rocqhopper/cmd@$zero_version=$source_directory/cmd"
    if [[ -n "$asmast_directory" ]]; then
        go work edit -replace="piko.sh/asmast=$asmast_directory"
    fi
}

# run_checks builds the checker into STAGED_BINARY and runs the requested checks.
# Arguments:
#   $1 names the checker module directory.
#   $2 enables go vet when set to 1.
#   $3 enables go test when set to 1.
#   $4 enables golangci-lint when set to 1.
run_checks() {
    local module_directory="$1"
    local run_vet="$2"
    local run_tests="$3"
    local run_lint="$4"

    cd -- "$module_directory"
    periwinkle::log::run go build -o "$STAGED_BINARY" .
    [[ -f "$STAGED_BINARY" && -s "$STAGED_BINARY" && -x "$STAGED_BINARY" ]] ||
        periwinkle::log::fatal "Go produced no executable"
    if [[ "$run_vet" == 1 ]]; then
        periwinkle::log::run go vet ./...
    fi
    if [[ "$run_tests" == 1 ]]; then
        periwinkle::log::run go test -count=1 ./...
    fi
    if [[ "$run_lint" == 1 ]]; then
        periwinkle::log::run golangci-lint run --config "$PERIWINKLE_ROOT/.golangci.yml" ./...
    fi
}

# publish_binary replaces the destination and reports the executable's SHA-256 hash.
# Arguments:
#   $1 names the absolute output path.
publish_binary() {
    local destination="$1"
    local checksum

    if command -v sha256sum >/dev/null 2>&1; then
        checksum=$(sha256sum < "$STAGED_BINARY")
    else
        checksum=$(shasum -a 256 < "$STAGED_BINARY")
    fi
    validate_output "$destination"
    if [[ "$(mv --help 2>/dev/null)" == *--no-target-directory* ]]; then
        mv -fT -- "$STAGED_BINARY" "$destination"
    else
        mv -f -- "$STAGED_BINARY" "$destination"
    fi
    STAGED_BINARY=""
    periwinkle::log::success "Built $destination"
    periwinkle::log::info "SHA-256 ${checksum%% *}"
}

# main publishes the checker after the requested checks pass.
# A dry run prints the build plan to stdout without creating files.
# Arguments:
#   $@ supplies the build options.
# Returns:
#   Invalid arguments give status 2. Build and check failures retain their exit status.
main() {
    local script_directory="$PERIWINKLE_ROOT/hack/rocqhopper"
    local module_directory="$PERIWINKLE_ROOT/cmd/periwinkle-rh"
    local checkout="${ROCQHOPPER_DIR:-${ROCQHOPPER_SRC:-${ROCQHOPPER:-}}}"
    local asmast_directory="${ASMAST:-}"
    local revision="${ROCQHOPPER_REV:-}"
    local working_tree="${ROCQHOPPER_WORKING_TREE:-0}"
    local dry_run=0 run_vet=0 run_tests=0 run_lint=0 publish=1
    local destination changes commit source_directory go_version

    local work_root="$script_directory/.tmp"
    destination="$script_directory/bin/periwinkle-rh"

    while (( $# > 0 )); do
        case "$1" in
            --rocqhopper | --rev | --asmast | --out)
                [[ -n "${2:-}" && "$2" != --* ]] || periwinkle::log::fatal "$1 needs a value" 2
                case "$1" in
                    --rocqhopper) checkout="$2" ;;
                    --rev) revision="$2" ;;
                    --asmast) asmast_directory="$2" ;;
                    --out) destination="$2" ;;
                esac
                shift
                ;;
            --working-tree) working_tree=1 ;;
            --dry-run) dry_run=1 ;;
            --vet) run_vet=1 ;;
            --test) run_tests=1 ;;
            --lint) run_lint=1 ;;
            --no-publish) publish=0 ;;
            -h | --help) show_usage; return 0 ;;
            *) show_usage >&2; periwinkle::log::fatal "Unknown argument $1" 2 ;;
        esac
        shift
    done

    [[ "$working_tree" == 0 || "$working_tree" == 1 ]] ||
        periwinkle::log::fatal "ROCQHOPPER_WORKING_TREE must be 0 or 1" 2
    [[ -z "$revision" || "$working_tree" == 0 ]] ||
        periwinkle::log::fatal "Choose either --rev or --working-tree" 2
    [[ -n "$checkout" ]] || periwinkle::log::fatal "Set ROCQHOPPER_DIR or pass --rocqhopper" 2
    [[ -d "$checkout" ]] || periwinkle::log::fatal "No RocqHopper checkout at $checkout (--rocqhopper)"
    if [[ -n "$asmast_directory" ]]; then
        [[ -f "$asmast_directory/go.mod" ]] || periwinkle::log::fatal "No asmast module at $asmast_directory (--asmast)"
        asmast_directory=$(CDPATH='' cd -- "$asmast_directory" && pwd -P)
    fi
    [[ -f "$module_directory/go.mod" ]] || periwinkle::log::fatal "No Go module at $module_directory"
    checkout=$(CDPATH='' cd -- "$checkout" && pwd -P)
    [[ "$destination" == /* ]] || destination="$PWD/$destination"
    validate_output "$destination"

    commit=$(select_revision "$checkout" "${revision:-HEAD}")
    if [[ -z "$revision" && "$working_tree" == 0 ]]; then
        changes=$(git --no-optional-locks -C "$checkout" status --porcelain)
        if [[ -n "$changes" ]]; then working_tree=1; fi
    fi
    if [[ "$working_tree" == 1 ]]; then
        [[ -f "$checkout/kit/instrument/facade.go" ]] || periwinkle::log::fatal "Missing RocqHopper instrument API in $checkout"
        periwinkle::log::info "RocqHopper $commit+worktree in $checkout"
    else
        git -C "$checkout" cat-file -e "$commit:kit/instrument/facade.go" 2>/dev/null ||
            periwinkle::log::fatal "RocqHopper $commit has no instrument API"
        periwinkle::log::info "RocqHopper $commit (Git archive)"
    fi
    periwinkle::log::info "Periwinkle $PERIWINKLE_ROOT"
    if [[ -n "$asmast_directory" ]]; then
        periwinkle::log::info "asmast $asmast_directory"
    fi

    if [[ "$dry_run" == 1 ]]; then
        printf '+ create a private build directory under %q\n' "$work_root"
        if [[ "$working_tree" == 0 ]]; then
            printf '+ git -C %q archive --format=tar %q\n' "$checkout" "$commit"
        fi
        printf '+ go build in %q\n' "$module_directory"
        if [[ "$run_vet" == 1 ]]; then printf '+ go vet ./...\n'; fi
        if [[ "$run_tests" == 1 ]]; then printf '+ go test -count=1 ./...\n'; fi
        if [[ "$run_lint" == 1 ]]; then printf '+ golangci-lint run ./...\n'; fi
        if [[ "$publish" == 1 ]]; then printf '+ publish %q\n' "$destination"; fi
        return 0
    fi

    trap 'cleanup "$?"' EXIT
    trap 'exit 129' HUP
    trap 'exit 130' INT
    trap 'exit 143' TERM

    mkdir -p -- "$work_root/gocache" "$(dirname -- "$destination")"
    BUILD_WORKSPACE=$(mktemp -d "$work_root/build.XXXXXXXX")
    export GOCACHE="$work_root/gocache" GOMAXPROCS="${GOMAXPROCS:-4}"
    export TMPDIR="$BUILD_WORKSPACE" GOTMPDIR="$BUILD_WORKSPACE"

    source_directory="$checkout"
    if [[ "$working_tree" == 0 ]]; then
        source_directory="$BUILD_WORKSPACE/src"
        mkdir -- "$source_directory"
        git -C "$checkout" archive --format=tar "$commit" | tar -x -C "$source_directory"
    fi
    configure_workspace "$source_directory" "$asmast_directory"
    STAGED_BINARY=$(mktemp "$destination.XXXXXXXX")
    run_checks "$module_directory" "$run_vet" "$run_tests" "$run_lint"
    go_version=$(go version)
    periwinkle::log::info "$go_version"
    if [[ "$publish" == 1 ]]; then
        publish_binary "$destination"
    else
        periwinkle::log::success "Checked $module_directory"
    fi
}

main "$@"
