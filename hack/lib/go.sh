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

# hack/lib/go.sh - Workspace module helpers for the hack/ scripts.
#
# Every module listed in go.work requires its sibling modules at v0.0.0, and
# go.work replaces those versions with the local directories. A module's own
# go mod commands ignore go.work, so these helpers add the same replaces to the
# module's go.mod for the length of one command and remove them afterwards.

# PERIWINKLE_MODULE is the root module path.
readonly PERIWINKLE_MODULE="piko.sh/periwinkle"

# periwinkle::go::module_dirs prints each go.work module directory relative to
# the checkout root, with the root itself as ".".
# Outputs:
#   One directory per line on stdout.
periwinkle::go::module_dirs() {
    (cd -- "$PERIWINKLE_ROOT" && GOWORK="$PERIWINKLE_ROOT/go.work" go work edit -json) |
        awk -F'"' '/"DiskPath"/ { path = $4; sub(/^\.\//, "", path); print (path == "" ? "." : path) }'
}

# periwinkle::go::module_path prints the module path for a workspace directory.
# Arguments:
#   $1 is the directory relative to the checkout root.
periwinkle::go::module_path() {
    if [[ "$1" == "." ]]; then
        printf '%s\n' "$PERIWINKLE_MODULE"
    else
        printf '%s/%s\n' "$PERIWINKLE_MODULE" "$1"
    fi
}

# periwinkle::go::path_to_root prints the relative path from a module directory
# back to the checkout root.
# Arguments:
#   $1 is the directory relative to the checkout root.
periwinkle::go::path_to_root() {
    local directory="$1" up="" segment
    if [[ "$directory" == "." ]]; then
        printf '.\n'
        return 0
    fi
    while IFS= read -r segment; do
        [[ -n "$segment" ]] && up="../${up}"
    done < <(tr '/' '\n' <<<"$directory")
    printf '%s\n' "${up%/}"
}

# periwinkle::go::with_local_replace runs a command in a module directory with
# GOWORK=off and a temporary local replace for every other workspace module the
# go.mod does not already replace.
# Arguments:
#   $1 is the module directory relative to the checkout root.
#   $@ after it is the command to run.
# Returns:
#   The command's exit status. The go.mod is restored either way.
periwinkle::go::with_local_replace() {
    local directory="$1"
    shift
    local self target existing
    self=$(periwinkle::go::module_path "$directory")
    target=$(periwinkle::go::path_to_root "$directory")
    existing=$(cd -- "$PERIWINKLE_ROOT/$directory" && GOWORK=off go mod edit -json |
        awk -F'"' '/"Replace"/ { inside = 1 } inside && /"Path"/ { print $4 }')

    local status=0
    (
        cd -- "$PERIWINKLE_ROOT/$directory" || exit 1
        export GOWORK=off
        local added=() other module
        while IFS= read -r other; do
            module=$(periwinkle::go::module_path "$other")
            [[ "$module" == "$self" ]] && continue
            grep -qxF -- "$module" <<<"$existing" && continue
            if [[ "$other" == "." ]]; then
                go mod edit -replace "${module}=${target}"
            else
                go mod edit -replace "${module}=${target}/${other}"
            fi
            added+=("$module")
        done < <(periwinkle::go::module_dirs)
        local inner=0
        "$@" || inner=$?
        for module in "${added[@]+"${added[@]}"}"; do
            go mod edit -dropreplace "$module"
        done
        exit "$inner"
    ) || status=$?
    return "$status"
}
