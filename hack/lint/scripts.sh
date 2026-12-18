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

# hack/lint/scripts.sh - Lint every hack/ script with shellcheck.
#
# Usage:
#   ./hack/lint/scripts.sh

# shellcheck source=../lib/init.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/../lib/init.sh" || exit 1

main() {
    command -v shellcheck >/dev/null 2>&1 ||
        periwinkle::log::fatal "shellcheck is not installed (apt install shellcheck or brew install shellcheck)"

    local script failed=0 total=0
    while IFS= read -r -d '' script; do
        total=$((total + 1))
        if shellcheck -x -s bash -S warning -e SC1091 "$script"; then
            periwinkle::log::success "${script#"$PERIWINKLE_ROOT/"}"
        else
            periwinkle::log::error "${script#"$PERIWINKLE_ROOT/"}"
            failed=$((failed + 1))
        fi
    done < <(cd -- "$PERIWINKLE_ROOT" && git ls-files -z --cached --others --exclude-standard -- 'hack/*.sh' |
        while IFS= read -r -d '' file; do printf '%s\0' "$PERIWINKLE_ROOT/$file"; done)

    ((failed == 0)) || periwinkle::log::fatal "$failed of $total scripts have shellcheck findings"
    periwinkle::log::success "all $total scripts passed shellcheck"
}

main "$@"
