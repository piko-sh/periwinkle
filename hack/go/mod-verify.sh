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

# hack/go/mod-verify.sh - Verify module checksums and that every go.work module
# is tidy, without changing any file.
#
# Usage:
#   ./hack/go/mod-verify.sh

# shellcheck source=../lib/init.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/../lib/init.sh" || exit 1

main() {
    local directory failed=0
    while IFS= read -r directory; do
        periwinkle::log::info "go mod verify and tidy -diff $directory"
        periwinkle::go::with_local_replace "$directory" go mod verify || failed=1
        periwinkle::go::with_local_replace "$directory" go mod tidy -diff || failed=1
    done < <(periwinkle::go::module_dirs)
    ((failed == 0)) || periwinkle::log::fatal "go.mod files are not verified and tidy; run make tidy"
    periwinkle::log::success "go.mod files verified"
}

main "$@"
