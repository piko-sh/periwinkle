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

# hack/lib/init.sh - Shared setup for the hack/ scripts.
#
# Source it at the top of each script:
#   source "$(dirname -- "${BASH_SOURCE[0]}")/../lib/init.sh" || exit 1

set -euo pipefail

# PERIWINKLE_ROOT locates the checkout without changing the caller's working directory.
PERIWINKLE_ROOT=$(CDPATH='' cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P) ||
    return 1
export PERIWINKLE_ROOT

# shellcheck source-path=SCRIPTDIR
# shellcheck source=./logging.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/logging.sh"
# shellcheck source=./go.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/go.sh"
