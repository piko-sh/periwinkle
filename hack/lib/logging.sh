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

# hack/lib/logging.sh - Coloured log helpers for the hack/ scripts.

if [[ -n "${_PERIWINKLE_LOGGING_LOADED:-}" ]]; then
    return 0
fi
readonly _PERIWINKLE_LOGGING_LOADED=1

if [[ -t 2 && -z "${NO_COLOR:-}" && "${TERM:-}" != dumb ]]; then
    readonly PERIWINKLE_RED=$'\033[0;31m'
    readonly PERIWINKLE_GREEN=$'\033[0;32m'
    readonly PERIWINKLE_BLUE=$'\033[0;34m'
    readonly PERIWINKLE_RESET=$'\033[0m'
else
    readonly PERIWINKLE_RED=''
    readonly PERIWINKLE_GREEN=''
    readonly PERIWINKLE_BLUE=''
    readonly PERIWINKLE_RESET=''
fi

# periwinkle::log::info writes an informational message to stderr.
# Arguments:
#   $@ supplies the message.
periwinkle::log::info() {
    printf '%s[INFO]%s %s\n' "$PERIWINKLE_BLUE" "$PERIWINKLE_RESET" "$*" >&2
}

# periwinkle::log::success writes a success message to stderr.
# Arguments:
#   $@ supplies the message.
periwinkle::log::success() {
    printf '%s[OK]%s %s\n' "$PERIWINKLE_GREEN" "$PERIWINKLE_RESET" "$*" >&2
}

# periwinkle::log::error writes an error message to stderr.
# Arguments:
#   $@ supplies the message.
periwinkle::log::error() {
    printf '%s[ERROR]%s %s\n' "$PERIWINKLE_RED" "$PERIWINKLE_RESET" "$*" >&2
}

# periwinkle::log::fatal writes a failure to stderr and exits.
# Arguments:
#   $1 supplies the message.
#   $2 sets the exit status and defaults to 1.
periwinkle::log::fatal() {
    printf '%s[FATAL]%s %s\n' "$PERIWINKLE_RED" "$PERIWINKLE_RESET" "$1" >&2
    exit "${2:-1}"
}

# periwinkle::log::run logs the command to stderr before running it.
# Arguments:
#   $@ supplies the command and its arguments.
# Returns:
#   The function returns the command's exit status.
periwinkle::log::run() {
    {
        printf '%s+%s' "$PERIWINKLE_BLUE" "$PERIWINKLE_RESET"
        printf ' %q' "$@"
        printf '\n'
    } >&2
    "$@"
}
