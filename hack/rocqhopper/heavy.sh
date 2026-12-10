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

# hack/rocqhopper/heavy.sh - Run a RocqHopper job under a memory cap.
#
# Usage:
#   ./hack/rocqhopper/heavy.sh <command> [arguments...]
#
# Environment:
#   ROCQHOPPER_LANE selects rocq (default) or falsify.
#   ROCQHOPPER_HEAVY_MAX sets the hard memory limit, which defaults to 12G.
#   ROCQHOPPER_HEAVY_HIGH sets the memory pressure threshold, which defaults to 10G.
#   ROCQHOPPER_HEAVY_MIN_AVAIL requires 12 GiB of available memory by default.
#   ROCQHOPPER_HEAVY_MAX_CPU_PRESSURE defaults to a 40 percent threshold.
#   ROCQHOPPER_HEAVY_WAIT=0 fails immediately if the host or lock is busy.
#   ROCQHOPPER_HEAVY_WAIT_LIMIT allows 600 seconds by default after locking.
#   ROCQHOPPER_HEAVY_FORCE=1 skips resource checks but still takes the lock.
#   ROCQHOPPER_HEAVY_P sets the number of concurrent Go build jobs and defaults to 4.
#   ROCQHOPPER_HEAVY_LOCK overrides the lock file path (defaults to campaign-periwinkle.lock).

# shellcheck source-path=SCRIPTDIR
# shellcheck source=../lib/init.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/../lib/init.sh" || exit 1

# SCOPE_UNIT names the user scope to stop on exit.
SCOPE_UNIT=""

# LAUNCHER_PID identifies the launcher while systemd registers the scope.
LAUNCHER_PID=""

# read_limit prints a non-negative decimal integer with up to 18 digits.
# Leading zeros are invalid except for zero itself.
# Arguments:
#   $1 names the environment variable.
#   $2 supplies the default for an unset or empty variable.
# Returns:
#   An invalid limit gives status 2.
read_limit() {
    local name="$1"
    local value="${!name:-$2}"

    if [[ ! "$value" =~ ^(0|[1-9][0-9]{0,17})$ ]]; then
        periwinkle::log::error "$name must be a non-negative integer"
        return 2
    fi
    printf '%s\n' "$value"
}

# acquire_lock serialises Periwinkle RocqHopper jobs for this user across both lanes.
# Arguments:
#   $1 selects whether to wait for the lock. A value of 1 waits without a timeout.
# Returns:
#   The script exits with status 75 if waiting is disabled and the lock is busy.
acquire_lock() {
    local wait_for_lock="$1"
    local lock_directory="$XDG_RUNTIME_DIR/rocqhopper"
    local lock_file="${ROCQHOPPER_HEAVY_LOCK:-$lock_directory/campaign-periwinkle.lock}"

    mkdir -p -- "$(dirname -- "$lock_file")"
    exec 9>>"$lock_file"
    if [[ "$wait_for_lock" == 1 ]]; then
        flock 9
    elif ! flock -n 9; then
        periwinkle::log::error "Another heavy job is running"
        exit 75
    fi
}

# host_pressure prints the first reason to wait or stays silent if the host is ready.
# Arguments:
#   $1 sets the minimum available memory in GiB.
#   $2 sets the maximum CPU pressure as a whole percentage.
# Returns:
#   Unreadable resource counters give status 1.
host_pressure() {
    local minimum_available="$1"
    local maximum_pressure="$2"
    local available pressure

    available=$(awk '$1 == "MemAvailable:" { print int($2 / 1048576) }' /proc/meminfo) || return 1
    if [[ ! "$available" =~ ^[0-9]+$ ]]; then
        periwinkle::log::error "Could not read available memory"
        return 1
    fi
    if (( available < minimum_available )); then
        printf 'Available memory %s GiB is below %s GiB\n' "$available" "$minimum_available"
        return 0
    fi

    # Older kernels may omit pressure statistics.
    if [[ -e /proc/pressure/cpu ]]; then
        pressure=$(awk '$1 == "some" { split($2, fields, "="); print int(fields[2]) }' /proc/pressure/cpu) || return 1
        if [[ ! "$pressure" =~ ^[0-9]+$ ]]; then
            periwinkle::log::error "Could not read CPU pressure"
            return 1
        fi
        if (( pressure > maximum_pressure )); then
            printf 'CPU pressure %s%% is above %s%%\n' "$pressure" "$maximum_pressure"
        fi
    fi
}

# wait_for_capacity checks host capacity after acquiring the lock.
# The wait limit excludes time spent acquiring the lock.
# Arguments:
#   $1 enables waiting when set to 1.
# Returns:
#   The script exits with status 75 if the host remains busy.
wait_for_capacity() {
    local wait_for_host="$1"
    local minimum_available maximum_pressure limit reason
    local waited=0 delay=10

    minimum_available=$(read_limit ROCQHOPPER_HEAVY_MIN_AVAIL 12)
    maximum_pressure=$(read_limit ROCQHOPPER_HEAVY_MAX_CPU_PRESSURE 40)
    limit=$(read_limit ROCQHOPPER_HEAVY_WAIT_LIMIT 600)

    while true; do
        reason=$(host_pressure "$minimum_available" "$maximum_pressure" 9>&-)
        if [[ -z "$reason" ]]; then
            return 0
        fi
        if [[ "$wait_for_host" == 0 ]] || (( waited >= limit )); then
            periwinkle::log::error "$reason. Giving up after ${waited}s"
            exit 75
        fi
        if (( delay > limit - waited )); then
            delay=$((limit - waited))
        fi
        periwinkle::log::info "$reason. Waiting ${delay}s"
        sleep "$delay" 9>&-
        waited=$((waited + delay))
        delay=$((delay * 2 > 60 ? 60 : delay * 2))
    done
}

# finish stops the scope before releasing the lock and exits with the command status.
# A missing scope is harmless because systemd may have collected it. A failure to stop
# a remaining scope changes a successful command status to 1.
# Arguments:
#   $1 supplies the command status.
finish() {
    local status="$1"
    local failure state

    trap '' HUP INT TERM
    if ! failure=$(systemctl --user stop "$SCOPE_UNIT" 9>&- 2>&1); then
        if ! state=$(systemctl --user show --property=LoadState --value "$SCOPE_UNIT" 9>&-) ||
            [[ "$state" != not-found ]]; then
            periwinkle::log::error "Could not stop $SCOPE_UNIT. $failure"
            if (( status == 0 )); then status=1; fi
        fi
    fi
    exit "$status"
}

# interrupt signals the launcher even if the scope is not registered yet.
# Arguments:
#   $1 supplies the exit status for the received signal.
interrupt() {
    local status="$1"
    trap '' HUP INT TERM
    if [[ -n "$LAUNCHER_PID" ]]; then
        if ! kill -TERM "$LAUNCHER_PID" 2>/dev/null && kill -0 "$LAUNCHER_PID" 2>/dev/null; then
            periwinkle::log::error "Could not stop launcher $LAUNCHER_PID"
        fi
    fi
    exit "$status"
}

# main limits build parallelism and runs the command in a capped systemd scope.
# Arguments:
#   $@ supplies the command and its arguments.
# Returns:
#   Invalid arguments give status 2 and a busy host gives status 75.
#   Otherwise the script preserves the command status unless cleanup fails.
main() {
    local lane="${ROCQHOPPER_LANE:-rocq}"
    local wait_for_host="${ROCQHOPPER_HEAVY_WAIT:-1}"
    local force="${ROCQHOPPER_HEAVY_FORCE:-0}"
    local parallelism

    if (( $# == 0 )); then
        printf 'Usage: %s <command> [arguments...]\n' "${0##*/}" >&2
        exit 2
    fi
    if [[ "$lane" != rocq && "$lane" != falsify ]]; then
        periwinkle::log::error "Unknown lane $lane. Use rocq or falsify"
        exit 2
    fi
    if [[ ! "$wait_for_host" =~ ^[01]$ || ! "$force" =~ ^[01]$ ]]; then
        periwinkle::log::error "ROCQHOPPER_HEAVY_WAIT and ROCQHOPPER_HEAVY_FORCE must be 0 or 1"
        exit 2
    fi
    parallelism=$(read_limit ROCQHOPPER_HEAVY_P 4)
    if (( parallelism == 0 )); then
        periwinkle::log::error "ROCQHOPPER_HEAVY_P must be positive"
        exit 2
    fi

    export XDG_RUNTIME_DIR="${XDG_RUNTIME_DIR:-/run/user/$UID}"
    acquire_lock "$wait_for_host"
    if [[ "$force" == 0 ]]; then
        wait_for_capacity "$wait_for_host"
    fi

    export ROCQHOPPER_HEAVY_HELD=1
    export ROCQHOPPER_JOBS="${ROCQHOPPER_JOBS:-4}"
    export ROCQHOPPER_TEST_PROVERS="${ROCQHOPPER_TEST_PROVERS:-1}"
    export ROCQHOPPER_BUILD_JOBS="$parallelism"
    export GOFLAGS="${GOFLAGS:+$GOFLAGS }-p=$parallelism"

    SCOPE_UNIT="periwinkle-rh-$lane-$$.scope"
    trap 'finish "$?"' EXIT
    trap 'interrupt 129' HUP
    trap 'interrupt 130' INT
    trap 'interrupt 143' TERM

    # Only the supervisor holds the lock. The command keeps the caller's input.
    # Run in background.slice so MemoryHigh reclaim pressure cannot propagate into
    # app.slice and trigger systemd-oomd against interactive terminals or editors.
    systemd-run --user --scope --quiet --collect \
        --slice="${ROCQHOPPER_HEAVY_SLICE:-background.slice}" \
        --unit="$SCOPE_UNIT" \
        -p MemoryMax="${ROCQHOPPER_HEAVY_MAX:-12G}" \
        -p MemoryHigh="${ROCQHOPPER_HEAVY_HIGH:-10G}" \
        -p MemorySwapMax=0 -p OOMPolicy=kill -p CPUWeight=20 \
        nice -n 15 ionice -c3 "$@" 9>&- <&0 &
    LAUNCHER_PID=$!
    wait "$LAUNCHER_PID"
}

main "$@"
