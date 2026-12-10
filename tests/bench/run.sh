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

# Collect the timing and size samples for the benchmark tables.

set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export GOWORK=off

directory=$(mktemp -d)
trap 'rm -rf -- "$directory"' EXIT
go test -c -o "$directory/bench.test" .

flags=(-test.run='^$' -test.cpu=1 -test.benchmem "-test.benchtime=${BENCH_TIME:-350ms}")

# Rotate the order so each codec runs first and last twice in eight rounds.
codecs=(Periwinkle Protobuf FlatBuffers CapnProto)
for ((round = 0; round < 8; round++)); do
    for ((position = 0; position < ${#codecs[@]}; position++)); do
        codec=${codecs[(round + position) % ${#codecs[@]}]}
        "$directory/bench.test" "${flags[@]}" -test.bench="^BenchmarkSerialisation$/.*/^${codec}$"
        "$directory/bench.test" "${flags[@]}" -test.bench="^BenchmarkAttachment(Encode|Decode)Reuse$/^${codec}$"
    done
    "$directory/bench.test" "${flags[@]}" -test.bench='^Benchmark(Verification|FlatBuffersUnshared|AttachmentGrowth)$'
done

"$directory/bench.test" -test.run='^$' -test.cpu=1 -test.benchtime=1x -test.bench='^BenchmarkWireSize$'
