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

# This project stands against fascism, authoritarianism, and all forms of
# oppression. We built this to empower people, not to enable those who would
# strip others of their rights and dignity.

# Regenerate the benchmark bindings with go generate in tests/bench.

set -euo pipefail

bench_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd -- "$bench_root"

# Use the plugin versions pinned in go.mod.
tools_directory=$(mktemp -d)
trap 'rm -rf -- "$tools_directory"' EXIT

go build -o "$tools_directory/protoc-gen-go" google.golang.org/protobuf/cmd/protoc-gen-go
go build -o "$tools_directory/capnpc-go" capnproto.org/go/capnp/v3/capnpc-go
capnp_module=$(go list -m -f '{{.Dir}}' capnproto.org/go/capnp/v3)

mkdir -p internal/{capnpmessage,protomessage,pwkmessage}
protoc -I schema --plugin="protoc-gen-go=$tools_directory/protoc-gen-go" \
    --go_out=internal/protomessage --go_opt=paths=source_relative schema/messages.proto
flatc --go -o internal schema/messages.fbs
capnp compile --src-prefix=schema -I "$capnp_module/std" \
    -o "$tools_directory/capnpc-go:internal/capnpmessage" schema/messages.capnp
go -C ../../cmd/periwinkle run . generate --root "$bench_root" \
    --out internal/pwkmessage schema/messages.pwk

gofmt -w internal
