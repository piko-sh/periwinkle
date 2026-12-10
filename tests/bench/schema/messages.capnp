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

@0xd99525e5c8812b37;

using Go = import "/go.capnp";
$Go.package("capnpmessage");
$Go.import("piko.sh/periwinkle/tests/bench/internal/capnpmessage");

struct Reading {
  id        @0 :UInt64;
  timestamp @1 :UInt64;
  value     @2 :Float64;
  sensor    @3 :UInt32;
  active    @4 :Bool;
}

struct Event {
  service       @0 :Text;
  operation     @1 :Text;
  latencyMicros @2 :UInt64;
  status        @3 :UInt32;
}

struct EventBatch {
  id     @0 :UInt64;
  events @1 :List(Event);
}

struct Attachment {
  id          @0 :UInt64;
  contentType @1 :Text;
  data        @2 :Data;
}
