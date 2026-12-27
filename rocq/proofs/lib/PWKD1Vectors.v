(*
  Copyright 2026 PolitePixels Limited

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at

      http://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.

  This project stands against fascism, authoritarianism, and all forms of
  oppression. We built this to empower people, not to enable those who would
  strip others of their rights and dignity.
*)

From Stdlib Require Import ZArith List.
From Proofs.lib Require Import PWKD1.
Import ListNotations.
Open Scope Z_scope.

(**
  [charge_order_node] is the canonical AST for [charge-order-worked-example] from
  [internal/codegen/testdata/digest/vectors.json].
*)
Definition charge_order_node : Node :=
  NRecord [
    (0, NString [65; 49]);
    (2, NRecord [
      (0, NNint 4);
      (1, NUint 1)
    ]);
    (3, NTagged 1 NUnit);
    (5, NMap [
      ([97], NString [49]);
      ([98], NString [50])
    ]);
    (8, NString [])
  ].

(**
  [charge_order_expected_bytes] is the exact hex vector
  [0f050009024131020f0200050401040103100101050c0201610901310162090132080900].
*)
Definition charge_order_expected_bytes : list Z :=
  [15; 5; 0; 9; 2; 65; 49; 2; 15; 2; 0; 5; 4; 1; 4; 1; 3; 16; 1; 1;
   5; 12; 2; 1; 97; 9; 1; 49; 1; 98; 9; 1; 50; 8; 9; 0].

(**
  [charge_order_worked_example_node] proves [PWKD1.encode_node] matches the
  worked-example node vector byte for byte.
*)
Theorem charge_order_worked_example_node :
  encode_node charge_order_node = charge_order_expected_bytes.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [charge_order_worked_example_root] proves empty-domain root framing matches
  [root_prefix_zero_domain ++ charge_order_expected_bytes].
*)
Theorem charge_order_worked_example_root :
  root_input [] (encode_node charge_order_node) =
  root_prefix_zero_domain ++ charge_order_expected_bytes.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kitchen_minimal_node] is the canonical AST for [kitchen-minimal] from
  [internal/codegen/testdata/digest/vectors.json].
*)
Definition kitchen_minimal_node : Node :=
  NRecord [
    (42, NTagged 1 NUnit);
    (44, NRecord [])
  ].

(**
  [kitchen_minimal_expected_bytes] is the exact hex vector [0f022a1001012c0f00].
*)
Definition kitchen_minimal_expected_bytes : list Z :=
  [15; 2; 42; 16; 1; 1; 44; 15; 0].

(**
  [kitchen_minimal_vector_node] proves [PWKD1.encode_node] matches the [kitchen-minimal]
  vector byte for byte.
*)
Theorem kitchen_minimal_vector_node :
  encode_node kitchen_minimal_node = kitchen_minimal_expected_bytes.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kitchen_minimal_vector_root] proves empty-domain root framing for [kitchen-minimal].
*)
Theorem kitchen_minimal_vector_root :
  root_input [] (encode_node kitchen_minimal_node) =
  root_prefix_zero_domain ++ kitchen_minimal_expected_bytes.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kitchen_link1_node] is the linked record [{0: 7}] referenced twice in field 48 of
  [kitchen-every-kind].
*)
Definition kitchen_link1_node : Node :=
  NRecord [(0, NUint 7)].

(**
  [kitchen_link1_digest] is [SHA-256("PWKD\x01L" || encode_node kitchen_link1_node)].
*)
Definition kitchen_link1_digest : list Z :=
  [110; 40; 105; 123; 139; 101; 173; 23; 152; 120; 25; 248; 88; 174; 9; 105;
   52; 178; 109; 22; 226; 247; 78; 67; 215; 255; 221; 204; 5; 218; 174; 132].

(**
  [kitchen_link2_node] is the linked record [{0: "t"}] referenced in field 49 of
  [kitchen-every-kind].
*)
Definition kitchen_link2_node : Node :=
  NRecord [(0, NString [116])].

(**
  [kitchen_link2_digest] is [SHA-256("PWKD\x01L" || encode_node kitchen_link2_node)].
*)
Definition kitchen_link2_digest : list Z :=
  [65; 151; 82; 237; 251; 250; 20; 140; 106; 151; 118; 144; 143; 172; 165; 233;
   97; 58; 193; 69; 188; 241; 141; 180; 109; 198; 250; 101; 178; 190; 24; 243].

(**
  [kitchen_link1_input_vector] verifies the exact link-prefixed SHA-256 input for
  [kitchen_link1_node].
*)
Theorem kitchen_link1_input_vector :
  link_input (encode_node kitchen_link1_node) =
  [80; 87; 75; 68; 1; 76; 15; 1; 0; 4; 7].
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kitchen_link2_input_vector] verifies the exact link-prefixed SHA-256 input for
  [kitchen_link2_node].
*)
Theorem kitchen_link2_input_vector :
  link_input (encode_node kitchen_link2_node) =
  [80; 87; 75; 68; 1; 76; 15; 1; 0; 9; 1; 116].
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kitchen_domain] is the ASCII domain ["periwinkle.vectors"].
*)
Definition kitchen_domain : list Z :=
  [112; 101; 114; 105; 119; 105; 110; 107; 108; 101; 46; 118; 101; 99; 116; 111;
   114; 115].

(**
  [kitchen_every_kind_node] is the canonical AST for [kitchen-every-kind] covering all
  15 PWKD1 wire kinds, canonical floats, negative zero, NaN, UTF-8, maps, nested
  records, tagged unions, and memoised links.
*)
Definition kitchen_every_kind_node : Node :=
  NRecord [
    (0, NBool true);
    (1, NBool false);
    (2, NNint 127);
    (4, NUint 0);
    (6, NFloat canonical_nan_bits);
    (7, NRaw32 2147483648);
    (8, NRaw64 4607182418800017408);
    (9, NString [195; 169]);
    (11, NString []);
    (12, NUint 0);
    (13, NNint 0);
    (15, NBytes [0; 0; 0]);
    (16, NNint 0);
    (17, NUint 1);
    (18, NRecord [
      (0, NUint 1);
      (2, NRecord [
        (0, NNint 0);
        (1, NList [NFloat 0; NFloat 4609434218613702656])
      ]);
      (4, NNint 0)
    ]);
    (20, NBytes [1; 2; 3; 4]);
    (21, NList [NFloat 0; NFloat 0; NFloat 4612811918334230528]);
    (22, NList [NRaw64 9223372036854775808; NRaw64 0]);
    (24, NList [NUint 3; NNint 3]);
    (31, NList [
      NRecord [(0, NString [97]); (1, NUint 1)];
      NRecord [(0, NString [98]); (1, NUint 2)]
    ]);
    (32, NList [
      NRecord [(0, NNint 0)];
      NRecord [(0, NUint 5); (1, NString [120])]
    ]);
    (33, NMap [
      ([97], NString [49]);
      ([98], NString [50])
    ]);
    (37, NMap [
      ([99], NTagged 4 (NString [104; 105]))
    ]);
    (39, NMap [
      ([106], NUint 7);
      ([107], NUnit)
    ]);
    (42, NTagged 8 (NNint 1));
    (44, NRecord [(0, NString [110])]);
    (46, NRecord [
      (0, NUint 1);
      (2, NRecord [(0, NUint 2)])
    ]);
    (48, NList [NLink kitchen_link1_digest; NLink kitchen_link1_digest]);
    (49, NList [NLink kitchen_link2_digest]);
    (51, NString [110; 101; 119])
  ].

(**
  [kitchen_every_kind_expected_bytes] is the exact 372-byte vector from
  [internal/codegen/testdata/digest/vectors.json].
*)
Definition kitchen_every_kind_expected_bytes : list Z :=
  [15; 30; 0; 3; 1; 2; 2; 5; 127; 4; 4; 0; 6; 6; 127; 248; 0; 0; 0; 0;
   0; 0; 7; 7; 128; 0; 0; 0; 8; 8; 63; 240; 0; 0; 0; 0; 0; 0; 9; 9;
   2; 195; 169; 11; 9; 0; 12; 4; 0; 13; 5; 0; 15; 10; 3; 0; 0; 0; 16; 5;
   0; 17; 4; 1; 18; 15; 3; 0; 4; 1; 2; 15; 2; 0; 5; 0; 1; 11; 2; 6;
   0; 0; 0; 0; 0; 0; 0; 0; 6; 63; 248; 0; 0; 0; 0; 0; 0; 4; 5; 0;
   20; 10; 4; 1; 2; 3; 4; 21; 11; 3; 6; 0; 0; 0; 0; 0; 0; 0; 0; 6;
   0; 0; 0; 0; 0; 0; 0; 0; 6; 64; 4; 0; 0; 0; 0; 0; 0; 22; 11; 2;
   8; 128; 0; 0; 0; 0; 0; 0; 0; 8; 0; 0; 0; 0; 0; 0; 0; 0; 24; 11;
   2; 4; 3; 5; 3; 31; 11; 2; 15; 2; 0; 9; 1; 97; 1; 4; 1; 15; 2; 0;
   9; 1; 98; 1; 4; 2; 32; 11; 2; 15; 1; 0; 5; 0; 15; 2; 0; 4; 5; 1;
   9; 1; 120; 33; 12; 2; 1; 97; 9; 1; 49; 1; 98; 9; 1; 50; 37; 12; 1; 1;
   99; 16; 4; 9; 2; 104; 105; 39; 12; 2; 1; 106; 4; 7; 1; 107; 1; 42; 16; 8;
   5; 1; 44; 15; 1; 0; 9; 1; 110; 46; 15; 2; 0; 4; 1; 2; 15; 1; 0; 4;
   2; 48; 11; 2; 14; 110; 40; 105; 123; 139; 101; 173; 23; 152; 120; 25; 248; 88; 174; 9;
   105; 52; 178; 109; 22; 226; 247; 78; 67; 215; 255; 221; 204; 5; 218; 174; 132; 14; 110; 40;
   105; 123; 139; 101; 173; 23; 152; 120; 25; 248; 88; 174; 9; 105; 52; 178; 109; 22; 226; 247;
   78; 67; 215; 255; 221; 204; 5; 218; 174; 132; 49; 11; 1; 14; 65; 151; 82; 237; 251; 250;
   20; 140; 106; 151; 118; 144; 143; 172; 165; 233; 97; 58; 193; 69; 188; 241; 141; 180; 109; 198;
   250; 101; 178; 190; 24; 243; 51; 9; 3; 110; 101; 119].

(**
  [kitchen_every_kind_vector_node] proves [PWKD1.encode_node] matches the 372-byte
  [kitchen-every-kind] vector byte for byte.
*)
Theorem kitchen_every_kind_vector_node :
  encode_node kitchen_every_kind_node = kitchen_every_kind_expected_bytes.
Proof.
  vm_compute.
  reflexivity.
Qed.

(**
  [kitchen_every_kind_vector_root] proves domain-separated root framing for
  [kitchen-every-kind] under ["periwinkle.vectors"] yields the exact 397-byte SHA-256
  input stream.
*)
Theorem kitchen_every_kind_vector_root :
  root_input kitchen_domain (encode_node kitchen_every_kind_node) =
  root_prefix ++ [18] ++ kitchen_domain ++ kitchen_every_kind_expected_bytes /\
  length (root_input kitchen_domain (encode_node kitchen_every_kind_node)) = 397%nat.
Proof.
  split; vm_compute; reflexivity.
Qed.

(**
  [uvarint_boundary_vectors] checks minimal LEB128 encoding at 1-byte, 2-byte, 3-byte,
  5-byte ([MaxUint32]), and 10-byte ([MaxUint64]) boundaries.
*)
Theorem uvarint_boundary_vectors :
  uvarint 0 = [0] /\
  uvarint 127 = [127] /\
  uvarint 128 = [128; 1] /\
  uvarint 16383 = [255; 127] /\
  uvarint 16384 = [128; 128; 1] /\
  uvarint 4294967295 = [255; 255; 255; 255; 15] /\
  uvarint 18446744073709551615 =
    [255; 255; 255; 255; 255; 255; 255; 255; 255; 1].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(**
  [time_node_vectors] verifies exact 13-byte [KindTime] ([0x11]) big-endian encodings
  for positive, zero, and two's-complement negative timestamps and zone offsets.
*)
Theorem time_node_vectors :
  encode_node (NTime 0 0) =
    [17; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0] /\
  encode_node (NTime 72623859790382856 3600) =
    [17; 1; 2; 3; 4; 5; 6; 7; 8; 0; 0; 14; 16] /\
  encode_node (NTime 18446744073709551615 4294966784) =
    [17; 255; 255; 255; 255; 255; 255; 255; 255; 255; 255; 254; 0].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
