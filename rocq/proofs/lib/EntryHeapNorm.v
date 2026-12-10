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

From Stdlib Require Import ZArith String List Bool Lia.
From RocqHopper.Spec Require Import RSE Tactics.
From RocqHopper.RH Require Import ApiV2Slices.
From Proofs.proofs.lib Require Import EntryHeapAll.
Open Scope Z_scope.

(**
  [land_bound16] bounds [Z.land x 65535] to [0 .. 65535] for any non-negative integer.

  Takes [x] ([Z]) which is a non-negative integer.
*)
Lemma land_bound16 x : 0 <= x -> 0 <= Z.land x 65535 < 65536.
Proof.
  intros Hnonneg.
  change 65535 with (Z.ones 16).
  rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536.
  apply Z.mod_pos_bound.
  lia.
Qed.

(**
  [rh_step_bounds] saturates the proof context with range bounds for byte lookups,
  signed 64-bit elements, little-endian decodes, right shifts, and low-bit masks.
*)
Ltac rh_step_bounds :=
  unfold SliceOps.decode_endian in *;
  cbn [rev] in *;
  repeat match goal with
  | Hints : SliceOps.elems_in 0 256 ?xs |- context [nth ?k ?xs 0] =>
      match goal with
      | _ : 0 <= nth k xs 0 < 256 |- _ => fail 1
      | _ => pose proof (nth_elems_in_256 xs k Hints)
      end
  | Hints : SliceOps.elems_in 0 256 ?xs, _ : context [nth ?k ?xs 0] |- _ =>
      match goal with
      | _ : 0 <= nth k xs 0 < 256 |- _ => fail 1
      | _ => pose proof (nth_elems_in_256 xs k Hints)
      end
  | Hints : SliceOps.ints_ok ?xs |- context [nth ?k ?xs 0] =>
      match goal with
      | _ : - Core.int64_half <= nth k xs 0 < Core.int64_half |- _ => fail 1
      | _ => pose proof (SliceOps.ints_ok_nth xs k Hints)
      end
  | Hints : SliceOps.ints_ok ?xs, _ : context [nth ?k ?xs 0] |- _ =>
      match goal with
      | _ : - Core.int64_half <= nth k xs 0 < Core.int64_half |- _ => fail 1
      | _ => pose proof (SliceOps.ints_ok_nth xs k Hints)
      end
  | _ : context [SliceOps.decode_le SliceOps.EW16 ?bs] |- _ =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW16 bs < 65536 |- _ => fail 1
      | _ => pose proof (decode_le16_bounds bs)
      end
  | _ : context [SliceOps.decode_le SliceOps.EW32 ?bs] |- _ =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW32 bs < 4294967296 |- _ => fail 1
      | _ => pose proof (decode_le32_bounds bs)
      end
  | _ : context [SliceOps.decode_le SliceOps.EW64 ?bs] |- _ =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW64 bs < 18446744073709551616 |- _ => fail 1
      | _ => pose proof (decode_le64_bounds bs)
      end
  | |- context [SliceOps.decode_le SliceOps.EW16 ?bs] =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW16 bs < 65536 |- _ => fail 1
      | _ => pose proof (decode_le16_bounds bs)
      end
  | |- context [SliceOps.decode_le SliceOps.EW32 ?bs] =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW32 bs < 4294967296 |- _ => fail 1
      | _ => pose proof (decode_le32_bounds bs)
      end
  | |- context [SliceOps.decode_le SliceOps.EW64 ?bs] =>
      match goal with
      | _ : 0 <= SliceOps.decode_le SliceOps.EW64 bs < 18446744073709551616 |- _ => fail 1
      | _ => pose proof (decode_le64_bounds bs)
      end
  | _ : context [Z.shiftr ?x 32] |- _ =>
      match goal with
      | _ : 0 <= Z.shiftr x 32 < 4294967296 |- _ => fail 1
      | _ => pose proof (shiftr_bound32 x ltac:(lia))
      end
  | |- context [Z.shiftr ?x 32] =>
      match goal with
      | _ : 0 <= Z.shiftr x 32 < 4294967296 |- _ => fail 1
      | _ => pose proof (shiftr_bound32 x ltac:(lia))
      end
  | _ : context [Z.shiftr ?x 16] |- _ =>
      match goal with
      | _ : 0 <= Z.shiftr x 16 < 65536 |- _ => fail 1
      | _ => pose proof (shiftr_bound16 x ltac:(lia))
      end
  | |- context [Z.shiftr ?x 16] =>
      match goal with
      | _ : 0 <= Z.shiftr x 16 < 65536 |- _ => fail 1
      | _ => pose proof (shiftr_bound16 x ltac:(lia))
      end
  | _ : context [Z.land ?x 4294967295] |- _ =>
      match goal with
      | _ : 0 <= Z.land x 4294967295 < 4294967296 |- _ => fail 1
      | _ => pose proof (rh_land_bound32 x 4294967295 ltac:(lia) ltac:(lia))
      end
  | |- context [Z.land ?x 4294967295] =>
      match goal with
      | _ : 0 <= Z.land x 4294967295 < 4294967296 |- _ => fail 1
      | _ => pose proof (rh_land_bound32 x 4294967295 ltac:(lia) ltac:(lia))
      end
  | _ : context [Z.land ?x 65535] |- _ =>
      match goal with
      | _ : 0 <= Z.land x 65535 < 65536 |- _ => fail 1
      | _ => pose proof (land_bound16 x ltac:(lia))
      end
  | |- context [Z.land ?x 65535] =>
      match goal with
      | _ : 0 <= Z.land x 65535 < 65536 |- _ => fail 1
      | _ => pose proof (land_bound16 x ltac:(lia))
      end
  end.

(**
  [rh_norm_goal] eliminates in-range [Words.normalize] and [Core.normalize64] wrappers
  from the current goal after gathering bounds with [rh_step_bounds].
*)
Ltac rh_norm_goal :=
  rh_step_bounds;
  repeat match goal with
  | |- context [Words.normalize Words.Uint64 ?z] =>
      rewrite (rh_normalize_uint64_id z)
        by (unfold Core.int64_half, Words.uint32_modulus, Words.uint64_modulus in *; lia)
  | |- context [Words.normalize Words.Uint32 ?z] =>
      rewrite (rh_normalize_uint32_id z)
        by (unfold Core.int64_half, Words.uint32_modulus, Words.uint64_modulus in *; lia)
  | |- context [Core.normalize64 ?z] =>
      rewrite (Core.normalize64_identity z)
        by (unfold Core.signed64, Core.int64_half, Words.uint32_modulus,
                   Words.uint64_modulus in *; lia)
  end.

(**
  [rh_bool_full] reflects Boolean integer comparisons and connectives in hypotheses and
  the goal into propositional form for [lia].
*)
Ltac rh_bool_full :=
  repeat match goal with
  | H : (_ <=? _)%Z = true       |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false      |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true        |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false       |- _ => apply Z.ltb_ge in H
  | H : (_ =? _)%Z = true        |- _ => apply Z.eqb_eq in H
  | H : (_ =? _)%Z = false       |- _ => apply Z.eqb_neq in H
  | H : (_ && _)%bool = true     |- _ => apply Bool.andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false    |- _ => apply Bool.andb_false_iff in H; destruct H
  | H : (_ || _)%bool = true     |- _ => apply Bool.orb_true_iff in H; destruct H
  | H : (_ || _)%bool = false    |- _ => apply Bool.orb_false_iff in H; destruct H
  | H : negb _ = true            |- _ => apply Bool.negb_true_iff in H
  | H : negb _ = false           |- _ => apply Bool.negb_false_iff in H
  | |- (_ <=? _)%Z = true             => apply Z.leb_le
  | |- (_ <=? _)%Z = false            => apply Z.leb_gt
  | |- (_ <? _)%Z = true              => apply Z.ltb_lt
  | |- (_ <? _)%Z = false             => apply Z.ltb_ge
  | |- (_ =? _)%Z = true              => apply Z.eqb_eq
  | |- (_ =? _)%Z = false             => apply Z.eqb_neq
  | |- (_ && _)%bool = true           => apply Bool.andb_true_iff; split
  | |- (_ || _)%bool = false          => apply Bool.orb_false_iff; split
  | |- negb _ = true                  => apply Bool.negb_true_iff
  | |- negb _ = false                 => apply Bool.negb_false_iff
  end.

(**
  [rh_norm_all] combines [rh_step_bounds] with [rh_word_normalize] across the context.
*)
Ltac rh_norm_all :=
  rh_step_bounds;
  try rh_word_normalize.

(**
  [rh_unfold_sem] unfolds GoSlices and GoEffects specification accessors and rewrites
  known register lookups across hypotheses and the goal.
*)
Ltac rh_unfold_sem :=
  unfold GoSlices.int, GoSlices.bool, GoSlices.result_int, GoSlices.result_bool,
         GoSlices.result_int_at, GoSlices.result_bool_at, GoSlices.result_seq,
         GoSlices.result_seq_at, GoSlices.hseq, GoSlices.vseq, GoSlices.vfield,
         GoEffects.int, GoEffects.bool, GoEffects.result_int, GoEffects.result_bool,
         GoEffects.result_int_at, GoEffects.result_bool_at in *;
  repeat match goal with
  | Hlu : H.lookup ?k ?a = Some ?v |- context [H.lookup ?k ?a] =>
      rewrite Hlu
  | Hlu : H.lookup ?k ?a = Some ?v, Hp : context [H.lookup ?k ?a] |- _ =>
      rewrite Hlu in Hp
  end;
  cbn [GoEffects.int_of GoEffects.bool_of Words.value_integer nth nth_error] in *.
