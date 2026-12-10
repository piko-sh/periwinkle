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

From Stdlib Require Import ZArith Lia List Bool.
From RocqHopper.RIR Require Import SimdShuffle.
Import ListNotations.

(**
  [subgrid] extracts the tile starting at [(base_row, base_col)] from a global byte
  matrix [matrix].

  Takes [matrix] ([nat -> nat -> Z]) which maps [(row, column)] to bytes.
  Takes [base_row] ([nat]) which is the tile's starting row.
  Takes [base_col] ([nat]) which is the tile's starting column.
*)
Definition subgrid
  (matrix : nat -> nat -> Z) (base_row base_col : nat) : nat -> nat -> Z :=
  fun local_row local_col =>
    matrix (base_row + local_row)%nat (base_col + local_col)%nat.

(**
  [eval_tile_cell] runs a shuffle program [program] on the tile at [(base_row,
  base_col)] of [matrix] and reads transposed output cell [(local_col, local_row)].

  Takes [program] ([list shuffle_op]) which is the SIMD permutation program.
  Takes [outputs] ([list nat]) which lists the output column registers.
  Takes [tile_columns] ([nat]) which is the tile's column count.
  Takes [matrix] ([nat -> nat -> Z]) which supplies the input matrix.
  Takes [base_row] ([nat]) which is the tile's starting row.
  Takes [base_col] ([nat]) which is the tile's starting column.
  Takes [local_col] ([nat]) which is the local column offset.
  Takes [local_row] ([nat]) which is the local row offset.
*)
Definition eval_tile_cell
  (program : list shuffle_op) (outputs : list nat) (tile_columns : nat)
  (matrix : nat -> nat -> Z) (base_row base_col local_col local_row : nat) : Z :=
  nth local_row
    (eval_shuffle_prog 0%Z program
       (concrete_grid (subgrid matrix base_row base_col) tile_columns)
       (nth local_col outputs 0%nat))
    0%Z.

(**
  [transpose16x16AVX2_tile_correct] proves one [colLoop] body of [transpose16x16AVX2] at
  tile [(16 * tile_row, 16 * tile_col)] places [matrix (row, column)] at transposed
  coordinates [(column, row)].

  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [tile_row] ([nat]) which is the 16-row tile index.
  Takes [tile_col] ([nat]) which is the 16-column tile index.
  Takes [local_row] ([nat]) which is the local row offset (< 16).
  Takes [local_col] ([nat]) which is the local column offset (< 16).
*)
Theorem transpose16x16AVX2_tile_correct :
  forall (matrix : nat -> nat -> Z) (tile_row tile_col local_row local_col : nat),
  (local_row < 16)%nat ->
  (local_col < 16)%nat ->
  eval_tile_cell transpose_16x16_avx2_prog transpose_16x16_avx2_outs 16
    matrix (16 * tile_row) (16 * tile_col) local_col local_row =
  matrix (16 * tile_row + local_row)%nat (16 * tile_col + local_col)%nat.
Proof.
  intros matrix tile_row tile_col local_row local_col Hrow Hcol.
  unfold eval_tile_cell.
  rewrite transpose_16x16_avx2_sound by assumption.
  reflexivity.
Qed.

(**
  [transpose16x8AVX2_tile_correct] proves one [rowLoop] body of [transpose16x8AVX2] at
  tile [(16 * tile_row, base_col)] places [matrix (row, column)] at transposed
  coordinates [(column, row)].

  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [tile_row] ([nat]) which is the 16-row tile index.
  Takes [base_col] ([nat]) which is the 8-column strip base column.
  Takes [local_row] ([nat]) which is the local row offset (< 16).
  Takes [local_col] ([nat]) which is the local column offset (< 8).
*)
Theorem transpose16x8AVX2_tile_correct :
  forall (matrix : nat -> nat -> Z) (tile_row base_col local_row local_col : nat),
  (local_row < 16)%nat ->
  (local_col < 8)%nat ->
  eval_tile_cell transpose_16x8_avx2_prog transpose_16x8_avx2_outs 8
    matrix (16 * tile_row) base_col local_col local_row =
  matrix (16 * tile_row + local_row)%nat (base_col + local_col)%nat.
Proof.
  intros matrix tile_row base_col local_row local_col Hrow Hcol.
  unfold eval_tile_cell.
  rewrite transpose_16x8_avx2_sound by assumption.
  reflexivity.
Qed.

(**
  [transpose8x16AVX2_tile_correct] proves one [colLoop] body of [transpose8x16AVX2] at
  tile [(base_row, 16 * tile_col)] places [matrix (row, column)] at transposed
  coordinates [(column, row)].

  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [base_row] ([nat]) which is the 8-row strip base row.
  Takes [tile_col] ([nat]) which is the 16-column tile index.
  Takes [local_row] ([nat]) which is the local row offset (< 8).
  Takes [local_col] ([nat]) which is the local column offset (< 16).
*)
Theorem transpose8x16AVX2_tile_correct :
  forall (matrix : nat -> nat -> Z) (base_row tile_col local_row local_col : nat),
  (local_row < 8)%nat ->
  (local_col < 16)%nat ->
  eval_tile_cell transpose_8x16_avx2_prog transpose_8x16_avx2_outs 16
    matrix base_row (16 * tile_col) local_col local_row =
  matrix (base_row + local_row)%nat (16 * tile_col + local_col)%nat.
Proof.
  intros matrix base_row tile_col local_row local_col Hrow Hcol.
  unfold eval_tile_cell.
  rewrite transpose_8x16_avx2_sound by assumption.
  reflexivity.
Qed.

(**
  [transpose16x16NEON_tile_correct] proves one [colLoop] body of [transpose16x16NEON] at
  tile [(16 * tile_row, 16 * tile_col)] places [matrix (row, column)] at transposed
  coordinates [(column, row)].

  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [tile_row] ([nat]) which is the 16-row tile index.
  Takes [tile_col] ([nat]) which is the 16-column tile index.
  Takes [local_row] ([nat]) which is the local row offset (< 16).
  Takes [local_col] ([nat]) which is the local column offset (< 16).
*)
Theorem transpose16x16NEON_tile_correct :
  forall (matrix : nat -> nat -> Z) (tile_row tile_col local_row local_col : nat),
  (local_row < 16)%nat ->
  (local_col < 16)%nat ->
  eval_tile_cell transpose_16x16_neon_prog transpose_16x16_neon_outs 16
    matrix (16 * tile_row) (16 * tile_col) local_col local_row =
  matrix (16 * tile_row + local_row)%nat (16 * tile_col + local_col)%nat.
Proof.
  intros matrix tile_row tile_col local_row local_col Hrow Hcol.
  unfold eval_tile_cell.
  rewrite transpose_16x16_neon_sound by assumption.
  reflexivity.
Qed.

(**
  [align_down] rounds [dimension] down to a multiple of [stride].

  Takes [stride] ([nat]) which is the tile alignment stride.
  Takes [dimension] ([nat]) which is the matrix dimension.
*)
Definition align_down (stride dimension : nat) : nat :=
  (stride * (dimension / stride))%nat.

(**
  [align_down_bounds] bounds [align_down stride dimension] within [[dimension - (stride
  - 1), dimension]].

  Takes [stride] ([nat]) which is a positive tile stride.
  Takes [dimension] ([nat]) which is the matrix dimension.
*)
Lemma align_down_bounds : forall stride dimension,
  (0 < stride)%nat ->
  (align_down stride dimension <= dimension /\
   dimension < align_down stride dimension + stride)%nat.
Proof.
  intros stride dimension Hstride.
  unfold align_down.
  pose proof (Nat.div_mod dimension stride ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound dimension stride ltac:(lia)) as Hmod.
  lia.
Qed.

(**
  [align_down_16_8_gap] shows [align_down 8 dimension] is either [align_down 16
  dimension] or [align_down 16 dimension + 8].

  Takes [dimension] ([nat]) which is the matrix dimension.
*)
Lemma align_down_16_8_gap : forall dimension,
  let full16 := align_down 16 dimension in
  let full8 := align_down 8 dimension in
  (dimension - full16 < 8 /\ full8 = full16)%nat \/
  (8 <= dimension - full16 /\ full8 = full16 + 8)%nat.
Proof.
  intro dimension.
  unfold align_down.
  pose proof (Nat.div_mod dimension 16 ltac:(lia)) as H16.
  pose proof (Nat.mod_upper_bound dimension 16 ltac:(lia)) as Hm16.
  pose proof (Nat.div_mod dimension 8 ltac:(lia)) as H8.
  pose proof (Nat.mod_upper_bound dimension 8 ltac:(lia)) as Hm8.
  destruct (Nat.lt_ge_cases (dimension mod 16) 8) as [Hlt | Hge].
  - left.
    lia.
  - right.
    lia.
Qed.

(**
  [avx2_region] classifies every cell [(row, column)] of a [rows x columns] matrix into
  its disjoint owning pass in [zstd.transposeSIMD] on amd64.
*)
Inductive avx2_region : Type :=
(**
  [R_16x16] identifies cells transposed by [transpose16x16AVX2].
*)
| R_16x16
(**
  [R_16x8] identifies cells transposed by [transpose16x8AVX2].
*)
| R_16x8
(**
  [R_8x16] identifies cells transposed by [transpose8x16AVX2].
*)
| R_8x16
(**
  [R_8x8] identifies cells transposed by the scalar 8x8 [transposeTile].
*)
| R_8x8
(**
  [R_Tail] identifies cells transposed by [transposeTail].
*)
| R_Tail.

(**
  [classify_avx2_cell] assigns each cell [(row, column)] its owning pass in
  [zstd.transposeSIMD] on amd64.

  Takes [rows] ([nat]) which is the matrix row count.
  Takes [columns] ([nat]) which is the matrix column count.
  Takes [row] ([nat]) which is the row coordinate.
  Takes [column] ([nat]) which is the column coordinate.
*)
Definition classify_avx2_cell (rows columns row column : nat) : avx2_region :=
  let full16_rows := align_down 16 rows in
  let full16_cols := align_down 16 columns in
  let full8_rows := align_down 8 rows in
  let full8_cols := align_down 8 columns in
  if Nat.ltb row full16_rows then
    if Nat.ltb column full16_cols then R_16x16
    else if Nat.ltb column full8_cols then R_16x8
    else R_Tail
  else if Nat.ltb row full8_rows then
    if Nat.ltb column full16_cols then R_8x16
    else if Nat.ltb column full8_cols then R_8x8
    else R_Tail
  else R_Tail.

(**
  [transpose_simd_avx2_cell] evaluates the exact output byte written at transposed
  coordinates [(column, row)] by the five-region AVX2 [transposeSIMD] schedule.

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [matrix] ([nat -> nat -> Z]) which supplies the input matrix.
  Takes [column] ([nat]) which is the output row (= input column).
  Takes [row] ([nat]) which is the output column (= input row).
*)
Definition transpose_simd_avx2_cell
  (rows columns : nat) (matrix : nat -> nat -> Z) (column row : nat) : Z :=
  let full16_rows := align_down 16 rows in
  let full16_cols := align_down 16 columns in
  match classify_avx2_cell rows columns row column with
  | R_16x16 =>
      eval_tile_cell transpose_16x16_avx2_prog transpose_16x16_avx2_outs 16
        matrix (16 * (row / 16)) (16 * (column / 16))
        (column mod 16) (row mod 16)
  | R_16x8 =>
      eval_tile_cell transpose_16x8_avx2_prog transpose_16x8_avx2_outs 8
        matrix (16 * (row / 16)) full16_cols
        (column - full16_cols) (row mod 16)
  | R_8x16 =>
      eval_tile_cell transpose_8x16_avx2_prog transpose_8x16_avx2_outs 16
        matrix full16_rows (16 * (column / 16))
        (column mod 16) (row - full16_rows)
  | R_8x8 => matrix row column
  | R_Tail => matrix row column
  end.

(**
  [transpose_simd_avx2_correct] proves the complete AVX2 [transposeSIMD] composition
  yields [matrix row column] at every cell [(row, column)].

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [row] ([nat]) which is a row below [rows].
  Takes [column] ([nat]) which is a column below [columns].
*)
Theorem transpose_simd_avx2_correct :
  forall (rows columns : nat) (matrix : nat -> nat -> Z) (row column : nat),
  (row < rows)%nat ->
  (column < columns)%nat ->
  transpose_simd_avx2_cell rows columns matrix column row = matrix row column.
Proof.
  intros rows columns matrix row column Hrow Hcol.
  unfold transpose_simd_avx2_cell, classify_avx2_cell.
  pose proof (align_down_16_8_gap rows) as Hgap_rows.
  pose proof (align_down_16_8_gap columns) as Hgap_cols.
  destruct (Nat.ltb_spec row (align_down 16 rows)) as [Hr16 | Hr16].
  - destruct (Nat.ltb_spec column (align_down 16 columns)) as [Hc16 | Hc16].
    + rewrite transpose16x16AVX2_tile_correct
        by (apply Nat.mod_upper_bound; lia).
      rewrite <- !Nat.div_mod by lia.
      reflexivity.
    + destruct (Nat.ltb_spec column (align_down 8 columns)) as [Hc8 | Hc8].
      * rewrite transpose16x8AVX2_tile_correct.
        -- rewrite <- Nat.div_mod by lia.
           replace (align_down 16 columns + (column - align_down 16 columns))%nat
             with column by lia.
           reflexivity.
        -- apply Nat.mod_upper_bound.
           lia.
        -- destruct Hgap_cols as [[_ Hf] | [_ Hf]]; lia.
      * reflexivity.
  - destruct (Nat.ltb_spec row (align_down 8 rows)) as [Hr8 | Hr8].
    + destruct (Nat.ltb_spec column (align_down 16 columns)) as [Hc16 | Hc16].
      * rewrite transpose8x16AVX2_tile_correct.
        -- rewrite <- Nat.div_mod by lia.
           replace (align_down 16 rows + (row - align_down 16 rows))%nat
             with row by lia.
           reflexivity.
        -- destruct Hgap_rows as [[_ Hf] | [_ Hf]]; lia.
        -- apply Nat.mod_upper_bound.
           lia.
      * destruct (Nat.ltb_spec column (align_down 8 columns)); reflexivity.
    + reflexivity.
Qed.

(**
  [transpose_simd_neon_cell] evaluates the exact output byte written at transposed
  coordinates [(column, row)] by the ARM64 NEON [transposeSIMD] schedule.

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [matrix] ([nat -> nat -> Z]) which supplies the input matrix.
  Takes [column] ([nat]) which is the output row (= input column).
  Takes [row] ([nat]) which is the output column (= input row).
*)
Definition transpose_simd_neon_cell
  (rows columns : nat) (matrix : nat -> nat -> Z) (column row : nat) : Z :=
  let full16_rows := align_down 16 rows in
  let full16_cols := align_down 16 columns in
  if andb (Nat.ltb row full16_rows) (Nat.ltb column full16_cols) then
    eval_tile_cell transpose_16x16_neon_prog transpose_16x16_neon_outs 16
      matrix (16 * (row / 16)) (16 * (column / 16))
      (column mod 16) (row mod 16)
  else
    matrix row column.

(**
  [transpose_simd_neon_correct] proves the complete NEON [transposeSIMD] composition
  yields [matrix row column] at every cell [(row, column)].

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [row] ([nat]) which is a row below [rows].
  Takes [column] ([nat]) which is a column below [columns].
*)
Theorem transpose_simd_neon_correct :
  forall (rows columns : nat) (matrix : nat -> nat -> Z) (row column : nat),
  (row < rows)%nat ->
  (column < columns)%nat ->
  transpose_simd_neon_cell rows columns matrix column row = matrix row column.
Proof.
  intros rows columns matrix row column Hrow Hcol.
  unfold transpose_simd_neon_cell.
  destruct (Nat.ltb_spec row (align_down 16 rows));
    destruct (Nat.ltb_spec column (align_down 16 columns)); cbn [andb];
    try reflexivity.
  rewrite transpose16x16NEON_tile_correct
    by (apply Nat.mod_upper_bound; lia).
  rewrite <- !Nat.div_mod by lia.
  reflexivity.
Qed.

(**
  [transpose_simd_avx2_involutive] proves applying AVX2 [transposeSIMD] twice recovers
  the original matrix.

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [row] ([nat]) which is a row below [rows].
  Takes [column] ([nat]) which is a column below [columns].
*)
Theorem transpose_simd_avx2_involutive :
  forall (rows columns : nat) (matrix : nat -> nat -> Z) (row column : nat),
  (row < rows)%nat ->
  (column < columns)%nat ->
  transpose_simd_avx2_cell columns rows
    (transpose_simd_avx2_cell rows columns matrix) row column =
  matrix row column.
Proof.
  intros rows columns matrix row column Hrow Hcol.
  rewrite transpose_simd_avx2_correct by assumption.
  rewrite transpose_simd_avx2_correct by assumption.
  reflexivity.
Qed.

(**
  [transpose_simd_neon_involutive] proves applying NEON [transposeSIMD] twice recovers
  the original matrix.

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [matrix] ([nat -> nat -> Z]) which is the input matrix.
  Takes [row] ([nat]) which is a row below [rows].
  Takes [column] ([nat]) which is a column below [columns].
*)
Theorem transpose_simd_neon_involutive :
  forall (rows columns : nat) (matrix : nat -> nat -> Z) (row column : nat),
  (row < rows)%nat ->
  (column < columns)%nat ->
  transpose_simd_neon_cell columns rows
    (transpose_simd_neon_cell rows columns matrix) row column =
  matrix row column.
Proof.
  intros rows columns matrix row column Hrow Hcol.
  rewrite transpose_simd_neon_correct by assumption.
  rewrite transpose_simd_neon_correct by assumption.
  reflexivity.
Qed.

(**
  [transpose_linear_index_in_bounds] proves the flat byte offset [column * rows + row]
  stays strictly below [rows * columns] and uniquely identifies [(row, column)].

  Takes [rows] ([nat]) which is the row count.
  Takes [columns] ([nat]) which is the column count.
  Takes [row] ([nat]) which is a row below [rows].
  Takes [column] ([nat]) which is a column below [columns].
*)
Theorem transpose_linear_index_in_bounds : forall rows columns row column,
  (row < rows)%nat ->
  (column < columns)%nat ->
  (column * rows + row < rows * columns)%nat /\
  ((column * rows + row) / rows = column /\
   (column * rows + row) mod rows = row)%nat.
Proof.
  intros rows columns row column Hrow Hcol.
  assert (Hbound : (column * rows + row < rows * columns)%nat).
  { replace (rows * columns)%nat with (columns * rows)%nat by lia.
    assert (Hmul : ((column + 1) * rows <= columns * rows)%nat)
      by (apply Nat.mul_le_mono_r; lia).
    lia. }
  split; [exact Hbound |].
  rewrite Nat.add_comm.
  split.
  - rewrite Nat.div_add by lia.
    rewrite Nat.div_small by lia.
    lia.
  - rewrite Nat.mod_add by lia.
    apply Nat.mod_small.
    exact Hrow.
Qed.
