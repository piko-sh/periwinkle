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
From Proofs.spec Require Import PwkSchema WireFrame.
Import ListNotations.
Open Scope Z_scope.

(**
  [tbl_section_spec] models one element of [pwkSectionSpecs].
*)
Record tbl_section_spec : Type := mk_tbl_section_spec {
  (**
    [ts_id] is the stable wire section identifier.
  *)
  ts_id      : Z;

  (**
    [ts_kind] is the numeric wire section kind code.
  *)
  ts_kind    : Z;

  (**
    [ts_stride] is the primary byte stride of records in the section.
  *)
  ts_stride  : Z;

  (**
    [ts_strides] lists all evolution epoch strides accepted for the section.
  *)
  ts_strides : list Z
}.

(**
  [tbl_dag_union_arm] models one element of [wire.DAGUnionArm].
*)
Record tbl_dag_union_arm : Type := mk_tbl_dag_union_arm {
  (**
    [dua_target_vertex] is the target DAG vertex table index, or [-1] if intermediate.
  *)
  dua_target_vertex : Z;

  (**
    [dua_target_node] is the target intermediate node table index, or [-1] if vertex.
  *)
  dua_target_node   : Z;

  (**
    [dua_tag] is the union discriminant tag that selects this arm.
  *)
  dua_tag           : Z
}.

(**
  [tbl_dag_edge] models one element of [wire.DAGEdgeSpec].
*)
Record tbl_dag_edge : Type := mk_tbl_dag_edge {
  (**
    [de_field_offset] is the byte offset of the reference or union field in its record.
  *)
  de_field_offset  : Z;

  (**
    [de_min_stride] is the minimum record stride required for the field to be present.
  *)
  de_min_stride    : Z;

  (**
    [de_target_slot] is the directory slot of the referenced target section.
  *)
  de_target_slot   : Z;

  (**
    [de_arm_start] is the starting index into [ds_union_arms] or [tr_union_arms].
  *)
  de_arm_start     : Z;

  (**
    [de_arm_count] is the number of union arms owned by this edge.
  *)
  de_arm_count     : Z;

  (**
    [de_target_vertex] is the target vertex table index for direct vertex edges.
  *)
  de_target_vertex : Z;

  (**
    [de_target_node] is the target intermediate node index for indirect edges.
  *)
  de_target_node   : Z;

  (**
    [de_kind] is the numeric edge encoding kind (single, slice, or union).
  *)
  de_kind          : Z
}.

(**
  [tbl_dag_node] models one element of [wire.DAGNodeSpec].
*)
Record tbl_dag_node : Type := mk_tbl_dag_node {
  (**
    [dn_slot] is the directory slot of the node's record section.
  *)
  dn_slot       : Z;

  (**
    [dn_edge_start] is the starting index into the enclosing spec's edge table.
  *)
  dn_edge_start : Z;

  (**
    [dn_edge_count] is the number of outgoing edges owned by this node.
  *)
  dn_edge_count : Z
}.

(**
  [tbl_dag_spec] models one emitted [pwkDAGSpec_*] variable.
*)
Record tbl_dag_spec : Type := mk_tbl_dag_spec {
  (**
    [ds_vertices] lists the primary DAG vertex node descriptors.
  *)
  ds_vertices          : list tbl_dag_node;

  (**
    [ds_intermediates] lists intermediate wrapper node descriptors traversed by edges.
  *)
  ds_intermediates     : list tbl_dag_node;

  (**
    [ds_external_sources] lists external entry node descriptors pointing into the DAG.
  *)
  ds_external_sources  : list tbl_dag_node;

  (**
    [ds_edges] holds the flat table of outgoing DAG edge descriptors.
  *)
  ds_edges             : list tbl_dag_edge;

  (**
    [ds_union_arms] holds the flat table of union-arm targets referenced by union edges.
  *)
  ds_union_arms        : list tbl_dag_union_arm;

  (**
    [ds_anchor_section_id] is the section identifier of the DAG anchor vertex table.
  *)
  ds_anchor_section_id : Z;

  (**
    [ds_anchor_is_root] reports whether the DAG anchor table is also the schema root.
  *)
  ds_anchor_is_root    : bool
}.

(**
  [tbl_tree_spec] models one emitted [pwkTreeSpec_*] variable.
*)
Record tbl_tree_spec : Type := mk_tbl_tree_spec {
  (**
    [tr_intermediates] lists intermediate wrapper node descriptors in the tree.
  *)
  tr_intermediates            : list tbl_dag_node;

  (**
    [tr_intermediate_section_ids] lists the section identifiers matching
    [tr_intermediates].
  *)
  tr_intermediate_section_ids : list Z;

  (**
    [tr_edges] holds the flat table of outgoing tree edge descriptors.
  *)
  tr_edges                    : list tbl_dag_edge;

  (**
    [tr_union_arms] holds the flat table of union-arm targets referenced by union edges.
  *)
  tr_union_arms               : list tbl_dag_union_arm;

  (**
    [tr_anchor_sort_key_offset] is the byte offset of the anchor's sort key field.
  *)
  tr_anchor_sort_key_offset   : Z;

  (**
    [tr_anchor_sort_key_size] is the byte width of the anchor's sort key field.
  *)
  tr_anchor_sort_key_size     : Z;

  (**
    [tr_anchor_slot] is the directory slot of the tree anchor record table.
  *)
  tr_anchor_slot              : Z;

  (**
    [tr_anchor_section_id] is the wire section identifier of the tree anchor table.
  *)
  tr_anchor_section_id        : Z;

  (**
    [tr_anchor_edge_start] is the starting index in [tr_edges] for anchor edges.
  *)
  tr_anchor_edge_start        : Z;

  (**
    [tr_anchor_edge_count] is the number of outgoing edges owned by the tree anchor.
  *)
  tr_anchor_edge_count        : Z;

  (**
    [tr_anchor_sort_key_kind] is the numeric kind code of the anchor sort key.
  *)
  tr_anchor_sort_key_kind     : Z
}.

(**
  [tbl_json_type] models one [wire.JSONTypeSpec] descriptor.
*)
Record tbl_json_type : Type := mk_tbl_json_type {
  (**
    [jt_kind] is the numeric JSON wire type kind code.
  *)
  jt_kind          : Z;

  (**
    [jt_elem_stride] is the element byte stride for array or slice types.
  *)
  jt_elem_stride   : Z;

  (**
    [jt_array_len] is the fixed element count for array types.
  *)
  jt_array_len     : Z;

  (**
    [jt_target_index] is the target descriptor index in [jsh_records], [jsh_structs],
    [jsh_unions], or [jsh_types].
  *)
  jt_target_index  : Z;

  (**
    [jt_target_slot] is the directory slot for referenced record or slice sections.
  *)
  jt_target_slot   : Z;

  (**
    [jt_optional] reports whether the JSON type permits a null or absent value.
  *)
  jt_optional      : bool;

  (**
    [jt_is_ref_vector] reports whether a slice stores record reference indices.
  *)
  jt_is_ref_vector : bool
}.

(**
  [tbl_json_field] models one [wire.JSONFieldSpec] descriptor.
*)
Record tbl_json_field : Type := mk_tbl_json_field {
  (**
    [jf_name] is the JSON property name of the field.
  *)
  jf_name           : string;

  (**
    [jf_type] describes the JSON type of the field's value.
  *)
  jf_type           : tbl_json_type;

  (**
    [jf_offset] is the starting byte offset of the field in its record or struct.
  *)
  jf_offset         : Z;

  (**
    [jf_epoch_end] is the exclusive ending byte offset of the field's epoch.
  *)
  jf_epoch_end      : Z;

  (**
    [jf_bitmask_offset] is the byte offset of the presence bitmask word when present.
  *)
  jf_bitmask_offset : Z;

  (**
    [jf_bitmask_size] is the width in bytes of the presence bitmask word.
  *)
  jf_bitmask_size   : Z;

  (**
    [jf_bitmask_bit] is the bit index within the presence bitmask word.
  *)
  jf_bitmask_bit    : Z;

  (**
    [jf_has_bitmask] reports whether presence is gated by a bitmask bit.
  *)
  jf_has_bitmask    : bool
}.

(**
  [tbl_json_record] models one [wire.JSONRecordSpec] descriptor.
*)
Record tbl_json_record : Type := mk_tbl_json_record {
  (**
    [jr_fields] lists the JSON field descriptors of the record.
  *)
  jr_fields        : list tbl_json_field;

  (**
    [jr_slot] is the directory slot of the record section.
  *)
  jr_slot          : Z;

  (**
    [jr_cycle] is the cycle-detection group identifier for recursive references.
  *)
  jr_cycle         : Z;

  (**
    [jr_is_depth_node] reports whether rendering this record increments nesting depth.
  *)
  jr_is_depth_node : bool
}.

(**
  [tbl_json_struct] models one [wire.JSONStructSpec] descriptor.
*)
Record tbl_json_struct : Type := mk_tbl_json_struct {
  (**
    [js_fields] lists the JSON field descriptors of the inline struct.
  *)
  js_fields : list tbl_json_field;

  (**
    [js_size] is the total inline byte size of the struct.
  *)
  js_size   : Z
}.

(**
  [tbl_json_union_variant] models one [wire.JSONUnionVariantSpec].
*)
Record tbl_json_union_variant : Type := mk_tbl_json_union_variant {
  (**
    [juv_tag] is the union discriminant tag for this variant.
  *)
  juv_tag     : Z;

  (**
    [juv_payload] describes the JSON type of the variant's payload.
  *)
  juv_payload : tbl_json_type
}.

(**
  [tbl_json_union] models one [wire.JSONUnionSpec].
*)
Record tbl_json_union : Type := mk_tbl_json_union {
  (**
    [ju_variants] lists the union variant descriptors.
  *)
  ju_variants : list tbl_json_union_variant;

  (**
    [ju_cycle] is the cycle-detection group identifier for the union.
  *)
  ju_cycle    : Z
}.

(**
  [tbl_json_schema] models the emitted [pwkJSONSchema] descriptor.
*)
Record tbl_json_schema : Type := mk_tbl_json_schema {
  (**
    [jsh_records] holds all JSON record descriptors indexed by record ID.
  *)
  jsh_records    : list tbl_json_record;

  (**
    [jsh_structs] holds all JSON inline-struct descriptors.
  *)
  jsh_structs    : list tbl_json_struct;

  (**
    [jsh_unions] holds all JSON union descriptors.
  *)
  jsh_unions     : list tbl_json_union;

  (**
    [jsh_enum_count] is the number of enumeration tables registered in the JSON schema.
  *)
  jsh_enum_count : Z;

  (**
    [jsh_types] holds auxiliary JSON element-type descriptors referenced by index.
  *)
  jsh_types      : list tbl_json_type
}.

(**
  [tbl_partial_config] models one emitted [pwkPartialConfig_*] descriptor.
*)
Record tbl_partial_config : Type := mk_tbl_partial_config {
  (**
    [pc_unreachable_slots] lists section slots excluded from the partial view.
  *)
  pc_unreachable_slots   : list Z;

  (**
    [pc_root_section_id] is the section identifier of the partial view root.
  *)
  pc_root_section_id     : Z;

  (**
    [pc_root_slot] is the directory slot of the partial view root.
  *)
  pc_root_slot           : Z;

  (**
    [pc_string_slot] is the directory slot of the string table, or [-1] if unused.
  *)
  pc_string_slot         : Z;

  (**
    [pc_blob_slot] is the directory slot of the blob slab, or [-1] if unused.
  *)
  pc_blob_slot           : Z;

  (**
    [pc_require_single_root] reports whether the partial view demands exactly one root.
  *)
  pc_require_single_root : bool
}.

(**
  [generated_tables] collects every static descriptor table extracted from a generated
  Go package.
*)
Record generated_tables : Type := mk_generated_tables {
  (**
    [gt_section_specs] holds the emitted section directory specifications.
  *)
  gt_section_specs   : list tbl_section_spec;

  (**
    [gt_dag_specs] holds all emitted DAG verification specifications.
  *)
  gt_dag_specs       : list tbl_dag_spec;

  (**
    [gt_tree_specs] holds all emitted tree verification specifications.
  *)
  gt_tree_specs      : list tbl_tree_spec;

  (**
    [gt_string_specs] holds all emitted string-record verification specifications.
  *)
  gt_string_specs    : list wire_string_record_spec;

  (**
    [gt_json_schema] holds the emitted JSON rendering schema when JSON is enabled.
  *)
  gt_json_schema     : option tbl_json_schema;

  (**
    [gt_partial_configs] holds all emitted partial-view configurations.
  *)
  gt_partial_configs : list tbl_partial_config
}.

(**
  [surface_kind] identifies which generated Go surface performed a wire field access.
*)
Inductive surface_kind : Type :=
  (**
    [SurfView] identifies the generated read-only view accessor surface.
  *)
  | SurfView

  (**
    [SurfPartialView] identifies the generated partial-view accessor surface.
  *)
  | SurfPartialView

  (**
    [SurfEncode] identifies the generated wire encoder surface.
  *)
  | SurfEncode

  (**
    [SurfVerify] identifies the generated wire verifier surface.
  *)
  | SurfVerify

  (**
    [SurfJSON] identifies the generated JSON renderer surface.
  *)
  | SurfJSON

  (**
    [SurfDigest] identifies the generated PWKD1 content digester surface.
  *)
  | SurfDigest.

(**
  [surface_access] records one extracted field-access offset, width, epoch, and
  presence-bitmask tuple on one generated Go surface.
*)
Record surface_access : Type := mk_surface_access {
  (**
    [sa_record] is the name of the owning record type.
  *)
  sa_record         : string;

  (**
    [sa_field] is the name of the accessed field.
  *)
  sa_field          : string;

  (**
    [sa_surface] identifies which generated Go surface performs the access.
  *)
  sa_surface        : surface_kind;

  (**
    [sa_offset] is the accessed byte offset within the record.
  *)
  sa_offset         : Z;

  (**
    [sa_width] is the accessed field width in bytes.
  *)
  sa_width          : Z;

  (**
    [sa_epoch_end] is the exclusive ending byte offset of the checked epoch.
  *)
  sa_epoch_end      : Z;

  (**
    [sa_has_bitmask] reports whether the access checks a presence bitmask bit.
  *)
  sa_has_bitmask    : bool;

  (**
    [sa_bitmask_offset] is the byte offset of the checked presence bitmask word.
  *)
  sa_bitmask_offset : Z;

  (**
    [sa_bitmask_bit] is the bit index checked within the presence bitmask word.
  *)
  sa_bitmask_bit    : Z
}.

(**
  [list_Z_eqb] decides equality of two integer lists.

  Takes [left_values] ([list Z]) which is the left integer list.
  Takes [right_values] ([list Z]) which is the right integer list.
*)
Fixpoint list_Z_eqb (left_values right_values : list Z) : bool :=
  match left_values, right_values with
  | [], [] => true
  | left_head :: left_tail, right_head :: right_tail =>
      (left_head =? right_head) && list_Z_eqb left_tail right_tail
  | _, _ => false
  end.

(**
  [list_Z_eqb_eq] proves that [list_Z_eqb] implies propositional equality.

  Takes [left_values] ([list Z]) which is the left integer list.
  Takes [right_values] ([list Z]) which is the right integer list.
*)
Lemma list_Z_eqb_eq : forall left_values right_values,
  list_Z_eqb left_values right_values = true -> left_values = right_values.
Proof.
  induction left_values as [| left_head left_tail IH]; intros right_values Heq.
  - destruct right_values as [| right_head right_tail].
    + reflexivity.
    + discriminate.
  - destruct right_values as [| right_head right_tail].
    + discriminate.
    + simpl in Heq.
      apply Bool.andb_true_iff in Heq.
      destruct Heq as [Hhead Htail].
      apply Z.eqb_eq in Hhead.
      subst right_head.
      f_equal.
      apply IH.
      exact Htail.
Qed.

(**
  [find_record_by_slot] locates the first record assigned to [slot].

  Takes [slot] ([Z]) which is the section slot index.
  Takes [records] ([list pwk_record]) which lists schema records.
*)
Fixpoint find_record_by_slot (slot : Z) (records : list pwk_record) : option pwk_record :=
  match records with
  | [] => None
  | record :: rest =>
      if pr_slot record =? slot then Some record else find_record_by_slot slot rest
  end.

(**
  [find_record_by_slot_in] proves that a found record belongs to [records] and has the
  requested slot.

  Takes [slot] ([Z]) which is the section slot index.
  Takes [records] ([list pwk_record]) which lists schema records.
  Takes [record] ([pwk_record]) which is the returned record.
*)
Lemma find_record_by_slot_in : forall slot records record,
  find_record_by_slot slot records = Some record ->
  In record records /\ pr_slot record = slot.
Proof.
  intros slot records.
  induction records as [| head tail IH]; intros record Hfind.
  - discriminate.
  - simpl in Hfind.
    destruct (Z.eqb_spec (pr_slot head) slot) as [Hslot | Hneq].
    + inversion Hfind.
      subst head.
      split.
      * left.
        reflexivity.
      * exact Hslot.
    + destruct (IH record Hfind) as [Hin Hslot].
      split.
      * right.
        exact Hin.
      * exact Hslot.
Qed.

(**
  [find_record_by_section_id] locates the first record with wire section identifier
  [section_id].

  Takes [section_id] ([Z]) which is the wire section identifier.
  Takes [records] ([list pwk_record]) which lists schema records.
*)
Fixpoint find_record_by_section_id (section_id : Z) (records : list pwk_record)
    : option pwk_record :=
  match records with
  | [] => None
  | record :: rest =>
      if pr_section_id record =? section_id then
        Some record
      else
        find_record_by_section_id section_id rest
  end.

(**
  [find_record_by_section_id_in] proves membership and identifier equality for
  [find_record_by_section_id].

  Takes [section_id] ([Z]) which is the wire section identifier.
  Takes [records] ([list pwk_record]) which lists schema records.
  Takes [record] ([pwk_record]) which is the returned record.
*)
Lemma find_record_by_section_id_in : forall section_id records record,
  find_record_by_section_id section_id records = Some record ->
  In record records /\ pr_section_id record = section_id.
Proof.
  intros section_id records.
  induction records as [| head tail IH]; intros record Hfind.
  - discriminate.
  - simpl in Hfind.
    destruct (Z.eqb_spec (pr_section_id head) section_id) as [Hid | Hneq].
    + inversion Hfind.
      subst head.
      split.
      * left.
        reflexivity.
      * exact Hid.
    + destruct (IH record Hfind) as [Hin Hid].
      split.
      * right.
        exact Hin.
      * exact Hid.
Qed.

(**
  [find_record_by_name] locates the first record named [name].

  Takes [name] ([string]) which is the schema record name.
  Takes [records] ([list pwk_record]) which lists schema records.
*)
Fixpoint find_record_by_name (name : string) (records : list pwk_record)
    : option pwk_record :=
  match records with
  | [] => None
  | record :: rest =>
      if String.eqb (pr_name record) name then
        Some record
      else
        find_record_by_name name rest
  end.

(**
  [find_record_by_name_in] proves membership and name equality for
  [find_record_by_name].

  Takes [name] ([string]) which is the schema record name.
  Takes [records] ([list pwk_record]) which lists schema records.
  Takes [record] ([pwk_record]) which is the returned record.
*)
Lemma find_record_by_name_in : forall name records record,
  find_record_by_name name records = Some record ->
  In record records /\ pr_name record = name.
Proof.
  intros name records.
  induction records as [| head tail IH]; intros record Hfind.
  - discriminate.
  - simpl in Hfind.
    destruct (String.eqb_spec (pr_name head) name) as [Hname | Hneq].
    + inversion Hfind.
      subst head.
      split.
      * left.
        reflexivity.
      * exact Hname.
    + destruct (IH record Hfind) as [Hin Hname].
      split.
      * right.
        exact Hin.
      * exact Hname.
Qed.

(**
  [find_field_by_name] locates the first field named [name].

  Takes [name] ([string]) which is the schema field name.
  Takes [fields] ([list pwk_field]) which lists record fields.
*)
Fixpoint find_field_by_name (name : string) (fields : list pwk_field) : option pwk_field :=
  match fields with
  | [] => None
  | field :: rest =>
      if String.eqb (pf_name field) name then Some field else find_field_by_name name rest
  end.

(**
  [find_field_by_name_in] proves membership and name equality for [find_field_by_name].

  Takes [name] ([string]) which is the schema field name.
  Takes [fields] ([list pwk_field]) which lists record fields.
  Takes [field] ([pwk_field]) which is the returned field.
*)
Lemma find_field_by_name_in : forall name fields field,
  find_field_by_name name fields = Some field ->
  In field fields /\ pf_name field = name.
Proof.
  intros name fields.
  induction fields as [| head tail IH]; intros field Hfind.
  - discriminate.
  - simpl in Hfind.
    destruct (String.eqb_spec (pf_name head) name) as [Hname | Hneq].
    + inversion Hfind.
      subst head.
      split.
      * left.
        reflexivity.
      * exact Hname.
    + destruct (IH field Hfind) as [Hin Hname].
      split.
      * right.
        exact Hin.
      * exact Hname.
Qed.

(**
  [dag_node_valid] states slot and edge-slice bounds for one DAG/tree node.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [edge_count] ([Z]) which is the length of the enclosing edge table.
  Takes [node] ([tbl_dag_node]) which is the node descriptor.
*)
Definition dag_node_valid (slot_count edge_count : Z) (node : tbl_dag_node) : Prop :=
  0 <= dn_slot node /\
  dn_slot node < slot_count /\
  0 <= dn_edge_start node /\
  0 <= dn_edge_count node /\
  dn_edge_start node + dn_edge_count node <= edge_count.

(**
  [wf_dag_node] decides [dag_node_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [edge_count] ([Z]) which is the length of the enclosing edge table.
  Takes [node] ([tbl_dag_node]) which is the node descriptor.
*)
Definition wf_dag_node (slot_count edge_count : Z) (node : tbl_dag_node) : bool :=
  (0 <=? dn_slot node) &&
  (dn_slot node <? slot_count) &&
  (0 <=? dn_edge_start node) &&
  (0 <=? dn_edge_count node) &&
  (dn_edge_start node + dn_edge_count node <=? edge_count).

(**
  [wf_dag_node_sound] proves [wf_dag_node] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [edge_count] ([Z]) which is the length of the enclosing edge table.
  Takes [node] ([tbl_dag_node]) which is the node descriptor.
*)
Lemma wf_dag_node_sound : forall slot_count edge_count node,
  wf_dag_node slot_count edge_count node = true ->
  dag_node_valid slot_count edge_count node.
Proof.
  intros slot_count edge_count node Hwell_formed.
  unfold wf_dag_node in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[[Hlo Hhi] Hstart] Hcount] Hsum].
  unfold dag_node_valid.
  repeat split.
  - apply Z.leb_le.
    exact Hlo.
  - apply Z.ltb_lt.
    exact Hhi.
  - apply Z.leb_le.
    exact Hstart.
  - apply Z.leb_le.
    exact Hcount.
  - apply Z.leb_le.
    exact Hsum.
Qed.

(**
  [dag_union_arm_valid] states vertex, intermediate, and tag bounds for one union
  dispatch arm.

  Takes [vertex_count] ([Z]) which is the vertex count.
  Takes [intermediate_count] ([Z]) which is the intermediate count.
  Takes [arm] ([tbl_dag_union_arm]) which is the union arm descriptor.
*)
Definition dag_union_arm_valid (vertex_count intermediate_count : Z)
    (arm : tbl_dag_union_arm) : Prop :=
  (dua_target_vertex arm = -1 \/
    (0 <= dua_target_vertex arm /\ dua_target_vertex arm < vertex_count)) /\
  (dua_target_node arm = -1 \/
    (0 <= dua_target_node arm /\ dua_target_node arm < intermediate_count)) /\
  1 <= dua_tag arm /\
  dua_tag arm <= 255.

(**
  [wf_dag_union_arm] decides [dag_union_arm_valid].

  Takes [vertex_count] ([Z]) which is the vertex count.
  Takes [intermediate_count] ([Z]) which is the intermediate count.
  Takes [arm] ([tbl_dag_union_arm]) which is the union arm descriptor.
*)
Definition wf_dag_union_arm (vertex_count intermediate_count : Z)
    (arm : tbl_dag_union_arm) : bool :=
  ((dua_target_vertex arm =? -1) ||
    ((0 <=? dua_target_vertex arm) && (dua_target_vertex arm <? vertex_count))) &&
  ((dua_target_node arm =? -1) ||
    ((0 <=? dua_target_node arm) && (dua_target_node arm <? intermediate_count))) &&
  (1 <=? dua_tag arm) &&
  (dua_tag arm <=? 255).

(**
  [wf_dag_union_arm_sound] proves [wf_dag_union_arm] sound.

  Takes [vertex_count] ([Z]) which is the vertex count.
  Takes [intermediate_count] ([Z]) which is the intermediate count.
  Takes [arm] ([tbl_dag_union_arm]) which is the union arm descriptor.
*)
Lemma wf_dag_union_arm_sound : forall vertex_count intermediate_count arm,
  wf_dag_union_arm vertex_count intermediate_count arm = true ->
  dag_union_arm_valid vertex_count intermediate_count arm.
Proof.
  intros vertex_count intermediate_count arm Hwell_formed.
  unfold wf_dag_union_arm in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[Hvert Hnode] Htag_lo] Htag_hi].
  unfold dag_union_arm_valid.
  repeat split.
  - apply Bool.orb_true_iff in Hvert.
    destruct Hvert as [Hneg | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hneg.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlo Hhi].
      split.
      * apply Z.leb_le.
        exact Hlo.
      * apply Z.ltb_lt.
        exact Hhi.
  - apply Bool.orb_true_iff in Hnode.
    destruct Hnode as [Hneg | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hneg.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlo Hhi].
      split.
      * apply Z.leb_le.
        exact Hlo.
      * apply Z.ltb_lt.
        exact Hhi.
  - apply Z.leb_le.
    exact Htag_lo.
  - apply Z.leb_le.
    exact Htag_hi.
Qed.

(**
  [dag_edge_valid] states index, offset, kind, and union-arm bounds for one outgoing
  graph edge descriptor.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [vertex_count] ([Z]) which is the vertex count.
  Takes [intermediate_count] ([Z]) which is the intermediate count.
  Takes [arm_count] ([Z]) which is the union arm table length.
  Takes [edge] ([tbl_dag_edge]) which is the edge descriptor.
*)
Definition dag_edge_valid (slot_count vertex_count intermediate_count arm_count : Z)
    (edge : tbl_dag_edge) : Prop :=
  0 <= de_field_offset edge /\
  0 <= de_min_stride edge /\
  (de_min_stride edge = 0 \/ (wire_record_align | de_min_stride edge)) /\
  0 <= de_kind edge /\
  de_kind edge <= 4 /\
  0 <= de_target_slot edge /\
  de_target_slot edge < slot_count /\
  0 <= de_arm_start edge /\
  0 <= de_arm_count edge /\
  de_arm_start edge + de_arm_count edge <= arm_count /\
  (de_target_vertex edge = -1 \/
    (0 <= de_target_vertex edge /\ de_target_vertex edge < vertex_count)) /\
  (de_target_node edge = -1 \/
    (0 <= de_target_node edge /\ de_target_node edge < intermediate_count)).

(**
  [wf_dag_edge] decides [dag_edge_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [vertex_count] ([Z]) which is the vertex count.
  Takes [intermediate_count] ([Z]) which is the intermediate count.
  Takes [arm_count] ([Z]) which is the union arm table length.
  Takes [edge] ([tbl_dag_edge]) which is the edge descriptor.
*)
Definition wf_dag_edge (slot_count vertex_count intermediate_count arm_count : Z)
    (edge : tbl_dag_edge) : bool :=
  (0 <=? de_field_offset edge) &&
  (0 <=? de_min_stride edge) &&
  ((de_min_stride edge =? 0) || dividesb wire_record_align (de_min_stride edge)) &&
  (0 <=? de_kind edge) &&
  (de_kind edge <=? 4) &&
  (0 <=? de_target_slot edge) &&
  (de_target_slot edge <? slot_count) &&
  (0 <=? de_arm_start edge) &&
  (0 <=? de_arm_count edge) &&
  (de_arm_start edge + de_arm_count edge <=? arm_count) &&
  ((de_target_vertex edge =? -1) ||
    ((0 <=? de_target_vertex edge) && (de_target_vertex edge <? vertex_count))) &&
  ((de_target_node edge =? -1) ||
    ((0 <=? de_target_node edge) && (de_target_node edge <? intermediate_count))).

(**
  [wf_dag_edge_sound] proves [wf_dag_edge] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [vertex_count] ([Z]) which is the vertex count.
  Takes [intermediate_count] ([Z]) which is the intermediate count.
  Takes [arm_count] ([Z]) which is the union arm table length.
  Takes [edge] ([tbl_dag_edge]) which is the edge descriptor.
*)
Lemma wf_dag_edge_sound : forall slot_count vertex_count intermediate_count arm_count edge,
  wf_dag_edge slot_count vertex_count intermediate_count arm_count edge = true ->
  dag_edge_valid slot_count vertex_count intermediate_count arm_count edge.
Proof.
  intros slot_count vertex_count intermediate_count arm_count edge Hwell_formed.
  unfold wf_dag_edge in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[[[[[Hoffset Hstride] Hdiv] Hkind_lo] Hkind_hi] Hslot_lo] Hslot_hi]
      Harm_start] Harm_count] Harm_sum] Hvert] Hnode].
  unfold dag_edge_valid.
  repeat split.
  - apply Z.leb_le.
    exact Hoffset.
  - apply Z.leb_le.
    exact Hstride.
  - apply Bool.orb_true_iff in Hdiv.
    destruct Hdiv as [Hzero | Haligned].
    + left.
      apply Z.eqb_eq.
      exact Hzero.
    + right.
      exact (proj2 (dividesb_sound _ _ Haligned)).
  - apply Z.leb_le.
    exact Hkind_lo.
  - apply Z.leb_le.
    exact Hkind_hi.
  - apply Z.leb_le.
    exact Hslot_lo.
  - apply Z.ltb_lt.
    exact Hslot_hi.
  - apply Z.leb_le.
    exact Harm_start.
  - apply Z.leb_le.
    exact Harm_count.
  - apply Z.leb_le.
    exact Harm_sum.
  - apply Bool.orb_true_iff in Hvert.
    destruct Hvert as [Hneg | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hneg.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlo Hhi].
      split.
      * apply Z.leb_le.
        exact Hlo.
      * apply Z.ltb_lt.
        exact Hhi.
  - apply Bool.orb_true_iff in Hnode.
    destruct Hnode as [Hneg | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hneg.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlo Hhi].
      split.
      * apply Z.leb_le.
        exact Hlo.
      * apply Z.ltb_lt.
        exact Hhi.
Qed.

(**
  [dag_spec_valid] states structural bounds for one [pwkDAGSpec_*] table.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [dag] ([tbl_dag_spec]) which is the DAG descriptor.
*)
Definition dag_spec_valid (slot_count : Z) (dag : tbl_dag_spec) : Prop :=
  let vertex_count := Z.of_nat (length (ds_vertices dag)) in
  let intermediate_count := Z.of_nat (length (ds_intermediates dag)) in
  let edge_count := Z.of_nat (length (ds_edges dag)) in
  let arm_count := Z.of_nat (length (ds_union_arms dag)) in
  0 < vertex_count /\
  wire_id_first_schema <= ds_anchor_section_id dag /\
  ds_anchor_section_id dag < wire_id_reserved_max /\
  Forall (dag_node_valid slot_count edge_count) (ds_vertices dag) /\
  Forall (dag_node_valid slot_count edge_count) (ds_intermediates dag) /\
  Forall (dag_node_valid slot_count edge_count) (ds_external_sources dag) /\
  Forall (dag_edge_valid slot_count vertex_count intermediate_count arm_count)
    (ds_edges dag) /\
  Forall (dag_union_arm_valid vertex_count intermediate_count) (ds_union_arms dag).

(**
  [wf_dag_spec] decides [dag_spec_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [dag] ([tbl_dag_spec]) which is the DAG descriptor.
*)
Definition wf_dag_spec (slot_count : Z) (dag : tbl_dag_spec) : bool :=
  let vertex_count := Z.of_nat (length (ds_vertices dag)) in
  let intermediate_count := Z.of_nat (length (ds_intermediates dag)) in
  let edge_count := Z.of_nat (length (ds_edges dag)) in
  let arm_count := Z.of_nat (length (ds_union_arms dag)) in
  (0 <? vertex_count) &&
  (wire_id_first_schema <=? ds_anchor_section_id dag) &&
  (ds_anchor_section_id dag <? wire_id_reserved_max) &&
  forallb (wf_dag_node slot_count edge_count) (ds_vertices dag) &&
  forallb (wf_dag_node slot_count edge_count) (ds_intermediates dag) &&
  forallb (wf_dag_node slot_count edge_count) (ds_external_sources dag) &&
  forallb (wf_dag_edge slot_count vertex_count intermediate_count arm_count)
    (ds_edges dag) &&
  forallb (wf_dag_union_arm vertex_count intermediate_count) (ds_union_arms dag).

(**
  [wf_dag_spec_sound] proves [wf_dag_spec] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [dag] ([tbl_dag_spec]) which is the DAG descriptor.
*)
Lemma wf_dag_spec_sound : forall slot_count dag,
  wf_dag_spec slot_count dag = true -> dag_spec_valid slot_count dag.
Proof.
  intros slot_count dag Hwell_formed.
  unfold wf_dag_spec in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[Hvert_pos Hid_lo] Hid_hi] Hverts] Hinters] Hexts] Hedges] Harms].
  unfold dag_spec_valid.
  repeat split.
  - apply Z.ltb_lt.
    exact Hvert_pos.
  - apply Z.leb_le.
    exact Hid_lo.
  - apply Z.ltb_lt.
    exact Hid_hi.
  - apply Forall_forall.
    intros node Hnode.
    rewrite forallb_forall in Hverts.
    apply wf_dag_node_sound.
    exact (Hverts node Hnode).
  - apply Forall_forall.
    intros node Hnode.
    rewrite forallb_forall in Hinters.
    apply wf_dag_node_sound.
    exact (Hinters node Hnode).
  - apply Forall_forall.
    intros node Hnode.
    rewrite forallb_forall in Hexts.
    apply wf_dag_node_sound.
    exact (Hexts node Hnode).
  - apply Forall_forall.
    intros edge Hedge.
    rewrite forallb_forall in Hedges.
    apply wf_dag_edge_sound.
    exact (Hedges edge Hedge).
  - apply Forall_forall.
    intros arm Harm.
    rewrite forallb_forall in Harms.
    apply wf_dag_union_arm_sound.
    exact (Harms arm Harm).
Qed.

(**
  [tree_spec_valid] states structural bounds for one [pwkTreeSpec_*] table.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [tree] ([tbl_tree_spec]) which is the tree descriptor.
*)
Definition tree_spec_valid (slot_count : Z) (tree : tbl_tree_spec) : Prop :=
  let intermediate_count := Z.of_nat (length (tr_intermediates tree)) in
  let edge_count := Z.of_nat (length (tr_edges tree)) in
  let arm_count := Z.of_nat (length (tr_union_arms tree)) in
  0 <= tr_anchor_slot tree /\
  tr_anchor_slot tree < slot_count /\
  wire_id_first_schema <= tr_anchor_section_id tree /\
  tr_anchor_section_id tree < wire_id_reserved_max /\
  0 <= tr_anchor_edge_start tree /\
  0 <= tr_anchor_edge_count tree /\
  tr_anchor_edge_start tree + tr_anchor_edge_count tree <= edge_count /\
  length (tr_intermediates tree) = length (tr_intermediate_section_ids tree) /\
  Forall (dag_node_valid slot_count edge_count) (tr_intermediates tree) /\
  Forall (dag_edge_valid slot_count 1 intermediate_count arm_count) (tr_edges tree) /\
  Forall (dag_union_arm_valid 1 intermediate_count) (tr_union_arms tree) /\
  (tr_anchor_sort_key_kind tree <> 0 ->
    0 <= tr_anchor_sort_key_offset tree /\ 0 < tr_anchor_sort_key_size tree).

(**
  [wf_tree_spec] decides [tree_spec_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [tree] ([tbl_tree_spec]) which is the tree descriptor.
*)
Definition wf_tree_spec (slot_count : Z) (tree : tbl_tree_spec) : bool :=
  let intermediate_count := Z.of_nat (length (tr_intermediates tree)) in
  let edge_count := Z.of_nat (length (tr_edges tree)) in
  let arm_count := Z.of_nat (length (tr_union_arms tree)) in
  (0 <=? tr_anchor_slot tree) &&
  (tr_anchor_slot tree <? slot_count) &&
  (wire_id_first_schema <=? tr_anchor_section_id tree) &&
  (tr_anchor_section_id tree <? wire_id_reserved_max) &&
  (0 <=? tr_anchor_edge_start tree) &&
  (0 <=? tr_anchor_edge_count tree) &&
  (tr_anchor_edge_start tree + tr_anchor_edge_count tree <=? edge_count) &&
  Nat.eqb (length (tr_intermediates tree)) (length (tr_intermediate_section_ids tree)) &&
  forallb (wf_dag_node slot_count edge_count) (tr_intermediates tree) &&
  forallb (wf_dag_edge slot_count 1 intermediate_count arm_count) (tr_edges tree) &&
  forallb (wf_dag_union_arm 1 intermediate_count) (tr_union_arms tree) &&
  (if tr_anchor_sort_key_kind tree =? 0 then
    true
   else
    (0 <=? tr_anchor_sort_key_offset tree) && (0 <? tr_anchor_sort_key_size tree)).

(**
  [wf_tree_spec_sound] proves [wf_tree_spec] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [tree] ([tbl_tree_spec]) which is the tree descriptor.
*)
Lemma wf_tree_spec_sound : forall slot_count tree,
  wf_tree_spec slot_count tree = true -> tree_spec_valid slot_count tree.
Proof.
  intros slot_count tree Hwell_formed.
  unfold wf_tree_spec in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[[[[[Hslot_lo Hslot_hi] Hid_lo] Hid_hi] Hedge_start] Hedge_count]
      Hedge_sum] Hlength] Hinters] Hedges] Harms] Hsort_key].
  unfold tree_spec_valid.
  repeat match goal with |- _ /\ _ => split end.
  - apply Z.leb_le.
    exact Hslot_lo.
  - apply Z.ltb_lt.
    exact Hslot_hi.
  - apply Z.leb_le.
    exact Hid_lo.
  - apply Z.ltb_lt.
    exact Hid_hi.
  - apply Z.leb_le.
    exact Hedge_start.
  - apply Z.leb_le.
    exact Hedge_count.
  - apply Z.leb_le.
    exact Hedge_sum.
  - apply Nat.eqb_eq.
    exact Hlength.
  - apply Forall_forall.
    intros node Hnode.
    rewrite forallb_forall in Hinters.
    apply wf_dag_node_sound.
    exact (Hinters node Hnode).
  - apply Forall_forall.
    intros edge Hedge.
    rewrite forallb_forall in Hedges.
    apply wf_dag_edge_sound.
    exact (Hedges edge Hedge).
  - apply Forall_forall.
    intros arm Harm.
    rewrite forallb_forall in Harms.
    apply wf_dag_union_arm_sound.
    exact (Harms arm Harm).
  - intro Hnonzero.
    destruct (Z.eqb_spec (tr_anchor_sort_key_kind tree) 0) as [Hzero | _].
    + contradiction.
    + apply Bool.andb_true_iff in Hsort_key.
      destruct Hsort_key as [Hoffset Hsize].
      split.
      * apply Z.leb_le.
        exact Hoffset.
      * apply Z.ltb_lt.
        exact Hsize.
Qed.

(**
  [json_type_valid] states index and slot bounds for one [JSONTypeSpec].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [record_count] ([Z]) which is [length jsh_records].
  Takes [struct_count] ([Z]) which is [length jsh_structs].
  Takes [union_count] ([Z]) which is [length jsh_unions].
  Takes [enum_count] ([Z]) which is [jsh_enum_count].
  Takes [type_count] ([Z]) which is [length jsh_types].
  Takes [json_type] ([tbl_json_type]) which is the JSON type descriptor.
*)
Definition json_type_valid
    (slot_count record_count struct_count union_count enum_count type_count : Z)
    (json_type : tbl_json_type) : Prop :=
  0 <= jt_kind json_type /\
  jt_kind json_type <= 20 /\
  (jt_kind json_type = 14 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < enum_count) /\
  (jt_kind json_type = 15 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < struct_count) /\
  (jt_kind json_type = 16 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < union_count) /\
  (jt_kind json_type = 17 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < record_count) /\
  (jt_kind json_type = 18 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < type_count /\
    0 < jt_array_len json_type) /\
  (jt_kind json_type = 19 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < type_count /\
    0 <= jt_target_slot json_type /\ jt_target_slot json_type < slot_count) /\
  (jt_kind json_type = 20 ->
    0 <= jt_target_index json_type /\ jt_target_index json_type < record_count /\
    0 <= jt_target_slot json_type /\ jt_target_slot json_type < slot_count).

(**
  [wf_json_type] decides [json_type_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [record_count] ([Z]) which is [length jsh_records].
  Takes [struct_count] ([Z]) which is [length jsh_structs].
  Takes [union_count] ([Z]) which is [length jsh_unions].
  Takes [enum_count] ([Z]) which is [jsh_enum_count].
  Takes [type_count] ([Z]) which is [length jsh_types].
  Takes [json_type] ([tbl_json_type]) which is the JSON type descriptor.
*)
Definition wf_json_type
    (slot_count record_count struct_count union_count enum_count type_count : Z)
    (json_type : tbl_json_type) : bool :=
  (0 <=? jt_kind json_type) &&
  (jt_kind json_type <=? 20) &&
  (if jt_kind json_type =? 14 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? enum_count)
   else true) &&
  (if jt_kind json_type =? 15 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? struct_count)
   else true) &&
  (if jt_kind json_type =? 16 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? union_count)
   else true) &&
  (if jt_kind json_type =? 17 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? record_count)
   else true) &&
  (if jt_kind json_type =? 18 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? type_count) &&
    (0 <? jt_array_len json_type)
   else true) &&
  (if jt_kind json_type =? 19 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? type_count) &&
    (0 <=? jt_target_slot json_type) && (jt_target_slot json_type <? slot_count)
   else true) &&
  (if jt_kind json_type =? 20 then
    (0 <=? jt_target_index json_type) && (jt_target_index json_type <? record_count) &&
    (0 <=? jt_target_slot json_type) && (jt_target_slot json_type <? slot_count)
   else true).

(**
  [wf_json_type_sound] proves [wf_json_type] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [record_count] ([Z]) which is [length jsh_records].
  Takes [struct_count] ([Z]) which is [length jsh_structs].
  Takes [union_count] ([Z]) which is [length jsh_unions].
  Takes [enum_count] ([Z]) which is [jsh_enum_count].
  Takes [type_count] ([Z]) which is [length jsh_types].
  Takes [json_type] ([tbl_json_type]) which is the JSON type descriptor.
*)
Lemma wf_json_type_sound :
  forall slot_count record_count struct_count union_count enum_count type_count json_type,
    wf_json_type slot_count record_count struct_count union_count enum_count type_count
      json_type = true ->
    json_type_valid slot_count record_count struct_count union_count enum_count type_count
      json_type.
Proof.
  intros slot_count record_count struct_count union_count enum_count type_count
    json_type Hwell_formed.
  unfold wf_json_type in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[[[Hkind_lo Hkind_hi] Henum] Hstruct] Hunion] Hrec] Harr] Hvec] Href].
  unfold json_type_valid.
  repeat match goal with |- _ /\ _ => split end.
  - apply Z.leb_le.
    exact Hkind_lo.
  - apply Z.leb_le.
    exact Hkind_hi.
  - intro Hkind.
    rewrite Hkind in Henum.
    simpl in Henum.
    apply Bool.andb_true_iff in Henum.
    destruct Henum as [Hlo Hhi].
    split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
  - intro Hkind.
    rewrite Hkind in Hstruct.
    simpl in Hstruct.
    apply Bool.andb_true_iff in Hstruct.
    destruct Hstruct as [Hlo Hhi].
    split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
  - intro Hkind.
    rewrite Hkind in Hunion.
    simpl in Hunion.
    apply Bool.andb_true_iff in Hunion.
    destruct Hunion as [Hlo Hhi].
    split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
  - intro Hkind.
    rewrite Hkind in Hrec.
    simpl in Hrec.
    apply Bool.andb_true_iff in Hrec.
    destruct Hrec as [Hlo Hhi].
    split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
  - intro Hkind.
    rewrite Hkind in Harr.
    simpl in Harr.
    repeat rewrite Bool.andb_true_iff in Harr.
    destruct Harr as [[Hlo Hhi] Hlength].
    repeat split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
    + apply Z.ltb_lt.
      exact Hlength.
  - intro Hkind.
    rewrite Hkind in Hvec.
    simpl in Hvec.
    repeat rewrite Bool.andb_true_iff in Hvec.
    destruct Hvec as [[[Hlo Hhi] Hslot_lo] Hslot_hi].
    repeat split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
    + apply Z.leb_le.
      exact Hslot_lo.
    + apply Z.ltb_lt.
      exact Hslot_hi.
  - intro Hkind.
    rewrite Hkind in Href.
    simpl in Href.
    repeat rewrite Bool.andb_true_iff in Href.
    destruct Href as [[[Hlo Hhi] Hslot_lo] Hslot_hi].
    repeat split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
    + apply Z.leb_le.
      exact Hslot_lo.
    + apply Z.ltb_lt.
      exact Hslot_hi.
Qed.

(**
  [json_field_valid] states offset, epoch, bitmask, and type invariants for one
  [JSONFieldSpec].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [record_count] ([Z]) which is [length jsh_records].
  Takes [struct_count] ([Z]) which is [length jsh_structs].
  Takes [union_count] ([Z]) which is [length jsh_unions].
  Takes [enum_count] ([Z]) which is [jsh_enum_count].
  Takes [type_count] ([Z]) which is [length jsh_types].
  Takes [json_field] ([tbl_json_field]) which is the JSON field descriptor.
*)
Definition json_field_valid
    (slot_count record_count struct_count union_count enum_count type_count : Z)
    (json_field : tbl_json_field) : Prop :=
  0 <= jf_offset json_field /\
  (jf_epoch_end json_field = 0 \/
    (jf_offset json_field < jf_epoch_end json_field /\
     (wire_record_align | jf_epoch_end json_field))) /\
  (jf_has_bitmask json_field = true ->
    valid_bitmask_size (jf_bitmask_size json_field) /\
    0 <= jf_bitmask_offset json_field /\
    0 <= jf_bitmask_bit json_field /\
    jf_bitmask_bit json_field < 8 * jf_bitmask_size json_field) /\
  json_type_valid slot_count record_count struct_count union_count enum_count type_count
    (jf_type json_field).

(**
  [wf_json_field] decides [json_field_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [record_count] ([Z]) which is [length jsh_records].
  Takes [struct_count] ([Z]) which is [length jsh_structs].
  Takes [union_count] ([Z]) which is [length jsh_unions].
  Takes [enum_count] ([Z]) which is [jsh_enum_count].
  Takes [type_count] ([Z]) which is [length jsh_types].
  Takes [json_field] ([tbl_json_field]) which is the JSON field descriptor.
*)
Definition wf_json_field
    (slot_count record_count struct_count union_count enum_count type_count : Z)
    (json_field : tbl_json_field) : bool :=
  (0 <=? jf_offset json_field) &&
  ((jf_epoch_end json_field =? 0) ||
    ((jf_offset json_field <? jf_epoch_end json_field) &&
     dividesb wire_record_align (jf_epoch_end json_field))) &&
  (if jf_has_bitmask json_field then
    valid_bitmask_sizeb (jf_bitmask_size json_field) &&
    (0 <=? jf_bitmask_offset json_field) &&
    (0 <=? jf_bitmask_bit json_field) &&
    (jf_bitmask_bit json_field <? 8 * jf_bitmask_size json_field)
   else true) &&
  wf_json_type slot_count record_count struct_count union_count enum_count type_count
    (jf_type json_field).

(**
  [wf_json_field_sound] proves [wf_json_field] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [record_count] ([Z]) which is [length jsh_records].
  Takes [struct_count] ([Z]) which is [length jsh_structs].
  Takes [union_count] ([Z]) which is [length jsh_unions].
  Takes [enum_count] ([Z]) which is [jsh_enum_count].
  Takes [type_count] ([Z]) which is [length jsh_types].
  Takes [json_field] ([tbl_json_field]) which is the JSON field descriptor.
*)
Lemma wf_json_field_sound :
  forall slot_count record_count struct_count union_count enum_count type_count json_field,
    wf_json_field slot_count record_count struct_count union_count enum_count type_count
      json_field = true ->
    json_field_valid slot_count record_count struct_count union_count enum_count type_count
      json_field.
Proof.
  intros slot_count record_count struct_count union_count enum_count type_count
    json_field Hwell_formed.
  unfold wf_json_field in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[Hoffset Hepoch] Hbitmask] Htype].
  unfold json_field_valid.
  repeat match goal with |- _ /\ _ => split end.
  - apply Z.leb_le.
    exact Hoffset.
  - apply Bool.orb_true_iff in Hepoch.
    destruct Hepoch as [Hzero | Hnonzero].
    + left.
      apply Z.eqb_eq.
      exact Hzero.
    + right.
      apply Bool.andb_true_iff in Hnonzero.
      destruct Hnonzero as [Hlt Hdiv].
      split.
      * apply Z.ltb_lt.
        exact Hlt.
      * exact (proj2 (dividesb_sound _ _ Hdiv)).
  - intro Hhas.
    rewrite Hhas in Hbitmask.
    repeat rewrite Bool.andb_true_iff in Hbitmask.
    destruct Hbitmask as [[[Hsize Hbm_off] Hbit_lo] Hbit_hi].
    repeat split.
    + apply valid_bitmask_sizeb_sound.
      exact Hsize.
    + apply Z.leb_le.
      exact Hbm_off.
    + apply Z.leb_le.
      exact Hbit_lo.
    + apply Z.ltb_lt.
      exact Hbit_hi.
  - apply wf_json_type_sound.
    exact Htype.
Qed.

(**
  [json_schema_valid] states structural bounds for the emitted [pwkJSONSchema]
  descriptor.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [json_schema] ([tbl_json_schema]) which is the JSON schema descriptor.
*)
Definition json_schema_valid (slot_count : Z) (json_schema : tbl_json_schema) : Prop :=
  let record_count := Z.of_nat (length (jsh_records json_schema)) in
  let struct_count := Z.of_nat (length (jsh_structs json_schema)) in
  let union_count := Z.of_nat (length (jsh_unions json_schema)) in
  let enum_count := jsh_enum_count json_schema in
  let type_count := Z.of_nat (length (jsh_types json_schema)) in
  0 <= enum_count /\
  Forall (fun json_record =>
    0 <= jr_slot json_record /\
    jr_slot json_record < slot_count /\
    Forall
      (json_field_valid slot_count record_count struct_count union_count enum_count
        type_count)
      (jr_fields json_record))
    (jsh_records json_schema) /\
  Forall (fun json_struct =>
    0 < js_size json_struct /\
    Forall
      (json_field_valid slot_count record_count struct_count union_count enum_count
        type_count)
      (js_fields json_struct))
    (jsh_structs json_schema) /\
  Forall (fun json_union =>
    Forall (fun variant =>
      1 <= juv_tag variant /\ juv_tag variant <= 255 /\
      json_type_valid slot_count record_count struct_count union_count enum_count
        type_count (juv_payload variant))
      (ju_variants json_union))
    (jsh_unions json_schema) /\
  Forall
    (json_type_valid slot_count record_count struct_count union_count enum_count
      type_count)
    (jsh_types json_schema).

(**
  [wf_json_schema] decides [json_schema_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [json_schema] ([tbl_json_schema]) which is the JSON schema descriptor.
*)
Definition wf_json_schema (slot_count : Z) (json_schema : tbl_json_schema) : bool :=
  let record_count := Z.of_nat (length (jsh_records json_schema)) in
  let struct_count := Z.of_nat (length (jsh_structs json_schema)) in
  let union_count := Z.of_nat (length (jsh_unions json_schema)) in
  let enum_count := jsh_enum_count json_schema in
  let type_count := Z.of_nat (length (jsh_types json_schema)) in
  (0 <=? enum_count) &&
  forallb (fun json_record =>
    (0 <=? jr_slot json_record) &&
    (jr_slot json_record <? slot_count) &&
    forallb
      (wf_json_field slot_count record_count struct_count union_count enum_count
        type_count)
      (jr_fields json_record))
    (jsh_records json_schema) &&
  forallb (fun json_struct =>
    (0 <? js_size json_struct) &&
    forallb
      (wf_json_field slot_count record_count struct_count union_count enum_count
        type_count)
      (js_fields json_struct))
    (jsh_structs json_schema) &&
  forallb (fun json_union =>
    forallb (fun variant =>
      (1 <=? juv_tag variant) && (juv_tag variant <=? 255) &&
      wf_json_type slot_count record_count struct_count union_count enum_count type_count
        (juv_payload variant))
      (ju_variants json_union))
    (jsh_unions json_schema) &&
  forallb
    (wf_json_type slot_count record_count struct_count union_count enum_count type_count)
    (jsh_types json_schema).

(**
  [wf_json_schema_sound] proves [wf_json_schema] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [json_schema] ([tbl_json_schema]) which is the JSON schema descriptor.
*)
Lemma wf_json_schema_sound : forall slot_count json_schema,
  wf_json_schema slot_count json_schema = true ->
  json_schema_valid slot_count json_schema.
Proof.
  intros slot_count json_schema Hwell_formed.
  unfold wf_json_schema in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[[Henum Hrecs] Hstructs] Hunions] Htypes].
  unfold json_schema_valid.
  repeat split.
  - apply Z.leb_le.
    exact Henum.
  - apply Forall_forall.
    intros json_record Hrec.
    rewrite forallb_forall in Hrecs.
    specialize (Hrecs json_record Hrec).
    repeat rewrite Bool.andb_true_iff in Hrecs.
    destruct Hrecs as [[Hlo Hhi] Hfields].
    repeat split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
    + apply Forall_forall.
      intros json_field Hfield.
      rewrite forallb_forall in Hfields.
      apply wf_json_field_sound.
      exact (Hfields json_field Hfield).
  - apply Forall_forall.
    intros json_struct Hstruct.
    rewrite forallb_forall in Hstructs.
    specialize (Hstructs json_struct Hstruct).
    apply Bool.andb_true_iff in Hstructs.
    destruct Hstructs as [Hsize Hfields].
    split.
    + apply Z.ltb_lt.
      exact Hsize.
    + apply Forall_forall.
      intros json_field Hfield.
      rewrite forallb_forall in Hfields.
      apply wf_json_field_sound.
      exact (Hfields json_field Hfield).
  - apply Forall_forall.
    intros json_union Hunion.
    rewrite forallb_forall in Hunions.
    specialize (Hunions json_union Hunion).
    apply Forall_forall.
    intros variant Hvariant.
    rewrite forallb_forall in Hunions.
    specialize (Hunions variant Hvariant).
    repeat rewrite Bool.andb_true_iff in Hunions.
    destruct Hunions as [[Htag_lo Htag_hi] Hpayload].
    repeat match goal with |- _ /\ _ => split end.
    + apply Z.leb_le.
      exact Htag_lo.
    + apply Z.leb_le.
      exact Htag_hi.
    + apply wf_json_type_sound.
      exact Hpayload.
  - apply Forall_forall.
    intros json_type Htype.
    rewrite forallb_forall in Htypes.
    apply wf_json_type_sound.
    exact (Htypes json_type Htype).
Qed.

(**
  [partial_config_valid] states slot and section-identifier bounds for one
  [pwkPartialConfig_*] descriptor.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [partial_config] ([tbl_partial_config]) which is the partial config.
*)
Definition partial_config_valid (slot_count : Z)
    (partial_config : tbl_partial_config) : Prop :=
  0 <= pc_root_slot partial_config /\
  pc_root_slot partial_config < slot_count /\
  wire_id_first_schema <= pc_root_section_id partial_config /\
  pc_root_section_id partial_config < wire_id_reserved_max /\
  (pc_string_slot partial_config = -1 \/
    (0 <= pc_string_slot partial_config /\ pc_string_slot partial_config < slot_count)) /\
  (pc_blob_slot partial_config = -1 \/
    (0 <= pc_blob_slot partial_config /\ pc_blob_slot partial_config < slot_count)) /\
  Forall (fun slot => 0 <= slot /\ slot < slot_count)
    (pc_unreachable_slots partial_config).

(**
  [wf_partial_config] decides [partial_config_valid].

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [partial_config] ([tbl_partial_config]) which is the partial config.
*)
Definition wf_partial_config (slot_count : Z)
    (partial_config : tbl_partial_config) : bool :=
  (0 <=? pc_root_slot partial_config) &&
  (pc_root_slot partial_config <? slot_count) &&
  (wire_id_first_schema <=? pc_root_section_id partial_config) &&
  (pc_root_section_id partial_config <? wire_id_reserved_max) &&
  ((pc_string_slot partial_config =? -1) ||
    ((0 <=? pc_string_slot partial_config) &&
     (pc_string_slot partial_config <? slot_count))) &&
  ((pc_blob_slot partial_config =? -1) ||
    ((0 <=? pc_blob_slot partial_config) &&
     (pc_blob_slot partial_config <? slot_count))) &&
  forallb (fun slot => (0 <=? slot) && (slot <? slot_count))
    (pc_unreachable_slots partial_config).

(**
  [wf_partial_config_sound] proves [wf_partial_config] sound.

  Takes [slot_count] ([Z]) which is the schema section slot count.
  Takes [partial_config] ([tbl_partial_config]) which is the partial config.
*)
Lemma wf_partial_config_sound : forall slot_count partial_config,
  wf_partial_config slot_count partial_config = true ->
  partial_config_valid slot_count partial_config.
Proof.
  intros slot_count partial_config Hwell_formed.
  unfold wf_partial_config in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as
    [[[[[[Hroot_lo Hroot_hi] Hid_lo] Hid_hi] Hstring_slot] Hblob] Hunreach].
  unfold partial_config_valid.
  repeat split.
  - apply Z.leb_le.
    exact Hroot_lo.
  - apply Z.ltb_lt.
    exact Hroot_hi.
  - apply Z.leb_le.
    exact Hid_lo.
  - apply Z.ltb_lt.
    exact Hid_hi.
  - apply Bool.orb_true_iff in Hstring_slot.
    destruct Hstring_slot as [Hneg | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hneg.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlo Hhi].
      split.
      * apply Z.leb_le.
        exact Hlo.
      * apply Z.ltb_lt.
        exact Hhi.
  - apply Bool.orb_true_iff in Hblob.
    destruct Hblob as [Hneg | Hrange].
    + left.
      apply Z.eqb_eq.
      exact Hneg.
    + right.
      apply Bool.andb_true_iff in Hrange.
      destruct Hrange as [Hlo Hhi].
      split.
      * apply Z.leb_le.
        exact Hlo.
      * apply Z.ltb_lt.
        exact Hhi.
  - apply Forall_forall.
    intros slot Hslot.
    rewrite forallb_forall in Hunreach.
    specialize (Hunreach slot Hslot).
    apply Bool.andb_true_iff in Hunreach.
    destruct Hunreach as [Hlo Hhi].
    split.
    + apply Z.leb_le.
      exact Hlo.
    + apply Z.ltb_lt.
      exact Hhi.
Qed.

(**
  [all_tables_valid] is the top-level propositional well-formedness invariant covering
  all emitted descriptor tables.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tables] ([generated_tables]) which holds the emitted Go tables.
*)
Definition all_tables_valid (schema : pwk_schema) (tables : generated_tables) : Prop :=
  let slot_count := ps_slot_count schema in
  Z.of_nat (length (gt_section_specs tables)) = slot_count /\
  strictly_ascending_Z (map ts_id (gt_section_specs tables)) /\
  Forall (dag_spec_valid slot_count) (gt_dag_specs tables) /\
  Forall (tree_spec_valid slot_count) (gt_tree_specs tables) /\
  Forall string_record_spec_valid (gt_string_specs tables) /\
  (match gt_json_schema tables with
   | None => True
   | Some json_schema => json_schema_valid slot_count json_schema
   end) /\
  Forall (partial_config_valid slot_count) (gt_partial_configs tables).

(**
  [wf_all_tables] decides [all_tables_valid].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tables] ([generated_tables]) which holds the emitted Go tables.
*)
Definition wf_all_tables (schema : pwk_schema) (tables : generated_tables) : bool :=
  let slot_count := ps_slot_count schema in
  (Z.of_nat (length (gt_section_specs tables)) =? slot_count) &&
  strictly_ascending_Zb (map ts_id (gt_section_specs tables)) &&
  forallb (wf_dag_spec slot_count) (gt_dag_specs tables) &&
  forallb (wf_tree_spec slot_count) (gt_tree_specs tables) &&
  forallb wf_string_record_spec (gt_string_specs tables) &&
  (match gt_json_schema tables with
   | None => true
   | Some json_schema => wf_json_schema slot_count json_schema
   end) &&
  forallb (wf_partial_config slot_count) (gt_partial_configs tables).

(**
  [wf_all_tables_sound] proves [wf_all_tables] sound for [all_tables_valid] with zero
  axioms.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tables] ([generated_tables]) which holds the emitted Go tables.
*)
Theorem wf_all_tables_sound : forall schema tables,
  wf_all_tables schema tables = true -> all_tables_valid schema tables.
Proof.
  intros schema tables Hwell_formed.
  unfold wf_all_tables in Hwell_formed.
  repeat rewrite Bool.andb_true_iff in Hwell_formed.
  destruct Hwell_formed as [[[[[[Hlength Hasc] Hdags] Htrees] Hstrings] Hjson] Hpartials].
  unfold all_tables_valid.
  repeat split.
  - apply Z.eqb_eq.
    exact Hlength.
  - apply strictly_ascending_Zb_sound.
    exact Hasc.
  - apply Forall_forall.
    intros dag Hdag.
    rewrite forallb_forall in Hdags.
    apply wf_dag_spec_sound.
    exact (Hdags dag Hdag).
  - apply Forall_forall.
    intros tree Htree.
    rewrite forallb_forall in Htrees.
    apply wf_tree_spec_sound.
    exact (Htrees tree Htree).
  - apply Forall_forall.
    intros string_spec Hstring.
    rewrite forallb_forall in Hstrings.
    apply wf_string_record_spec_sound.
    exact (Hstrings string_spec Hstring).
  - destruct (gt_json_schema tables) as [json_schema |] eqn:Ejson.
    + apply wf_json_schema_sound.
      exact Hjson.
    + exact I.
  - apply Forall_forall.
    intros partial_config Hpartial.
    rewrite forallb_forall in Hpartials.
    apply wf_partial_config_sound.
    exact (Hpartials partial_config Hpartial).
Qed.

(**
  [sections_match] states lockstep agreement between schema sections and emitted
  [pwkSectionSpecs].

  Takes [schema_sections] ([list pwk_section]) which lists schema sections.
  Takes [table_sections] ([list tbl_section_spec]) which lists emitted sections.
*)
Fixpoint sections_match (schema_sections : list pwk_section)
    (table_sections : list tbl_section_spec) : Prop :=
  match schema_sections, table_sections with
  | [], [] => True
  | schema_section :: schema_rest, table_section :: table_rest =>
      psec_id schema_section = ts_id table_section /\
      psec_kind schema_section = ts_kind table_section /\
      psec_stride schema_section = ts_stride table_section /\
      psec_strides schema_section = ts_strides table_section /\
      sections_match schema_rest table_rest
  | _, _ => False
  end.

(**
  [sections_matchb] decides [sections_match].

  Takes [schema_sections] ([list pwk_section]) which lists schema sections.
  Takes [table_sections] ([list tbl_section_spec]) which lists emitted sections.
*)
Fixpoint sections_matchb (schema_sections : list pwk_section)
    (table_sections : list tbl_section_spec) : bool :=
  match schema_sections, table_sections with
  | [], [] => true
  | schema_section :: schema_rest, table_section :: table_rest =>
      (psec_id schema_section =? ts_id table_section) &&
      (psec_kind schema_section =? ts_kind table_section) &&
      (psec_stride schema_section =? ts_stride table_section) &&
      list_Z_eqb (psec_strides schema_section) (ts_strides table_section) &&
      sections_matchb schema_rest table_rest
  | _, _ => false
  end.

(**
  [sections_matchb_sound] proves [sections_matchb] sound.

  Takes [schema_sections] ([list pwk_section]) which lists schema sections.
  Takes [table_sections] ([list tbl_section_spec]) which lists emitted sections.
*)
Lemma sections_matchb_sound : forall schema_sections table_sections,
  sections_matchb schema_sections table_sections = true ->
  sections_match schema_sections table_sections.
Proof.
  induction schema_sections as [| schema_section schema_rest IH];
    intros table_sections Hmatch.
  - destruct table_sections as [| table_section table_rest].
    + exact I.
    + discriminate.
  - destruct table_sections as [| table_section table_rest].
    + discriminate.
    + simpl in Hmatch.
      repeat rewrite Bool.andb_true_iff in Hmatch.
      destruct Hmatch as [[[[Hid Hkind] Hstride] Hstrides] Hrest].
      simpl.
      repeat split.
      * apply Z.eqb_eq.
        exact Hid.
      * apply Z.eqb_eq.
        exact Hkind.
      * apply Z.eqb_eq.
        exact Hstride.
      * apply list_Z_eqb_eq.
        exact Hstrides.
      * apply IH.
        exact Hrest.
Qed.

(**
  [partial_config_matches] states that a [pwkPartialConfig_*] agrees with the schema's
  root record and slab slots.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [partial_config] ([tbl_partial_config]) which is the partial config.
*)
Definition partial_config_matches (schema : pwk_schema)
    (partial_config : tbl_partial_config) : Prop :=
  pc_string_slot partial_config = ps_string_slot schema /\
  pc_blob_slot partial_config = ps_blob_slot schema /\
  exists record,
    In record (ps_records schema) /\
    pr_is_root record = true /\
    pr_slot record = pc_root_slot partial_config /\
    pr_section_id record = pc_root_section_id partial_config.

(**
  [partial_config_matchesb] decides [partial_config_matches].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [partial_config] ([tbl_partial_config]) which is the partial config.
*)
Definition partial_config_matchesb (schema : pwk_schema)
    (partial_config : tbl_partial_config) : bool :=
  (pc_string_slot partial_config =? ps_string_slot schema) &&
  (pc_blob_slot partial_config =? ps_blob_slot schema) &&
  match find_record_by_slot (pc_root_slot partial_config) (ps_records schema) with
  | None => false
  | Some record =>
      pr_is_root record && (pr_section_id record =? pc_root_section_id partial_config)
  end.

(**
  [partial_config_matchesb_sound] proves [partial_config_matchesb] sound.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [partial_config] ([tbl_partial_config]) which is the partial config.
*)
Lemma partial_config_matchesb_sound : forall schema partial_config,
  partial_config_matchesb schema partial_config = true ->
  partial_config_matches schema partial_config.
Proof.
  intros schema partial_config Hmatch.
  unfold partial_config_matchesb in Hmatch.
  repeat rewrite Bool.andb_true_iff in Hmatch.
  destruct Hmatch as [[Hstring_slot Hblob] Hrec].
  destruct (find_record_by_slot (pc_root_slot partial_config) (ps_records schema))
    as [record |] eqn:Erec.
  - apply Bool.andb_true_iff in Hrec.
    destruct Hrec as [Hroot Hid].
    destruct (find_record_by_slot_in _ _ _ Erec) as [Hin Hslot].
    unfold partial_config_matches.
    repeat split.
    + apply Z.eqb_eq.
      exact Hstring_slot.
    + apply Z.eqb_eq.
      exact Hblob.
    + exists record.
      repeat split.
      * exact Hin.
      * exact Hroot.
      * exact Hslot.
      * apply Z.eqb_eq.
        exact Hid.
  - discriminate.
Qed.

(**
  [pads_match_record] states that every offset and length pair appears as a padding span
  of [record].

  Takes [record] ([pwk_record]) which is the schema record specification.
  Takes [pad_offsets] ([list Z]) which lists padding byte offsets.
  Takes [pad_lengths] ([list Z]) which lists padding byte lengths.
*)
Fixpoint pads_match_record (record : pwk_record) (pad_offsets pad_lengths : list Z)
    : Prop :=
  match pad_offsets, pad_lengths with
  | [], [] => True
  | pad_offset :: rest_offsets, pad_length :: rest_lengths =>
      (exists pad,
        In pad (record_pads record) /\
        pp_offset pad = pad_offset /\
        pp_length pad = pad_length) /\
      pads_match_record record rest_offsets rest_lengths
  | _, _ => False
  end.

(**
  [pads_match_recordb] decides [pads_match_record].

  Takes [record] ([pwk_record]) which is the schema record specification.
  Takes [pad_offsets] ([list Z]) which lists padding byte offsets.
  Takes [pad_lengths] ([list Z]) which lists padding byte lengths.
*)
Fixpoint pads_match_recordb (record : pwk_record) (pad_offsets pad_lengths : list Z)
    : bool :=
  match pad_offsets, pad_lengths with
  | [], [] => true
  | pad_offset :: rest_offsets, pad_length :: rest_lengths =>
      existsb (fun pad => (pp_offset pad =? pad_offset) && (pp_length pad =? pad_length))
        (record_pads record) &&
      pads_match_recordb record rest_offsets rest_lengths
  | _, _ => false
  end.

(**
  [pads_match_recordb_sound] proves [pads_match_recordb] sound.

  Takes [record] ([pwk_record]) which is the schema record specification.
  Takes [pad_offsets] ([list Z]) which lists padding byte offsets.
  Takes [pad_lengths] ([list Z]) which lists padding byte lengths.
*)
Lemma pads_match_recordb_sound : forall record pad_offsets pad_lengths,
  pads_match_recordb record pad_offsets pad_lengths = true ->
  pads_match_record record pad_offsets pad_lengths.
Proof.
  intros record pad_offsets.
  induction pad_offsets as [| pad_offset rest_offsets IH]; intros pad_lengths Hmatch.
  - destruct pad_lengths as [| pad_length rest_lengths].
    + exact I.
    + discriminate.
  - destruct pad_lengths as [| pad_length rest_lengths].
    + discriminate.
    + simpl in Hmatch.
      apply Bool.andb_true_iff in Hmatch.
      destruct Hmatch as [Hexists Hrest].
      simpl.
      split.
      * rewrite existsb_exists in Hexists.
        destruct Hexists as [pad [Hpad Hcond]].
        apply Bool.andb_true_iff in Hcond.
        destruct Hcond as [Hoffset Hlength].
        exists pad.
        repeat split.
        -- exact Hpad.
        -- apply Z.eqb_eq.
           exact Hoffset.
        -- apply Z.eqb_eq.
           exact Hlength.
      * apply IH.
        exact Hrest.
Qed.

(**
  [string_spec_matches] states that one [wire.StringRecordSpec] matches its schema
  record's epoch-0 stride, string offsets, and padding spans.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [string_spec] ([wire_string_record_spec]) which is the string descriptor.
*)
Definition string_spec_matches (schema : pwk_schema)
    (string_spec : wire_string_record_spec) : Prop :=
  exists record,
    In record (ps_records schema) /\
    pr_section_id record = srs_section_id string_spec /\
    pr_epoch0_stride record = srs_stride string_spec /\
    Forall (fun offset =>
      exists field,
        In field (pr_fields record) /\
        pf_kind field = FKString /\
        pf_deprecated field = false /\
        pf_offset field = offset)
      (srs_str_offsets string_spec) /\
    pads_match_record record (srs_pad_offsets string_spec) (srs_pad_lengths string_spec).

(**
  [is_fk_stringb] tests whether a field kind is [FKString].

  Takes [field_kind] ([pwk_field_kind]) which is the field kind constructor.
*)
Definition is_fk_stringb (field_kind : pwk_field_kind) : bool :=
  match field_kind with
  | FKString => true
  | _ => false
  end.

(**
  [string_spec_matchesb] decides [string_spec_matches].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [string_spec] ([wire_string_record_spec]) which is the string descriptor.
*)
Definition string_spec_matchesb (schema : pwk_schema)
    (string_spec : wire_string_record_spec) : bool :=
  match find_record_by_section_id (srs_section_id string_spec) (ps_records schema) with
  | None => false
  | Some record =>
      (pr_epoch0_stride record =? srs_stride string_spec) &&
      forallb (fun offset =>
        existsb (fun field =>
          is_fk_stringb (pf_kind field) &&
          negb (pf_deprecated field) &&
          (pf_offset field =? offset))
          (pr_fields record))
        (srs_str_offsets string_spec) &&
      pads_match_recordb record (srs_pad_offsets string_spec)
        (srs_pad_lengths string_spec)
  end.

(**
  [string_spec_matchesb_sound] proves [string_spec_matchesb] sound.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [string_spec] ([wire_string_record_spec]) which is the string descriptor.
*)
Lemma string_spec_matchesb_sound : forall schema string_spec,
  string_spec_matchesb schema string_spec = true ->
  string_spec_matches schema string_spec.
Proof.
  intros schema string_spec Hmatch.
  unfold string_spec_matchesb in Hmatch.
  destruct (find_record_by_section_id (srs_section_id string_spec) (ps_records schema))
    as [record |] eqn:Erec.
  - repeat rewrite Bool.andb_true_iff in Hmatch.
    destruct Hmatch as [[Hstride Hoffsets] Hpads].
    destruct (find_record_by_section_id_in _ _ _ Erec) as [Hin Hid].
    unfold string_spec_matches.
    exists record.
    repeat split.
    + exact Hin.
    + exact Hid.
    + apply Z.eqb_eq.
      exact Hstride.
    + apply Forall_forall.
      intros offset Hoffset.
      rewrite forallb_forall in Hoffsets.
      specialize (Hoffsets offset Hoffset).
      rewrite existsb_exists in Hoffsets.
      destruct Hoffsets as [field [Hfield Hcond]].
      repeat rewrite Bool.andb_true_iff in Hcond.
      destruct Hcond as [[Hkind Hnot_dep] Hfield_off].
      exists field.
      repeat split.
      * exact Hfield.
      * destruct (pf_kind field); try discriminate; reflexivity.
      * apply Bool.negb_true_iff.
        exact Hnot_dep.
      * apply Z.eqb_eq.
        exact Hfield_off.
    + apply pads_match_recordb_sound.
      exact Hpads.
  - discriminate.
Qed.

(**
  [json_field_matches_field] states that a [JSONFieldSpec] agrees with a schema field on
  offset, epoch end, and presence bitmask coordinates.

  Takes [field] ([pwk_field]) which is the canonical schema field.
  Takes [json_field] ([tbl_json_field]) which is the emitted JSON field.
*)
Definition json_field_matches_field (field : pwk_field) (json_field : tbl_json_field)
    : Prop :=
  pf_name field = jf_name json_field /\
  pf_deprecated field = false /\
  pf_offset field = jf_offset json_field /\
  ((pf_epoch field = 0 /\ jf_epoch_end json_field = 0) \/
   (0 < pf_epoch field /\ pf_epoch_end field = jf_epoch_end json_field)) /\
  pf_has_bitmask field = jf_has_bitmask json_field /\
  (jf_has_bitmask json_field = true ->
    pf_bitmask_offset field = jf_bitmask_offset json_field /\
    pf_bitmask_size field = jf_bitmask_size json_field /\
    pf_bitmask_bit field = jf_bitmask_bit json_field).

(**
  [json_field_matches_fieldb] decides [json_field_matches_field].

  Takes [field] ([pwk_field]) which is the canonical schema field.
  Takes [json_field] ([tbl_json_field]) which is the emitted JSON field.
*)
Definition json_field_matches_fieldb (field : pwk_field) (json_field : tbl_json_field)
    : bool :=
  String.eqb (pf_name field) (jf_name json_field) &&
  negb (pf_deprecated field) &&
  (pf_offset field =? jf_offset json_field) &&
  (((pf_epoch field =? 0) && (jf_epoch_end json_field =? 0)) ||
   ((0 <? pf_epoch field) && (pf_epoch_end field =? jf_epoch_end json_field))) &&
  Bool.eqb (pf_has_bitmask field) (jf_has_bitmask json_field) &&
  (if jf_has_bitmask json_field then
    (pf_bitmask_offset field =? jf_bitmask_offset json_field) &&
    (pf_bitmask_size field =? jf_bitmask_size json_field) &&
    (pf_bitmask_bit field =? jf_bitmask_bit json_field)
   else true).

(**
  [json_field_matches_fieldb_sound] proves [json_field_matches_fieldb] sound.

  Takes [field] ([pwk_field]) which is the canonical schema field.
  Takes [json_field] ([tbl_json_field]) which is the emitted JSON field.
*)
Lemma json_field_matches_fieldb_sound : forall field json_field,
  json_field_matches_fieldb field json_field = true ->
  json_field_matches_field field json_field.
Proof.
  intros field json_field Hmatch.
  unfold json_field_matches_fieldb in Hmatch.
  repeat rewrite Bool.andb_true_iff in Hmatch.
  destruct Hmatch as [[[[[Hname Hnot_dep] Hoffset] Hepoch] Hhas_bm] Hbm].
  unfold json_field_matches_field.
  repeat match goal with |- _ /\ _ => split end.
  - apply String.eqb_eq.
    exact Hname.
  - apply Bool.negb_true_iff.
    exact Hnot_dep.
  - apply Z.eqb_eq.
    exact Hoffset.
  - apply Bool.orb_true_iff in Hepoch.
    destruct Hepoch as [Hepoch0 | Hepoch_pos].
    + left.
      apply Bool.andb_true_iff in Hepoch0.
      destruct Hepoch0 as [Hep_zero Hend_zero].
      split.
      * apply Z.eqb_eq.
        exact Hep_zero.
      * apply Z.eqb_eq.
        exact Hend_zero.
    + right.
      apply Bool.andb_true_iff in Hepoch_pos.
      destruct Hepoch_pos as [Hep_pos Hend_eq].
      split.
      * apply Z.ltb_lt.
        exact Hep_pos.
      * apply Z.eqb_eq.
        exact Hend_eq.
  - apply Bool.eqb_prop.
    exact Hhas_bm.
  - intro Hhas.
    rewrite Hhas in Hbm.
    repeat rewrite Bool.andb_true_iff in Hbm.
    destruct Hbm as [[Hbm_off Hbm_size] Hbm_bit].
    repeat split.
    + apply Z.eqb_eq.
      exact Hbm_off.
    + apply Z.eqb_eq.
      exact Hbm_size.
    + apply Z.eqb_eq.
      exact Hbm_bit.
Qed.

(**
  [json_record_matches] states that one [JSONRecordSpec] matches its schema record on
  slot and on every field's offset, epoch, and bitmask.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [json_record] ([tbl_json_record]) which is the emitted JSON record.
*)
Definition json_record_matches (schema : pwk_schema) (json_record : tbl_json_record)
    : Prop :=
  exists record,
    In record (ps_records schema) /\
    pr_slot record = jr_slot json_record /\
    Forall (fun json_field =>
      exists field,
        In field (pr_fields record) /\ json_field_matches_field field json_field)
      (jr_fields json_record).

(**
  [json_record_matchesb] decides [json_record_matches].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [json_record] ([tbl_json_record]) which is the emitted JSON record.
*)
Definition json_record_matchesb (schema : pwk_schema) (json_record : tbl_json_record)
    : bool :=
  match find_record_by_slot (jr_slot json_record) (ps_records schema) with
  | None => false
  | Some record =>
      forallb (fun json_field =>
        match find_field_by_name (jf_name json_field) (pr_fields record) with
        | None => false
        | Some field => json_field_matches_fieldb field json_field
        end)
        (jr_fields json_record)
  end.

(**
  [json_record_matchesb_sound] proves [json_record_matchesb] sound.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [json_record] ([tbl_json_record]) which is the emitted JSON record.
*)
Lemma json_record_matchesb_sound : forall schema json_record,
  json_record_matchesb schema json_record = true ->
  json_record_matches schema json_record.
Proof.
  intros schema json_record Hmatch.
  unfold json_record_matchesb in Hmatch.
  destruct (find_record_by_slot (jr_slot json_record) (ps_records schema))
    as [record |] eqn:Erec.
  - destruct (find_record_by_slot_in _ _ _ Erec) as [Hin Hslot].
    unfold json_record_matches.
    exists record.
    repeat split.
    + exact Hin.
    + exact Hslot.
    + apply Forall_forall.
      intros json_field Hjf.
      rewrite forallb_forall in Hmatch.
      specialize (Hmatch json_field Hjf).
      destruct (find_field_by_name (jf_name json_field) (pr_fields record))
        as [field |] eqn:Efield.
      * destruct (find_field_by_name_in _ _ _ Efield) as [Hfin _].
        exists field.
        split.
        -- exact Hfin.
        -- apply json_field_matches_fieldb_sound.
           exact Hmatch.
      * discriminate.
  - discriminate.
Qed.

(**
  [edge_slice] returns the slice of [edges] starting at [start_index] of length [count].

  Takes [edges] ([list tbl_dag_edge]) which is the edge table.
  Takes [start_index] ([Z]) which is the zero-based slice start.
  Takes [count] ([Z]) which is the number of edges to take.
*)
Definition edge_slice (edges : list tbl_dag_edge) (start_index count : Z)
    : list tbl_dag_edge :=
  firstn (Z.to_nat count) (skipn (Z.to_nat start_index) edges).

(**
  [graph_node_matches] states that every outgoing edge of a graph node corresponds to an
  existing field offset on the node's record in [schema].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [edges] ([list tbl_dag_edge]) which is the enclosing edge table.
  Takes [node] ([tbl_dag_node]) which is the graph node descriptor.
*)
Definition graph_node_matches (schema : pwk_schema) (edges : list tbl_dag_edge)
    (node : tbl_dag_node) : Prop :=
  exists record,
    In record (ps_records schema) /\
    pr_slot record = dn_slot node /\
    Forall (fun edge =>
      exists field,
        In field (pr_fields record) /\
        pf_offset field = de_field_offset edge /\
        (de_min_stride edge = 0 \/ pf_epoch_end field = de_min_stride edge))
      (edge_slice edges (dn_edge_start node) (dn_edge_count node)).

(**
  [graph_node_matchesb] decides [graph_node_matches].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [edges] ([list tbl_dag_edge]) which is the enclosing edge table.
  Takes [node] ([tbl_dag_node]) which is the graph node descriptor.
*)
Definition graph_node_matchesb (schema : pwk_schema) (edges : list tbl_dag_edge)
    (node : tbl_dag_node) : bool :=
  match find_record_by_slot (dn_slot node) (ps_records schema) with
  | None => false
  | Some record =>
      forallb (fun edge =>
        existsb (fun field =>
          (pf_offset field =? de_field_offset edge) &&
          ((de_min_stride edge =? 0) || (pf_epoch_end field =? de_min_stride edge)))
          (pr_fields record))
        (edge_slice edges (dn_edge_start node) (dn_edge_count node))
  end.

(**
  [graph_node_matchesb_sound] proves [graph_node_matchesb] sound.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [edges] ([list tbl_dag_edge]) which is the enclosing edge table.
  Takes [node] ([tbl_dag_node]) which is the graph node descriptor.
*)
Lemma graph_node_matchesb_sound : forall schema edges node,
  graph_node_matchesb schema edges node = true ->
  graph_node_matches schema edges node.
Proof.
  intros schema edges node Hmatch.
  unfold graph_node_matchesb in Hmatch.
  destruct (find_record_by_slot (dn_slot node) (ps_records schema))
    as [record |] eqn:Erec.
  - destruct (find_record_by_slot_in _ _ _ Erec) as [Hin Hslot].
    unfold graph_node_matches.
    exists record.
    repeat split.
    + exact Hin.
    + exact Hslot.
    + apply Forall_forall.
      intros edge Hedge.
      rewrite forallb_forall in Hmatch.
      specialize (Hmatch edge Hedge).
      rewrite existsb_exists in Hmatch.
      destruct Hmatch as [field [Hfield Hcond]].
      apply Bool.andb_true_iff in Hcond.
      destruct Hcond as [Hoffset Hmin_stride].
      exists field.
      repeat split.
      * exact Hfield.
      * apply Z.eqb_eq.
        exact Hoffset.
      * apply Bool.orb_true_iff in Hmin_stride.
        destruct Hmin_stride as [Hzero | Heq].
        -- left.
           apply Z.eqb_eq.
           exact Hzero.
        -- right.
           apply Z.eqb_eq.
           exact Heq.
  - discriminate.
Qed.

(**
  [dag_spec_matches] states that a [pwkDAGSpec_*] agrees with [schema] on anchor section
  ID and every vertex, intermediate, and external source edge.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [dag] ([tbl_dag_spec]) which is the DAG descriptor.
*)
Definition dag_spec_matches (schema : pwk_schema) (dag : tbl_dag_spec) : Prop :=
  (exists record,
    In record (ps_records schema) /\
    pr_section_id record = ds_anchor_section_id dag /\
    pr_graph_kind record = GKDAG) /\
  Forall (graph_node_matches schema (ds_edges dag)) (ds_vertices dag) /\
  Forall (graph_node_matches schema (ds_edges dag)) (ds_intermediates dag) /\
  Forall (graph_node_matches schema (ds_edges dag)) (ds_external_sources dag).

(**
  [is_gk_dagb] tests whether a graph kind is [GKDAG].

  Takes [graph_kind] ([pwk_graph_kind]) which is the record graph constraint.
*)
Definition is_gk_dagb (graph_kind : pwk_graph_kind) : bool :=
  match graph_kind with
  | GKDAG => true
  | _ => false
  end.

(**
  [is_gk_treeb] tests whether a graph kind is [GKTree].

  Takes [graph_kind] ([pwk_graph_kind]) which is the record graph constraint.
*)
Definition is_gk_treeb (graph_kind : pwk_graph_kind) : bool :=
  match graph_kind with
  | GKTree => true
  | _ => false
  end.

(**
  [dag_spec_matchesb] decides [dag_spec_matches].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [dag] ([tbl_dag_spec]) which is the DAG descriptor.
*)
Definition dag_spec_matchesb (schema : pwk_schema) (dag : tbl_dag_spec) : bool :=
  match find_record_by_section_id (ds_anchor_section_id dag) (ps_records schema) with
  | None => false
  | Some record =>
      is_gk_dagb (pr_graph_kind record) &&
      forallb (graph_node_matchesb schema (ds_edges dag)) (ds_vertices dag) &&
      forallb (graph_node_matchesb schema (ds_edges dag)) (ds_intermediates dag) &&
      forallb (graph_node_matchesb schema (ds_edges dag)) (ds_external_sources dag)
  end.

(**
  [dag_spec_matchesb_sound] proves [dag_spec_matchesb] sound.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [dag] ([tbl_dag_spec]) which is the DAG descriptor.
*)
Lemma dag_spec_matchesb_sound : forall schema dag,
  dag_spec_matchesb schema dag = true -> dag_spec_matches schema dag.
Proof.
  intros schema dag Hmatch.
  unfold dag_spec_matchesb in Hmatch.
  destruct (find_record_by_section_id (ds_anchor_section_id dag) (ps_records schema))
    as [record |] eqn:Erec.
  - repeat rewrite Bool.andb_true_iff in Hmatch.
    destruct Hmatch as [[[Hgraph Hverts] Hinters] Hexts].
    destruct (find_record_by_section_id_in _ _ _ Erec) as [Hin Hid].
    unfold dag_spec_matches.
    repeat split.
    + exists record.
      repeat split.
      * exact Hin.
      * exact Hid.
      * destruct (pr_graph_kind record); try discriminate; reflexivity.
    + apply Forall_forall.
      intros node Hnode.
      rewrite forallb_forall in Hverts.
      apply graph_node_matchesb_sound.
      exact (Hverts node Hnode).
    + apply Forall_forall.
      intros node Hnode.
      rewrite forallb_forall in Hinters.
      apply graph_node_matchesb_sound.
      exact (Hinters node Hnode).
    + apply Forall_forall.
      intros node Hnode.
      rewrite forallb_forall in Hexts.
      apply graph_node_matchesb_sound.
      exact (Hexts node Hnode).
  - discriminate.
Qed.

(**
  [tree_spec_matches] states that a [pwkTreeSpec_*] agrees with [schema] on anchor slot,
  section ID, anchor edges, and intermediate edges.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tree] ([tbl_tree_spec]) which is the tree descriptor.
*)
Definition tree_spec_matches (schema : pwk_schema) (tree : tbl_tree_spec) : Prop :=
  (exists record,
    In record (ps_records schema) /\
    pr_slot record = tr_anchor_slot tree /\
    pr_section_id record = tr_anchor_section_id tree /\
    pr_graph_kind record = GKTree) /\
  graph_node_matches schema (tr_edges tree)
    (mk_tbl_dag_node (tr_anchor_slot tree) (tr_anchor_edge_start tree)
      (tr_anchor_edge_count tree)) /\
  Forall (graph_node_matches schema (tr_edges tree)) (tr_intermediates tree).

(**
  [tree_spec_matchesb] decides [tree_spec_matches].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tree] ([tbl_tree_spec]) which is the tree descriptor.
*)
Definition tree_spec_matchesb (schema : pwk_schema) (tree : tbl_tree_spec) : bool :=
  match find_record_by_slot (tr_anchor_slot tree) (ps_records schema) with
  | None => false
  | Some record =>
      (pr_section_id record =? tr_anchor_section_id tree) &&
      is_gk_treeb (pr_graph_kind record) &&
      graph_node_matchesb schema (tr_edges tree)
        (mk_tbl_dag_node (tr_anchor_slot tree) (tr_anchor_edge_start tree)
          (tr_anchor_edge_count tree)) &&
      forallb (graph_node_matchesb schema (tr_edges tree)) (tr_intermediates tree)
  end.

(**
  [tree_spec_matchesb_sound] proves [tree_spec_matchesb] sound.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tree] ([tbl_tree_spec]) which is the tree descriptor.
*)
Lemma tree_spec_matchesb_sound : forall schema tree,
  tree_spec_matchesb schema tree = true -> tree_spec_matches schema tree.
Proof.
  intros schema tree Hmatch.
  unfold tree_spec_matchesb in Hmatch.
  destruct (find_record_by_slot (tr_anchor_slot tree) (ps_records schema))
    as [record |] eqn:Erec.
  - repeat rewrite Bool.andb_true_iff in Hmatch.
    destruct Hmatch as [[[Hid Hgraph] Hanchor] Hinters].
    destruct (find_record_by_slot_in _ _ _ Erec) as [Hin Hslot].
    unfold tree_spec_matches.
    repeat split.
    + exists record.
      repeat split.
      * exact Hin.
      * exact Hslot.
      * apply Z.eqb_eq.
        exact Hid.
      * destruct (pr_graph_kind record); try discriminate; reflexivity.
    + apply graph_node_matchesb_sound.
      exact Hanchor.
    + apply Forall_forall.
      intros node Hnode.
      rewrite forallb_forall in Hinters.
      apply graph_node_matchesb_sound.
      exact (Hinters node Hnode).
  - discriminate.
Qed.

(**
  [tables_match_schema_prop] is the top-level propositional agreement theorem between a
  [.pwk] schema and all emitted static descriptor tables.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tables] ([generated_tables]) which holds the emitted Go tables.
*)
Definition tables_match_schema_prop (schema : pwk_schema)
    (tables : generated_tables) : Prop :=
  sections_match (ps_sections schema) (gt_section_specs tables) /\
  Forall (partial_config_matches schema) (gt_partial_configs tables) /\
  Forall (string_spec_matches schema) (gt_string_specs tables) /\
  Forall (dag_spec_matches schema) (gt_dag_specs tables) /\
  Forall (tree_spec_matches schema) (gt_tree_specs tables) /\
  (match gt_json_schema tables with
   | None => True
   | Some json_schema => Forall (json_record_matches schema) (jsh_records json_schema)
   end).

(**
  [tables_agree_with_schema] decides [tables_match_schema_prop].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tables] ([generated_tables]) which holds the emitted Go tables.
*)
Definition tables_agree_with_schema (schema : pwk_schema)
    (tables : generated_tables) : bool :=
  sections_matchb (ps_sections schema) (gt_section_specs tables) &&
  forallb (partial_config_matchesb schema) (gt_partial_configs tables) &&
  forallb (string_spec_matchesb schema) (gt_string_specs tables) &&
  forallb (dag_spec_matchesb schema) (gt_dag_specs tables) &&
  forallb (tree_spec_matchesb schema) (gt_tree_specs tables) &&
  match gt_json_schema tables with
  | None => true
  | Some json_schema => forallb (json_record_matchesb schema) (jsh_records json_schema)
  end.

(**
  [tables_agree_with_schema_sound] proves [tables_agree_with_schema] sound for
  [tables_match_schema_prop] with zero axioms.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [tables] ([generated_tables]) which holds the emitted Go tables.
*)
Theorem tables_agree_with_schema_sound : forall schema tables,
  tables_agree_with_schema schema tables = true ->
  tables_match_schema_prop schema tables.
Proof.
  intros schema tables Hmatch.
  unfold tables_agree_with_schema in Hmatch.
  repeat rewrite Bool.andb_true_iff in Hmatch.
  destruct Hmatch as [[[[[Hsecs Hpartials] Hstrings] Hdags] Htrees] Hjson].
  unfold tables_match_schema_prop.
  repeat split.
  - apply sections_matchb_sound.
    exact Hsecs.
  - apply Forall_forall.
    intros partial_config Hpartial.
    rewrite forallb_forall in Hpartials.
    apply partial_config_matchesb_sound.
    exact (Hpartials partial_config Hpartial).
  - apply Forall_forall.
    intros string_spec Hstring.
    rewrite forallb_forall in Hstrings.
    apply string_spec_matchesb_sound.
    exact (Hstrings string_spec Hstring).
  - apply Forall_forall.
    intros dag Hdag.
    rewrite forallb_forall in Hdags.
    apply dag_spec_matchesb_sound.
    exact (Hdags dag Hdag).
  - apply Forall_forall.
    intros tree Htree.
    rewrite forallb_forall in Htrees.
    apply tree_spec_matchesb_sound.
    exact (Htrees tree Htree).
  - destruct (gt_json_schema tables) as [json_schema |] eqn:Ejson.
    + apply Forall_forall.
      intros json_record Hrec.
      rewrite forallb_forall in Hjson.
      apply json_record_matchesb_sound.
      exact (Hjson json_record Hrec).
    + exact I.
Qed.

(**
  [access_matches_field] states that an extracted surface field access agrees with a
  canonical schema field on offset, width, epoch, and presence bitmask coordinates.

  Takes [field] ([pwk_field]) which is the canonical schema field.
  Takes [access] ([surface_access]) which is the extracted surface access.
*)
Definition access_matches_field (field : pwk_field) (access : surface_access) : Prop :=
  pf_offset field = sa_offset access /\
  pf_size field = sa_width access /\
  ((pf_epoch field = 0 /\ sa_epoch_end access = 0) \/
   pf_epoch_end field = sa_epoch_end access) /\
  pf_has_bitmask field = sa_has_bitmask access /\
  (sa_has_bitmask access = true ->
    pf_bitmask_offset field = sa_bitmask_offset access /\
    pf_bitmask_bit field = sa_bitmask_bit access).

(**
  [access_matches_fieldb] decides [access_matches_field].

  Takes [field] ([pwk_field]) which is the canonical schema field.
  Takes [access] ([surface_access]) which is the extracted surface access.
*)
Definition access_matches_fieldb (field : pwk_field) (access : surface_access) : bool :=
  (pf_offset field =? sa_offset access) &&
  (pf_size field =? sa_width access) &&
  (((pf_epoch field =? 0) && (sa_epoch_end access =? 0)) ||
   (pf_epoch_end field =? sa_epoch_end access)) &&
  Bool.eqb (pf_has_bitmask field) (sa_has_bitmask access) &&
  (if sa_has_bitmask access then
    (pf_bitmask_offset field =? sa_bitmask_offset access) &&
    (pf_bitmask_bit field =? sa_bitmask_bit access)
   else true).

(**
  [access_matches_fieldb_sound] proves [access_matches_fieldb] sound.

  Takes [field] ([pwk_field]) which is the canonical schema field.
  Takes [access] ([surface_access]) which is the extracted surface access.
*)
Lemma access_matches_fieldb_sound : forall field access,
  access_matches_fieldb field access = true -> access_matches_field field access.
Proof.
  intros field access Hmatch.
  unfold access_matches_fieldb in Hmatch.
  repeat rewrite Bool.andb_true_iff in Hmatch.
  destruct Hmatch as [[[[Hoffset Hwidth] Hepoch] Hhas_bm] Hbm].
  unfold access_matches_field.
  repeat match goal with |- _ /\ _ => split end.
  - apply Z.eqb_eq.
    exact Hoffset.
  - apply Z.eqb_eq.
    exact Hwidth.
  - apply Bool.orb_true_iff in Hepoch.
    destruct Hepoch as [Hepoch0 | Hend_eq].
    + left.
      apply Bool.andb_true_iff in Hepoch0.
      destruct Hepoch0 as [Hep_zero Hend_zero].
      split.
      * apply Z.eqb_eq.
        exact Hep_zero.
      * apply Z.eqb_eq.
        exact Hend_zero.
    + right.
      apply Z.eqb_eq.
      exact Hend_eq.
  - apply Bool.eqb_prop.
    exact Hhas_bm.
  - intro Hhas.
    rewrite Hhas in Hbm.
    apply Bool.andb_true_iff in Hbm.
    destruct Hbm as [Hbm_off Hbm_bit].
    split.
    + apply Z.eqb_eq.
      exact Hbm_off.
    + apply Z.eqb_eq.
      exact Hbm_bit.
Qed.

(**
  [cross_surface_agreement_prop] states that every extracted field access in [accesses]
  agrees with the canonical field layout in [schema], and consequently any two accesses
  to the same [(record, field)] across any surfaces agree on offset, width,
  presence-bitmask flag, bitmask offset, and bitmask bit.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [accesses] ([list surface_access]) which lists extracted accesses.
*)
Definition cross_surface_agreement_prop (schema : pwk_schema)
    (accesses : list surface_access) : Prop :=
  Forall (fun access =>
    exists record field,
      find_record_by_name (sa_record access) (ps_records schema) = Some record /\
      find_field_by_name (sa_field access) (pr_fields record) = Some field /\
      access_matches_field field access) accesses /\
  forall first_access second_access,
    In first_access accesses ->
    In second_access accesses ->
    sa_record first_access = sa_record second_access ->
    sa_field first_access = sa_field second_access ->
    sa_offset first_access = sa_offset second_access /\
    sa_width first_access = sa_width second_access /\
    sa_has_bitmask first_access = sa_has_bitmask second_access /\
    (sa_has_bitmask first_access = true ->
      sa_bitmask_offset first_access = sa_bitmask_offset second_access /\
      sa_bitmask_bit first_access = sa_bitmask_bit second_access).

(**
  [surface_access_okb] checks one extracted field access against [schema].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [access] ([surface_access]) which is the extracted surface access.
*)
Definition surface_access_okb (schema : pwk_schema) (access : surface_access) : bool :=
  match find_record_by_name (sa_record access) (ps_records schema) with
  | None => false
  | Some record =>
      match find_field_by_name (sa_field access) (pr_fields record) with
      | None => false
      | Some field => access_matches_fieldb field access
      end
  end.

(**
  [surfaces_agree] decides [cross_surface_agreement_prop] in linear time relative to
  [accesses].

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [accesses] ([list surface_access]) which lists extracted accesses.
*)
Definition surfaces_agree (schema : pwk_schema) (accesses : list surface_access) : bool :=
  forallb (surface_access_okb schema) accesses.

(**
  [surfaces_agree_sound] proves [surfaces_agree] sound for
  [cross_surface_agreement_prop] with zero axioms.

  Takes [schema] ([pwk_schema]) which is the source schema specification.
  Takes [accesses] ([list surface_access]) which lists extracted accesses.
*)
Theorem surfaces_agree_sound : forall schema accesses,
  surfaces_agree schema accesses = true ->
  cross_surface_agreement_prop schema accesses.
Proof.
  intros schema accesses Hagree.
  assert (Hall : Forall (fun access =>
    exists record field,
      find_record_by_name (sa_record access) (ps_records schema) = Some record /\
      find_field_by_name (sa_field access) (pr_fields record) = Some field /\
      access_matches_field field access) accesses).
  {
    apply Forall_forall.
    intros access Haccess.
    unfold surfaces_agree in Hagree.
    rewrite forallb_forall in Hagree.
    specialize (Hagree access Haccess).
    unfold surface_access_okb in Hagree.
    destruct (find_record_by_name (sa_record access) (ps_records schema))
      as [record |] eqn:Erec.
    - destruct (find_field_by_name (sa_field access) (pr_fields record))
        as [field |] eqn:Efield.
      + exists record, field.
        repeat match goal with |- _ /\ _ => split end.
        * reflexivity.
        * exact Efield.
        * apply access_matches_fieldb_sound.
          exact Hagree.
      + discriminate.
    - discriminate.
  }
  unfold cross_surface_agreement_prop.
  split.
  - exact Hall.
  - intros first_access second_access Hin1 Hin2 Hrec Hfield.
    rewrite Forall_forall in Hall.
    destruct (Hall first_access Hin1) as [first_rec [first_field [Erec1 [Efield1 Hm1]]]].
    destruct (Hall second_access Hin2) as [second_rec [second_field [Erec2 [Efield2 Hm2]]]].
    rewrite <- Hrec in Erec2.
    rewrite Erec1 in Erec2.
    inversion Erec2.
    subst second_rec.
    rewrite <- Hfield in Efield2.
    rewrite Efield1 in Efield2.
    inversion Efield2.
    subst second_field.
    destruct Hm1 as [Hoff1 [Hwidth1 [_ [Hhas1 Hbm1]]]].
    destruct Hm2 as [Hoff2 [Hwidth2 [_ [Hhas2 Hbm2]]]].
    repeat match goal with |- _ /\ _ => split end.
    + congruence.
    + congruence.
    + congruence.
    + intro Hhas_true.
      assert (Hhas2_true : sa_has_bitmask second_access = true) by congruence.
      destruct (Hbm1 Hhas_true) as [Hbo1 Hbb1].
      destruct (Hbm2 Hhas2_true) as [Hbo2 Hbb2].
      split.
      * congruence.
      * congruence.
Qed.
