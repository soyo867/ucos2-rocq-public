Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From Ucos2Verify.VC.code.task Require Import task_change_prio_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.task.spec.task_change_prio_spec.
Import UCOS2_C_Rules TaskStateDef SchedStateDef EventStateDef.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope sac.

(* Machine-checked proofs for all generated auto obligations (0 Admitted). *)
Local Lemma qcp_andp_r : forall (P A B : Assertion),
  P |-- A -> P |-- B -> P |-- A && B.
Proof. intros P A B HA HB st Hs; split; auto. Qed.

Local Lemma qcp_andp_r_rev : forall (P A B : Assertion),
  P |-- B -> P |-- A -> P |-- A && B.
Proof. intros P A B HB HA st Hs; split; auto. Qed.

Local Lemma qcp_extract_prop_left : forall (P : Prop) (L R : Assertion),
  (L |-- “ P ”) -> (P -> L |-- R) -> L |-- R.
Proof. intros P L R HP H s Hs; apply (H (HP s Hs)); exact Hs. Qed.

Local Lemma qcp_sepcon_prop_l : forall (P : Prop) (A B : Assertion),
  (A |-- “ P ”) -> (A ** B |-- “ P ”).
Proof.
  intros P A B HA s H.
  destruct H as [s1 [s2 [_ [H1 _]]]].
  exact (HA s1 H1).
Qed.

Local Lemma qcp_sepcon_prop_r : forall (P : Prop) (A B : Assertion),
  (B |-- “ P ”) -> (A ** B |-- “ P ”).
Proof.
  intros P A B HB s H.
  destruct H as [s1 [s2 [_ [_ H2]]]].
  exact (HB s2 H2).
Qed.

Local Lemma qcp_andp_prop_l : forall (P : Prop) (A B : Assertion),
  (A |-- “ P ”) -> (A && B |-- “ P ”).
Proof. intros P A B HA s [H1 _]; exact (HA s H1). Qed.

Local Lemma qcp_andp_prop_r : forall (P : Prop) (A B : Assertion),
  (B |-- “ P ”) -> (A && B |-- “ P ”).
Proof. intros P A B HB s [_ H2]; exact (HB s H2). Qed.

Local Ltac qcp_prove_leaf_prop lem :=
  lazymatch goal with
  | |- ?A ** ?B |-- _ =>
      first [
        apply qcp_sepcon_prop_l; qcp_prove_leaf_prop lem
      | apply qcp_sepcon_prop_r; qcp_prove_leaf_prop lem
      ]
  | |- ?A && ?B |-- _ =>
      first [
        apply qcp_andp_prop_l; qcp_prove_leaf_prop lem
      | apply qcp_andp_prop_r; qcp_prove_leaf_prop lem
      ]
  | |- _ |-- _ => exact lem
  end.

Local Ltac qcp_extract_coq_props :=
  repeat match goal with
  | |- ?L |-- _ =>
      match L with
      | context[coq_prop ?P] =>
          match goal with
          | _ : P |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left P);
              [ qcp_prove_leaf_prop (derivable1_refl (coq_prop P)) | intro ]
          end
      end
  end.

Local Ltac qcp_extract_all_store_ranges :=
  repeat poly_store_unfold;
  repeat match goal with
  | |- ?L |-- _ =>
      match L with
      | context[store_uchar ?p ?v] =>
          match goal with
          | _ : 0 <= v <= Byte.max_unsigned |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left (0 <= v <= Byte.max_unsigned));
              [ qcp_prove_leaf_prop (store_uchar_range p v) | intro ]
          end
      | context[store_ushort ?p ?v] =>
          match goal with
          | _ : 0 <= v <= 65535 |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left (0 <= v <= 65535));
              [ qcp_prove_leaf_prop (store_ushort_range p v) | intro ]
          end
      | context[store_uint ?p ?v] =>
          match goal with
          | _ : 0 <= v <= Int.max_unsigned |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left (0 <= v <= Int.max_unsigned));
              [ qcp_prove_leaf_prop (store_uint_range p v) | intro ]
          end
      | context[store_int ?p ?v] =>
          match goal with
          | _ : Int.min_signed <= v <= Int.max_signed |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left (Int.min_signed <= v <= Int.max_signed));
              [ qcp_prove_leaf_prop (store_int_range p v) | intro ]
          end
      | context[store_char ?p ?v] =>
          match goal with
          | _ : Byte.min_signed <= v <= Byte.max_signed |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left (Byte.min_signed <= v <= Byte.max_signed));
              [ qcp_prove_leaf_prop (store_char_range p v) | intro ]
          end
      | context[store_short ?p ?v] =>
          match goal with
          | _ : -32768 <= v <= 32767 |- _ => fail 1
          | _ =>
              eapply (qcp_extract_prop_left (-32768 <= v <= 32767));
              [ qcp_prove_leaf_prop (store_short_range p v) | intro ]
          end
      end
  end.

Local Ltac qcp_pure_ultra :=
  first [
    assumption
  | reflexivity
  | match goal with |- _ <= _ => lia | |- _ < _ => lia | |- _ >= _ => lia | |- _ > _ => lia end
  | lia
  | easy
  | match goal with |- _ = _ => congruence | |- _ <> _ => congruence | |- False => congruence end
  ].

Local Ltac qcp_neq_by_vm :=
  match goal with
  | |- ?a <> ?b =>
      let Heq := fresh "Heq" in
      intro Heq; rewrite Heq in *;
      first [
        lia
      | congruence
      | match goal with
        | H : context[unsigned_last_nbits] |- _ => vm_compute in H; contradiction
        | H : context[signed_last_nbits] |- _ => vm_compute in H; contradiction
        | H : context[Z.land] |- _ => vm_compute in H; contradiction
        | H : context[Z.lor] |- _ => vm_compute in H; contradiction
        end
      ]
  end.

Local Ltac qcp_pure_nia :=
  first [
    qcp_pure_ultra
  | qcp_neq_by_vm
  | match goal with |- _ = _ => congruence | |- _ <> _ => congruence | |- False => congruence end
  | match goal with |- _ = _ => vm_compute; reflexivity end
  ].

Local Ltac qcp_split_andp :=
  repeat match goal with |- _ |-- _ && _ => apply qcp_andp_r end.

Local Ltac qcp_split_andp_rev :=
  repeat match goal with |- _ |-- _ && _ => apply qcp_andp_r_rev end.

Local Ltac qcp_unfold_arith :=
  try (change Byte.max_unsigned with 255 in *);
  try (change Byte.min_signed with (-128) in *);
  try (change Byte.max_signed with 127 in *);
  try (change Int.max_unsigned with 4294967295 in *);
  try (change Int.min_signed with (-2147483648) in *);
  try (change Int.max_signed with 2147483647 in *);
  try (change (sizeof(UCHAR)) with 1 in *);
  try (change (sizeof(CHAR)) with 1 in *);
  try (change (sizeof(USHORT)) with 2 in *);
  try (change (sizeof(SHORT)) with 2 in *);
  try (change (sizeof(UINT)) with 4 in *);
  try (change (sizeof(INT)) with 4 in *);
  try (change (sizeof(PTR)) with 4 in *);
  try (unfold ptr_size_Z in *);
  repeat match goal with
  | H : context[unsigned_last_nbits ?x 32] |- _ =>
      rewrite (unsigned_last_nbits_eq x 32) in H by (change (2 ^ 32) with 4294967296; lia)
  | H : context[unsigned_last_nbits ?x 16] |- _ =>
      rewrite (unsigned_last_nbits_eq x 16) in H by (change (2 ^ 16) with 65536; lia)
  | H : context[unsigned_last_nbits ?x 8] |- _ =>
      rewrite (unsigned_last_nbits_eq x 8) in H by (change (2 ^ 8) with 256; lia)
  | |- context[unsigned_last_nbits ?x 32] =>
      rewrite (unsigned_last_nbits_eq x 32) by (change (2 ^ 32) with 4294967296; lia)
  | |- context[unsigned_last_nbits ?x 16] =>
      rewrite (unsigned_last_nbits_eq x 16) by (change (2 ^ 16) with 65536; lia)
  | |- context[unsigned_last_nbits ?x 8] =>
      rewrite (unsigned_last_nbits_eq x 8) by (change (2 ^ 8) with 256; lia)
  end;
  try (unfold unsigned_last_nbits, signed_last_nbits,
              Byte.max_unsigned, Byte.min_signed, Byte.max_signed,
              Int.max_unsigned, Int.min_signed, Int.max_signed,
              Byte.modulus, Byte.half_modulus, Int.modulus, Int.half_modulus in *;
       cbv [two_power_nat shift_nat] in *);
  try (rewrite Z.rem_mod_nonneg in * by lia);
  try (rewrite Z.mod_small in * by lia).

Local Ltac qcp_coerce_undef_stores :=
  repeat poly_store_unfold;
  repeat match goal with
  | |- ?L |-- ?R =>
      match R with
      | context[undef_store_ptr ?p] =>
          match L with context[store_ptr ?p ?v] => sep_apply (store_ptr_undef_store_ptr p v) end
      | context[undef_store_uchar ?p] =>
          match L with context[store_uchar ?p ?v] => sep_apply (store_uchar_undef_store_uchar p v) end
      | context[undef_store_ushort ?p] =>
          match L with context[store_ushort ?p ?v] => sep_apply (store_ushort_undef_store_ushort p v) end
      | context[undef_store_uint ?p] =>
          match L with context[store_uint ?p ?v] => sep_apply (store_uint_undef_store_uint p v) end
      | context[undef_store_int ?p] =>
          match L with context[store_int ?p ?v] => sep_apply (store_int_undef_store_int p v) end
      | context[undef_store_char ?p] =>
          match L with context[store_char ?p ?v] => sep_apply (store_char_undef_store_char p v) end
      | context[undef_store_short ?p] =>
          match L with context[store_short ?p ?v] => sep_apply (store_short_undef_store_short p v) end
      end
  end.

Local Ltac qcp_array_split_step :=
  match goal with
  | |- ?L |-- ?R =>
      match R with
      | context[PtrArray.missing_i ?a ?i 0 ?m ?l] =>
          match L with context[PtrArray.full ?a ?m ?l] =>
            sep_apply (PtrArray.full_split_to_missing_i a i m l 0 ltac:(lia))
          end
      | context[UCharArray.missing_i ?a ?i 0 ?m ?l] =>
          match L with context[UCharArray.full ?a ?m ?l] =>
            sep_apply (UCharArray.full_split_to_missing_i a i m l 0 ltac:(lia))
          end
      | context[UShortArray.missing_i ?a ?i 0 ?m ?l] =>
          match L with context[UShortArray.full ?a ?m ?l] =>
            sep_apply (UShortArray.full_split_to_missing_i a i m l 0 ltac:(lia))
          end
      | context[UIntArray.missing_i ?a ?i 0 ?m ?l] =>
          match L with context[UIntArray.full ?a ?m ?l] =>
            sep_apply (UIntArray.full_split_to_missing_i a i m l 0 ltac:(lia))
          end
      | context[IntArray.missing_i ?a ?i 0 ?m ?l] =>
          match L with context[IntArray.full ?a ?m ?l] =>
            sep_apply (IntArray.full_split_to_missing_i a i m l 0 ltac:(lia))
          end
      | context[PtrArray.missing_i ?a ?i ?lo ?m ?l] =>
          match L with context[PtrArray.seg ?a ?lo ?m ?l] =>
            sep_apply (PtrArray.seg_split_to_missing_i a lo i m l 0 ltac:(lia))
          end
      | context[UCharArray.missing_i ?a ?i ?lo ?m ?l] =>
          match L with context[UCharArray.seg ?a ?lo ?m ?l] =>
            sep_apply (UCharArray.seg_split_to_missing_i a lo i m l 0 ltac:(lia))
          end
      | context[UShortArray.missing_i ?a ?i ?lo ?m ?l] =>
          match L with context[UShortArray.seg ?a ?lo ?m ?l] =>
            sep_apply (UShortArray.seg_split_to_missing_i a lo i m l 0 ltac:(lia))
          end
      | context[UIntArray.missing_i ?a ?i ?lo ?m ?l] =>
          match L with context[UIntArray.seg ?a ?lo ?m ?l] =>
            sep_apply (UIntArray.seg_split_to_missing_i a lo i m l 0 ltac:(lia))
          end
      | context[PtrArray.full ?a ?m (replace_Znth ?i ?v ?l)] =>
          match L with context[PtrArray.missing_i ?a ?i 0 ?m ?l] =>
            sep_apply (PtrArray.missing_i_merge_to_full a i m v l ltac:(lia))
          end
      | context[UCharArray.full ?a ?m (replace_Znth ?i ?v ?l)] =>
          match L with context[UCharArray.missing_i ?a ?i 0 ?m ?l] =>
            sep_apply (UCharArray.missing_i_merge_to_full a i m v l ltac:(lia))
          end
      | context[UShortArray.full ?a ?m (replace_Znth ?i ?v ?l)] =>
          match L with context[UShortArray.missing_i ?a ?i 0 ?m ?l] =>
            sep_apply (UShortArray.missing_i_merge_to_full a i m v l ltac:(lia))
          end
      | context[UIntArray.full ?a ?m (replace_Znth ?i ?v ?l)] =>
          match L with context[UIntArray.missing_i ?a ?i 0 ?m ?l] =>
            sep_apply (UIntArray.missing_i_merge_to_full a i m v l ltac:(lia))
          end
      end
  end.

Local Ltac qcp_rewrite_eqs :=
  try subst;
  repeat match goal with
  | H : ?x = ?y |- _ =>
      first [ subst x | subst y | (progress (try rewrite H in *); clear H) | (progress (try rewrite <- H in *); clear H) ]
  end.

Local Ltac qcp_pure_goal_lazy :=
  first [
    solve [apply dump_spatial_left; qcp_pure_ultra]
  | solve [
      try qcp_extract_coq_props;
      try qcp_extract_all_store_ranges;
      apply dump_spatial_left;
      first [ qcp_pure_ultra | qcp_unfold_arith; qcp_pure_nia ]
    ]
  ].

Local Lemma qcp_b3_ptr_full_to_store_missing : forall a i m l,
  0 <= i < m ->
  PtrArray.full a m l |--
    ((a + i * sizeof(PTR)) # Ptr |-> Znth i l 0) ** PtrArray.missing_i a i 0 m l.
Proof. intros; apply (PtrArray.full_split_to_missing_i a i m l 0 H). Qed.

Local Lemma qcp_b3_ptr_full_to_undef_missing : forall a i m l,
  0 <= i < m ->
  PtrArray.full a m l |--
    ((a + i * sizeof(PTR)) # Ptr |->_) ** PtrArray.missing_i a i 0 m l.
Proof.
  intros a i m l Hi.
  eapply derivable1_trans; [ apply (PtrArray.full_split_to_missing_i a i m l 0 Hi) | ].
  apply derivable1_sepcon_mono; [ | apply derivable1_refl ].
  apply (StorePtrAsElement.store_to_undefstore a i (Znth i l 0)).
Qed.

Local Lemma qcp_b3_uchar_full_to_store_missing : forall a i m l,
  0 <= i < m ->
  UCharArray.full a m l |--
    ((a + i * sizeof(UCHAR)) # UChar |-> Znth i l 0) ** UCharArray.missing_i a i 0 m l.
Proof. intros; apply (UCharArray.full_split_to_missing_i a i m l 0 H). Qed.

Local Lemma qcp_b3_uchar_full_to_undef_missing_fast : forall a i m l,
  0 <= i < m ->
  UCharArray.full a m l |--
    ((a + i * sizeof(UCHAR)) # UChar |->_) ** UCharArray.missing_i a i 0 m l.
Proof.
  intros a i m l Hi.
  eapply derivable1_trans; [ apply (UCharArray.full_split_to_missing_i a i m l 0 Hi) | ].
  apply derivable1_sepcon_mono; [ | apply derivable1_refl ].
  apply (StoreUCharAsElement.store_to_undefstore a i (Znth i l 0)).
Qed.

Local Ltac qcp_b3_fast_spine_split :=
  repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
  first [
    apply derivable1_refl
  | apply qcp_b3_ptr_full_to_store_missing; lia
  | apply qcp_b3_ptr_full_to_undef_missing; lia
  | apply qcp_b3_uchar_full_to_store_missing; lia
  | apply qcp_b3_uchar_full_to_undef_missing_fast; lia
  ].

Local Ltac qcp_spatial_finish :=
  first [
    solve [apply derivable1_refl]
  | solve [qcp_b3_fast_spine_split]
  | solve [try sepcon_assoc_change; sepcon_cancel]
  | solve [
      try qcp_extract_coq_props;
      try qcp_extract_all_store_ranges;
      try qcp_unfold_arith;
      try (repeat qcp_array_split_step);
      repeat poly_store_unfold;
      try qcp_unfold_arith;
      try qcp_coerce_undef_stores;
      first [
        apply derivable1_refl
      | try sepcon_assoc_change; sepcon_cancel
      | qcp_rewrite_eqs; repeat poly_store_unfold; try qcp_unfold_arith;
        try (repeat qcp_array_split_step); try qcp_coerce_undef_stores;
        try sepcon_assoc_change; sepcon_cancel
      | qcp_rewrite_eqs; entailer!; try (qcp_unfold_arith; qcp_pure_nia)
      ]
    ]
  ].

Local Lemma qcp_orp_r1 : forall (P A B : Assertion),
  P |-- A -> P |-- A || B.
Proof. intros P A B H s Hs; left; exact (H s Hs). Qed.

Local Lemma qcp_orp_r2 : forall (P A B : Assertion),
  P |-- B -> P |-- A || B.
Proof. intros P A B H s Hs; right; exact (H s Hs). Qed.

Local Ltac qcp_solve_orp tac :=
  lazymatch goal with
  | |- _ |-- ?A || ?B =>
      first [
        apply qcp_orp_r1; qcp_solve_orp tac
      | apply qcp_orp_r2; qcp_solve_orp tac
      ]
  | |- _ |-- _ => solve [tac]
  end.

Local Ltac qcp_peel_pure :=
  repeat match goal with
  | |- _ |-- _ && “ _ ” => apply qcp_andp_r; [ | qcp_pure_goal_lazy ]
  | |- _ |-- “ _ ” && _ => apply qcp_andp_r; [ qcp_pure_goal_lazy | ]
  | |- _ |-- (?A && ?B) && ?C => apply qcp_andp_r; [ qcp_peel_pure | ]
  | |- _ |-- “ _ ” => qcp_pure_goal_lazy
  end.

Local Ltac qcp_t15_fast_body :=
  qcp_peel_pure;
  try match goal with
  | |- _ |-- “ _ ” => qcp_pure_goal_lazy
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ => qcp_spatial_finish
  end.

Local Ltac qcp_t15_fast :=
  intros;
  qcp_solve_orp qcp_t15_fast_body.

Local Ltac qcp_t15_subst_body :=
  qcp_rewrite_eqs;
  qcp_peel_pure;
  try match goal with
  | |- _ |-- “ _ ” => qcp_pure_goal_lazy
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ => qcp_spatial_finish
  end.

Local Ltac qcp_t15_subst :=
  intros;
  qcp_solve_orp qcp_t15_subst_body.

Local Ltac qcp_evar_spatial_solve :=
  try (repeat qcp_array_split_step);
  repeat poly_store_unfold;
  try qcp_unfold_arith;
  try qcp_coerce_undef_stores;
  try sepcon_assoc_change;
  repeat match goal with
  | |- _ |-- _ => eapply derivable1_refl
  | |- ?A ** ?B |-- ?C ** ?D =>
      first [
        eapply derivable1_sepcon_mono; [ eapply derivable1_refl | ]
      | rewrite (logic_equiv_sepcon_comm A B); eapply derivable1_sepcon_mono; [ eapply derivable1_refl | ]
      ]
  end;
  try (entailer!; try (qcp_unfold_arith; qcp_pure_nia)).

Local Ltac qcp_t15_ex_sp_first :=
  intros;
  try qcp_extract_coq_props;
  try qcp_extract_all_store_ranges;
  qcp_rewrite_eqs;
  repeat (apply exp_right_exists; eexists);
  qcp_split_andp_rev;
  try (first [
    solve [match goal with |- _ |-- “ _ ” => apply dump_spatial_left; qcp_unfold_arith; qcp_pure_nia end]
  | qcp_evar_spatial_solve
  ]);
  try match goal with
  | |- _ |-- “ _ ” => apply dump_spatial_left; qcp_unfold_arith; qcp_pure_nia
  | |- _ |-- _ => qcp_evar_spatial_solve
  end.

Local Ltac qcp_t15_ex_entail :=
  intros;
  try qcp_extract_coq_props;
  try qcp_extract_all_store_ranges;
  qcp_rewrite_eqs;
  repeat (apply exp_right_exists; eexists);
  qcp_split_andp_rev;
  try (entailer!; try (qcp_unfold_arith; qcp_pure_nia)).

Local Ltac qcp_t15_hpure_direct :=
  intros H_pure; intros;
  try (eapply derivable1_trans;
       [ apply qcp_andp_r; [ eapply H_pure; eauto | apply derivable1_refl ]
       | ]);
  qcp_t15_subst.
Local Ltac qcp_pure_or_leave :=
  first [
    qcp_pure_goal_lazy
  | apply dump_spatial_left
  ].

Local Ltac qcp_entailer_bridge :=
  repeat match goal with
  | |- _ |-- _ && “ _ ” => apply qcp_andp_r; [ | qcp_pure_or_leave ]
  | |- _ |-- “ _ ” && _ => apply qcp_andp_r; [ qcp_pure_or_leave | ]
  | |- _ |-- _ && _ => apply qcp_andp_r
  | |- _ |-- “ _ ” => qcp_pure_or_leave
  | |- _ |-- _ => solve [qcp_spatial_finish]
  end.

Local Ltac qcp_entailer_bridge_subst :=
  qcp_rewrite_eqs;
  qcp_entailer_bridge.
Local Ltac qcp_t_split_cancel :=
  intros;
  qcp_split_andp;
  match goal with
  | |- _ |-- “ _ ” => apply dump_spatial_left; qcp_pure_ultra
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ => try sepcon_assoc_change; sepcon_cancel
  end.
Local Ltac qcp_t_split_subst_cancel :=
  intros; try subst;
  repeat match goal with
  | H : ?x = ?y |- _ =>
      first [ subst x | subst y | (progress (try rewrite H in *); clear H) | (progress (try rewrite <- H in *); clear H) ]
  end;
  qcp_split_andp;
  match goal with
  | |- _ |-- “ _ ” => apply dump_spatial_left; qcp_pure_ultra
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ => try sepcon_assoc_change; sepcon_cancel
  end.
Local Ltac qcp_t_split_entail :=
  intros;
  qcp_split_andp;
  match goal with
  | |- _ |-- “ _ ” => apply dump_spatial_left; qcp_pure_nia
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ => try subst; entailer!; try qcp_pure_nia
  end.

Lemma proof_of_OSTaskChangePrio_safety_wit_1 : OSTaskChangePrio_safety_wit_1.
Proof.
  unfold OSTaskChangePrio_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_2 : OSTaskChangePrio_safety_wit_2.
Proof.
  unfold OSTaskChangePrio_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_3 : OSTaskChangePrio_safety_wit_3.
Proof.
  unfold OSTaskChangePrio_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_4 : OSTaskChangePrio_safety_wit_4.
Proof.
  unfold OSTaskChangePrio_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_5 : OSTaskChangePrio_safety_wit_5.
Proof.
  unfold OSTaskChangePrio_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_6 : OSTaskChangePrio_safety_wit_6.
Proof.
  unfold OSTaskChangePrio_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_7 : OSTaskChangePrio_safety_wit_7.
Proof.
  unfold OSTaskChangePrio_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_8 : OSTaskChangePrio_safety_wit_8.
Proof.
  unfold OSTaskChangePrio_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_9 : OSTaskChangePrio_safety_wit_9.
Proof.
  unfold OSTaskChangePrio_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_10 : OSTaskChangePrio_safety_wit_10.
Proof.
  unfold OSTaskChangePrio_safety_wit_10; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_11 : OSTaskChangePrio_safety_wit_11.
Proof.
  unfold OSTaskChangePrio_safety_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_12 : OSTaskChangePrio_safety_wit_12.
Proof.
  unfold OSTaskChangePrio_safety_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_13 : OSTaskChangePrio_safety_wit_13.
Proof.
  unfold OSTaskChangePrio_safety_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_14 : OSTaskChangePrio_safety_wit_14.
Proof.
  unfold OSTaskChangePrio_safety_wit_14; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_15 : OSTaskChangePrio_safety_wit_15.
Proof.
  unfold OSTaskChangePrio_safety_wit_15; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_16 : OSTaskChangePrio_safety_wit_16.
Proof.
  unfold OSTaskChangePrio_safety_wit_16; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_17 : OSTaskChangePrio_safety_wit_17.
Proof.
  unfold OSTaskChangePrio_safety_wit_17; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_18 : OSTaskChangePrio_safety_wit_18.
Proof.
  unfold OSTaskChangePrio_safety_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_19 : OSTaskChangePrio_safety_wit_19.
Proof.
  unfold OSTaskChangePrio_safety_wit_19; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_20 : OSTaskChangePrio_safety_wit_20.
Proof.
  unfold OSTaskChangePrio_safety_wit_20; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_21 : OSTaskChangePrio_safety_wit_21.
Proof.
  unfold OSTaskChangePrio_safety_wit_21; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_22 : OSTaskChangePrio_safety_wit_22.
Proof.
  unfold OSTaskChangePrio_safety_wit_22; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_27 : OSTaskChangePrio_safety_wit_27.
Proof.
  unfold OSTaskChangePrio_safety_wit_27; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_28 : OSTaskChangePrio_safety_wit_28.
Proof.
  unfold OSTaskChangePrio_safety_wit_28; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_29 : OSTaskChangePrio_safety_wit_29.
Proof.
  unfold OSTaskChangePrio_safety_wit_29; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_30 : OSTaskChangePrio_safety_wit_30.
Proof.
  unfold OSTaskChangePrio_safety_wit_30; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_31 : OSTaskChangePrio_safety_wit_31.
Proof.
  unfold OSTaskChangePrio_safety_wit_31; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_safety_wit_32 : OSTaskChangePrio_safety_wit_32.
Proof.
  unfold OSTaskChangePrio_safety_wit_32; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_1 : OSTaskChangePrio_partial_solve_wit_1.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_2 : OSTaskChangePrio_partial_solve_wit_2.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_3_pure : OSTaskChangePrio_partial_solve_wit_3_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_3 : OSTaskChangePrio_partial_solve_wit_3.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_3, OSTaskChangePrio_partial_solve_wit_3_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_4_pure : OSTaskChangePrio_partial_solve_wit_4_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_4_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_4 : OSTaskChangePrio_partial_solve_wit_4.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_4, OSTaskChangePrio_partial_solve_wit_4_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_5_pure : OSTaskChangePrio_partial_solve_wit_5_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_5 : OSTaskChangePrio_partial_solve_wit_5.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_5, OSTaskChangePrio_partial_solve_wit_5_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_6_pure : OSTaskChangePrio_partial_solve_wit_6_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_6 : OSTaskChangePrio_partial_solve_wit_6.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_6, OSTaskChangePrio_partial_solve_wit_6_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_7 : OSTaskChangePrio_partial_solve_wit_7.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_7; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_8 : OSTaskChangePrio_partial_solve_wit_8.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_8; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_9_pure : OSTaskChangePrio_partial_solve_wit_9_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_9_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_9 : OSTaskChangePrio_partial_solve_wit_9.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_9, OSTaskChangePrio_partial_solve_wit_9_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_10_pure : OSTaskChangePrio_partial_solve_wit_10_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_10 : OSTaskChangePrio_partial_solve_wit_10.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_10, OSTaskChangePrio_partial_solve_wit_10_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_11_pure : OSTaskChangePrio_partial_solve_wit_11_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_11 : OSTaskChangePrio_partial_solve_wit_11.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_11, OSTaskChangePrio_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_12_pure : OSTaskChangePrio_partial_solve_wit_12_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_12_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_12 : OSTaskChangePrio_partial_solve_wit_12.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_12, OSTaskChangePrio_partial_solve_wit_12_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_13_pure : OSTaskChangePrio_partial_solve_wit_13_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_13 : OSTaskChangePrio_partial_solve_wit_13.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_13, OSTaskChangePrio_partial_solve_wit_13_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_14_pure : OSTaskChangePrio_partial_solve_wit_14_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_14 : OSTaskChangePrio_partial_solve_wit_14.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_14, OSTaskChangePrio_partial_solve_wit_14_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_15_pure : OSTaskChangePrio_partial_solve_wit_15_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_15_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_15 : OSTaskChangePrio_partial_solve_wit_15.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_15, OSTaskChangePrio_partial_solve_wit_15_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_16_pure : OSTaskChangePrio_partial_solve_wit_16_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_16_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_16 : OSTaskChangePrio_partial_solve_wit_16.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_16, OSTaskChangePrio_partial_solve_wit_16_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_17_pure : OSTaskChangePrio_partial_solve_wit_17_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_17 : OSTaskChangePrio_partial_solve_wit_17.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_17, OSTaskChangePrio_partial_solve_wit_17_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_18_pure : OSTaskChangePrio_partial_solve_wit_18_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_18_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_18 : OSTaskChangePrio_partial_solve_wit_18.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_18, OSTaskChangePrio_partial_solve_wit_18_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_19_pure : OSTaskChangePrio_partial_solve_wit_19_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_19_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_19 : OSTaskChangePrio_partial_solve_wit_19.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_19, OSTaskChangePrio_partial_solve_wit_19_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_20_pure : OSTaskChangePrio_partial_solve_wit_20_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_20_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_20 : OSTaskChangePrio_partial_solve_wit_20.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_20, OSTaskChangePrio_partial_solve_wit_20_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_21 : OSTaskChangePrio_partial_solve_wit_21.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_21; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_22 : OSTaskChangePrio_partial_solve_wit_22.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_22; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_23_pure : OSTaskChangePrio_partial_solve_wit_23_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_23_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_23 : OSTaskChangePrio_partial_solve_wit_23.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_23, OSTaskChangePrio_partial_solve_wit_23_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_24_pure : OSTaskChangePrio_partial_solve_wit_24_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_24_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_24 : OSTaskChangePrio_partial_solve_wit_24.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_24, OSTaskChangePrio_partial_solve_wit_24_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_25_pure : OSTaskChangePrio_partial_solve_wit_25_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_25_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_25 : OSTaskChangePrio_partial_solve_wit_25.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_25, OSTaskChangePrio_partial_solve_wit_25_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_26_pure : OSTaskChangePrio_partial_solve_wit_26_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_26_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_26 : OSTaskChangePrio_partial_solve_wit_26.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_26, OSTaskChangePrio_partial_solve_wit_26_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_27_pure : OSTaskChangePrio_partial_solve_wit_27_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_27_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_27 : OSTaskChangePrio_partial_solve_wit_27.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_27, OSTaskChangePrio_partial_solve_wit_27_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_28_pure : OSTaskChangePrio_partial_solve_wit_28_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_28_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_28 : OSTaskChangePrio_partial_solve_wit_28.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_28, OSTaskChangePrio_partial_solve_wit_28_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_29_pure : OSTaskChangePrio_partial_solve_wit_29_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_29_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_29 : OSTaskChangePrio_partial_solve_wit_29.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_29, OSTaskChangePrio_partial_solve_wit_29_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_30_pure : OSTaskChangePrio_partial_solve_wit_30_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_30_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_30 : OSTaskChangePrio_partial_solve_wit_30.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_30, OSTaskChangePrio_partial_solve_wit_30_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_31_pure : OSTaskChangePrio_partial_solve_wit_31_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_31_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_31 : OSTaskChangePrio_partial_solve_wit_31.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_31, OSTaskChangePrio_partial_solve_wit_31_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_32_pure : OSTaskChangePrio_partial_solve_wit_32_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_32_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_32 : OSTaskChangePrio_partial_solve_wit_32.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_32, OSTaskChangePrio_partial_solve_wit_32_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_33 : OSTaskChangePrio_partial_solve_wit_33.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_33; qcp_t15_subst.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_34 : OSTaskChangePrio_partial_solve_wit_34.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_34; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_35 : OSTaskChangePrio_partial_solve_wit_35.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_35; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_36 : OSTaskChangePrio_partial_solve_wit_36.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_36; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_37 : OSTaskChangePrio_partial_solve_wit_37.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_37; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_38 : OSTaskChangePrio_partial_solve_wit_38.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_38; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_39 : OSTaskChangePrio_partial_solve_wit_39.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_39; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_40 : OSTaskChangePrio_partial_solve_wit_40.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_40; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_41 : OSTaskChangePrio_partial_solve_wit_41.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_41; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_42 : OSTaskChangePrio_partial_solve_wit_42.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_42; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_43 : OSTaskChangePrio_partial_solve_wit_43.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_43; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_44 : OSTaskChangePrio_partial_solve_wit_44.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_44; qcp_t15_subst.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_45 : OSTaskChangePrio_partial_solve_wit_45.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_45; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_46 : OSTaskChangePrio_partial_solve_wit_46.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_46; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_47 : OSTaskChangePrio_partial_solve_wit_47.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_47; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_48 : OSTaskChangePrio_partial_solve_wit_48.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_48; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_49 : OSTaskChangePrio_partial_solve_wit_49.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_49; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_50 : OSTaskChangePrio_partial_solve_wit_50.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_50; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_51 : OSTaskChangePrio_partial_solve_wit_51.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_51; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_52 : OSTaskChangePrio_partial_solve_wit_52.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_52; qcp_t15_subst.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_53_pure : OSTaskChangePrio_partial_solve_wit_53_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_53_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_53 : OSTaskChangePrio_partial_solve_wit_53.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_53, OSTaskChangePrio_partial_solve_wit_53_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_54_pure : OSTaskChangePrio_partial_solve_wit_54_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_54_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_54 : OSTaskChangePrio_partial_solve_wit_54.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_54, OSTaskChangePrio_partial_solve_wit_54_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_55 : OSTaskChangePrio_partial_solve_wit_55.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_55; qcp_t15_fast.
Qed.

Local Lemma qcp_b3_uchar_full_to_undef_missing : forall a i m l,
  0 <= i < m ->
  UCharArray.full a m l |--
    ((a + i * sizeof(UCHAR)) # UChar |->_) ** UCharArray.missing_i a i 0 m l.
Proof.
  intros a i m l Hi.
  eapply derivable1_trans; [ apply (UCharArray.full_split_to_missing_i a i m l 0 Hi) | ].
  apply derivable1_sepcon_mono; [ | apply derivable1_refl ].
  apply (StoreUCharAsElement.store_to_undefstore a i (Znth i l 0)).
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_56 : OSTaskChangePrio_partial_solve_wit_56.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_56.
  intros.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
           apply qcp_b3_uchar_full_to_undef_missing; lia
       end.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_57 : OSTaskChangePrio_partial_solve_wit_57.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_57; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_58 : OSTaskChangePrio_partial_solve_wit_58.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_58.
  intros.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
           apply qcp_b3_uchar_full_to_undef_missing; lia
       end.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_59 : OSTaskChangePrio_partial_solve_wit_59.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_59; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_60 : OSTaskChangePrio_partial_solve_wit_60.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_60; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_61 : OSTaskChangePrio_partial_solve_wit_61.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_61; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_62 : OSTaskChangePrio_partial_solve_wit_62.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_62.
  intros.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
           apply qcp_b3_uchar_full_to_undef_missing; lia
       end.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_63 : OSTaskChangePrio_partial_solve_wit_63.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_63; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_64 : OSTaskChangePrio_partial_solve_wit_64.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_64.
  intros.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
           apply qcp_b3_uchar_full_to_undef_missing; lia
       end.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_65 : OSTaskChangePrio_partial_solve_wit_65.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_65; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_66 : OSTaskChangePrio_partial_solve_wit_66.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_66.
  intros.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
           apply qcp_b3_uchar_full_to_undef_missing; lia
       end.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_67 : OSTaskChangePrio_partial_solve_wit_67.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_67; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_68 : OSTaskChangePrio_partial_solve_wit_68.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_68.
  intros.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           repeat match goal with |- _ ** ?X |-- _ ** ?X => apply derivable1_sepcon_mono; [ | apply derivable1_refl ] end;
           apply qcp_b3_uchar_full_to_undef_missing; lia
       end.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_69_pure : OSTaskChangePrio_partial_solve_wit_69_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_69_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_69 : OSTaskChangePrio_partial_solve_wit_69.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_69, OSTaskChangePrio_partial_solve_wit_69_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_70_pure : OSTaskChangePrio_partial_solve_wit_70_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_70_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_70 : OSTaskChangePrio_partial_solve_wit_70.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_70, OSTaskChangePrio_partial_solve_wit_70_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_71_pure : OSTaskChangePrio_partial_solve_wit_71_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_71_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_71 : OSTaskChangePrio_partial_solve_wit_71.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_71, OSTaskChangePrio_partial_solve_wit_71_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_72_pure : OSTaskChangePrio_partial_solve_wit_72_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_72_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_72 : OSTaskChangePrio_partial_solve_wit_72.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_72, OSTaskChangePrio_partial_solve_wit_72_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_73_pure : OSTaskChangePrio_partial_solve_wit_73_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_73_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_73 : OSTaskChangePrio_partial_solve_wit_73.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_73, OSTaskChangePrio_partial_solve_wit_73_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_74_pure : OSTaskChangePrio_partial_solve_wit_74_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_74_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_74 : OSTaskChangePrio_partial_solve_wit_74.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_74, OSTaskChangePrio_partial_solve_wit_74_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_75_pure : OSTaskChangePrio_partial_solve_wit_75_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_75_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_75 : OSTaskChangePrio_partial_solve_wit_75.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_75, OSTaskChangePrio_partial_solve_wit_75_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_76_pure : OSTaskChangePrio_partial_solve_wit_76_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_76_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_76 : OSTaskChangePrio_partial_solve_wit_76.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_76, OSTaskChangePrio_partial_solve_wit_76_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_77_pure : OSTaskChangePrio_partial_solve_wit_77_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_77_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_77 : OSTaskChangePrio_partial_solve_wit_77.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_77, OSTaskChangePrio_partial_solve_wit_77_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_78_pure : OSTaskChangePrio_partial_solve_wit_78_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_78_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_78 : OSTaskChangePrio_partial_solve_wit_78.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_78, OSTaskChangePrio_partial_solve_wit_78_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_79 : OSTaskChangePrio_partial_solve_wit_79.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_79, OSTaskChangePrio_partial_solve_wit_79_aux; intro H_pure;
    intros.
    assert (Hrunning : task_change_prio_running restored = 1).
    { unfold task_change_prio_running in *.
      destruct (isRunning (SchedState restored)); [reflexivity|].
      cbv [unsigned_last_nbits] in PreH1; discriminate. }
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_80 : OSTaskChangePrio_partial_solve_wit_80.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_80, OSTaskChangePrio_partial_solve_wit_80_aux; intro H_pure;
    intros.
    assert (Hrunning : task_change_prio_running restored = 1).
    { unfold task_change_prio_running in *.
      destruct (isRunning (SchedState restored)); [reflexivity|].
      cbv [unsigned_last_nbits] in PreH1; discriminate. }
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_81_pure : OSTaskChangePrio_partial_solve_wit_81_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_81_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_81 : OSTaskChangePrio_partial_solve_wit_81.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_81, OSTaskChangePrio_partial_solve_wit_81_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_82_pure : OSTaskChangePrio_partial_solve_wit_82_pure.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_82_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskChangePrio_partial_solve_wit_82 : OSTaskChangePrio_partial_solve_wit_82.
Proof.
  unfold OSTaskChangePrio_partial_solve_wit_82, OSTaskChangePrio_partial_solve_wit_82_aux; qcp_t_split_subst_cancel.
Qed.

