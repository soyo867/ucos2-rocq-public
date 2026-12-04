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
From Ucos2Verify.VC.code.queue Require Import q_pend_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.queue.spec.q_pend_api_spec.
From MonadLib Require Import Monad.
From MonadLib.StateRelMonad Require Export StateRelBasic safeexec_lib.
Import Monad MonadNotation UCOS2_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope monad_scope.
Local Open Scope sac.
Require Ucos2Verify.VC.code.queue.spec.q_accept_proof_helpers.
Require Ucos2Verify.VC.code.queue.spec.q_query_proof_helpers.
Require Ucos2Verify.VC.code.sched.spec.kernel_stack_call_resource_spec.
Require Ucos2Verify.VC.code.task.spec.task_tcb_init_stack_call_spec.
Require Ucos2Verify.lib.task Ucos2Verify.lib.task_storage.
Require Ucos2Verify.VC.code.task.spec.task_create_continuation_sched_spec.
Require Ucos2Verify.VC.code.sched.spec.kernel_continuation_world_spec.
Require Ucos2Verify.VC.code.task.spec.task_create_continuation_spec.
Import Ucos2Verify.VC.code.queue.spec.q_accept_proof_helpers.
Import Ucos2Verify.VC.code.queue.spec.q_query_proof_helpers.
Import Ucos2Verify.VC.code.sched.spec.kernel_stack_call_resource_spec.
Import Ucos2Verify.VC.code.task.spec.task_tcb_init_stack_call_spec.
Import Ucos2Verify.lib.task Ucos2Verify.lib.task_storage.
Import Ucos2Verify.VC.code.task.spec.task_create_continuation_sched_spec.
Import Ucos2Verify.VC.code.sched.spec.kernel_continuation_world_spec.
Import Ucos2Verify.VC.code.task.spec.task_create_continuation_spec.
Import TaskStateDef.
Local Open Scope Z_scope.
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

Local Ltac qcp_spatial_finish :=
  first [
    solve [apply derivable1_refl]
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

Lemma proof_of_OSQPend_safety_wit_1 : OSQPend_safety_wit_1.
Proof.
  unfold OSQPend_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_2 : OSQPend_safety_wit_2.
Proof.
  unfold OSQPend_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_3 : OSQPend_safety_wit_3.
Proof.
  unfold OSQPend_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_4 : OSQPend_safety_wit_4.
Proof.
  unfold OSQPend_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_5 : OSQPend_safety_wit_5.
Proof.
  unfold OSQPend_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_6 : OSQPend_safety_wit_6.
Proof.
  unfold OSQPend_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_7 : OSQPend_safety_wit_7.
Proof.
  unfold OSQPend_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_8 : OSQPend_safety_wit_8.
Proof.
  unfold OSQPend_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_9 : OSQPend_safety_wit_9.
Proof.
  unfold OSQPend_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_10 : OSQPend_safety_wit_10.
Proof.
  unfold OSQPend_safety_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_11 : OSQPend_safety_wit_11.
Proof.
  unfold OSQPend_safety_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_12 : OSQPend_safety_wit_12.
Proof.
  unfold OSQPend_safety_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_13 : OSQPend_safety_wit_13.
Proof.
  unfold OSQPend_safety_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_14 : OSQPend_safety_wit_14.
Proof.
  unfold OSQPend_safety_wit_14; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_15 : OSQPend_safety_wit_15.
Proof.
  unfold OSQPend_safety_wit_15; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_16 : OSQPend_safety_wit_16.
Proof.
  unfold OSQPend_safety_wit_16; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_17 : OSQPend_safety_wit_17.
Proof.
  unfold OSQPend_safety_wit_17; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_18 : OSQPend_safety_wit_18.
Proof.
  unfold OSQPend_safety_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_safety_wit_19 : OSQPend_safety_wit_19.
Proof.
  unfold OSQPend_safety_wit_19; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_entail_wit_5_3 : OSQPend_entail_wit_5_3.
Proof.
  unfold OSQPend_entail_wit_5_3.
  intros.
  Exists 10 cleaning_2 resume_tid_2 cleaned_node resumed_2 resume_entry_2.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           rewrite PreH61;
           try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQPend_entail_wit_5_4 : OSQPend_entail_wit_5_4.
Proof.
  unfold OSQPend_entail_wit_5_4.
  intros.
  Exists 10 cleaning_2 resume_tid_2 cleaned_node resumed_2 resume_entry_2.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ =>
           rewrite PreH61;
           try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_1_pure : OSQPend_partial_solve_wit_1_pure.
Proof.
  unfold OSQPend_partial_solve_wit_1_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_1 : OSQPend_partial_solve_wit_1.
Proof.
  unfold OSQPend_partial_solve_wit_1, OSQPend_partial_solve_wit_1_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_2_pure : OSQPend_partial_solve_wit_2_pure.
Proof.
  unfold OSQPend_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_2 : OSQPend_partial_solve_wit_2.
Proof.
  unfold OSQPend_partial_solve_wit_2, OSQPend_partial_solve_wit_2_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_3_pure : OSQPend_partial_solve_wit_3_pure.
Proof.
  unfold OSQPend_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_3 : OSQPend_partial_solve_wit_3.
Proof.
  unfold OSQPend_partial_solve_wit_3, OSQPend_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_4 : OSQPend_partial_solve_wit_4.
Proof.
  unfold OSQPend_partial_solve_wit_4; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_5_pure : OSQPend_partial_solve_wit_5_pure.
Proof.
  unfold OSQPend_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_5 : OSQPend_partial_solve_wit_5.
Proof.
  unfold OSQPend_partial_solve_wit_5, OSQPend_partial_solve_wit_5_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_6_pure : OSQPend_partial_solve_wit_6_pure.
Proof.
  unfold OSQPend_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_6 : OSQPend_partial_solve_wit_6.
Proof.
  unfold OSQPend_partial_solve_wit_6, OSQPend_partial_solve_wit_6_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_7_pure : OSQPend_partial_solve_wit_7_pure.
Proof.
  unfold OSQPend_partial_solve_wit_7_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_7 : OSQPend_partial_solve_wit_7.
Proof.
  unfold OSQPend_partial_solve_wit_7, OSQPend_partial_solve_wit_7_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_8 : OSQPend_partial_solve_wit_8.
Proof.
  unfold OSQPend_partial_solve_wit_8; qcp_t_split_entail.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_9 : OSQPend_partial_solve_wit_9.
Proof.
  unfold OSQPend_partial_solve_wit_9, OSQPend_partial_solve_wit_9_aux.
  intros _; intros.
  assert (Hout : queue_out_addr q + 4 = q_accept_next_out q).
  {
    unfold q_accept_next_out, Ucos2Verify.lib.event.sizeof_ptr.
    destruct (Z.eqb (queue_out_addr q + 4) (queue_end_addr q)) eqn:Hwrap.
    - apply Z.eqb_eq in Hwrap; lia.
    - reflexivity.
  }
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ exact Hout | assumption | reflexivity | lia ]
       | |- _ |-- _ => rewrite Hout, <- PreH2; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_10 : OSQPend_partial_solve_wit_10.
Proof.
  unfold OSQPend_partial_solve_wit_10, OSQPend_partial_solve_wit_10_aux.
  intros _; intros.
  assert (Hout : qStart q = q_accept_next_out q).
  {
    unfold q_accept_next_out, Ucos2Verify.lib.event.sizeof_ptr.
    destruct (Z.eqb (queue_out_addr q + 4) (queue_end_addr q)) eqn:Hwrap.
    - reflexivity.
    - apply Z.eqb_neq in Hwrap; lia.
  }
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ exact Hout | assumption | reflexivity | lia ]
       | |- _ |-- _ => rewrite Hout, <- PreH2; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_11_pure : OSQPend_partial_solve_wit_11_pure.
Proof.
  unfold OSQPend_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_11 : OSQPend_partial_solve_wit_11.
Proof.
  unfold OSQPend_partial_solve_wit_11, OSQPend_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_12_pure : OSQPend_partial_solve_wit_12_pure.
Proof.
  unfold OSQPend_partial_solve_wit_12_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_12 : OSQPend_partial_solve_wit_12.
Proof.
  unfold OSQPend_partial_solve_wit_12, OSQPend_partial_solve_wit_12_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_13_pure : OSQPend_partial_solve_wit_13_pure.
Proof.
  unfold OSQPend_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_13 : OSQPend_partial_solve_wit_13.
Proof.
  unfold OSQPend_partial_solve_wit_13, OSQPend_partial_solve_wit_13_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_14_pure : OSQPend_partial_solve_wit_14_pure.
Proof.
  unfold OSQPend_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_14 : OSQPend_partial_solve_wit_14.
Proof.
  unfold OSQPend_partial_solve_wit_14, OSQPend_partial_solve_wit_14_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_15 : OSQPend_partial_solve_wit_15.
Proof.
  unfold OSQPend_partial_solve_wit_15, OSQPend_partial_solve_wit_15_aux; intro H_pure; intros.
    pre_process.
    match goal with H : os_sched_global_addresses _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      pose proof H as [_ [_ [_ [_ [_ [_ [_ [_ [Hgrp Htbl]]]]]]]]] end.
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_16_pure : OSQPend_partial_solve_wit_16_pure.
Proof.
  unfold OSQPend_partial_solve_wit_16_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_16 : OSQPend_partial_solve_wit_16.
Proof.
  unfold OSQPend_partial_solve_wit_16, OSQPend_partial_solve_wit_16_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_17_pure : OSQPend_partial_solve_wit_17_pure.
Proof.
  unfold OSQPend_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_17 : OSQPend_partial_solve_wit_17.
Proof.
  unfold OSQPend_partial_solve_wit_17, OSQPend_partial_solve_wit_17_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_18_pure : OSQPend_partial_solve_wit_18_pure.
Proof.
  unfold OSQPend_partial_solve_wit_18_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_18 : OSQPend_partial_solve_wit_18.
Proof.
  unfold OSQPend_partial_solve_wit_18, OSQPend_partial_solve_wit_18_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_19_pure : OSQPend_partial_solve_wit_19_pure.
Proof.
  unfold OSQPend_partial_solve_wit_19_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_19 : OSQPend_partial_solve_wit_19.
Proof.
  unfold OSQPend_partial_solve_wit_19, OSQPend_partial_solve_wit_19_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_20_pure : OSQPend_partial_solve_wit_20_pure.
Proof.
  unfold OSQPend_partial_solve_wit_20_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_20 : OSQPend_partial_solve_wit_20.
Proof.
  unfold OSQPend_partial_solve_wit_20, OSQPend_partial_solve_wit_20_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_21 : OSQPend_partial_solve_wit_21.
Proof.
  unfold OSQPend_partial_solve_wit_21; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_22_pure : OSQPend_partial_solve_wit_22_pure.
Proof.
  unfold OSQPend_partial_solve_wit_22_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_22 : OSQPend_partial_solve_wit_22.
Proof.
  unfold OSQPend_partial_solve_wit_22, OSQPend_partial_solve_wit_22_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_23_pure : OSQPend_partial_solve_wit_23_pure.
Proof.
  unfold OSQPend_partial_solve_wit_23_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_23 : OSQPend_partial_solve_wit_23.
Proof.
  unfold OSQPend_partial_solve_wit_23, OSQPend_partial_solve_wit_23_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_24_pure : OSQPend_partial_solve_wit_24_pure.
Proof.
  unfold OSQPend_partial_solve_wit_24_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_24 : OSQPend_partial_solve_wit_24.
Proof.
  unfold OSQPend_partial_solve_wit_24, OSQPend_partial_solve_wit_24_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_25 : OSQPend_partial_solve_wit_25.
Proof.
  unfold OSQPend_partial_solve_wit_25; qcp_t15_fast.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_26 : OSQPend_partial_solve_wit_26.
Proof.
  unfold OSQPend_partial_solve_wit_26; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_27_pure : OSQPend_partial_solve_wit_27_pure.
Proof.
  unfold OSQPend_partial_solve_wit_27_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_27 : OSQPend_partial_solve_wit_27.
Proof.
  unfold OSQPend_partial_solve_wit_27, OSQPend_partial_solve_wit_27_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_28_pure : OSQPend_partial_solve_wit_28_pure.
Proof.
  unfold OSQPend_partial_solve_wit_28_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_28 : OSQPend_partial_solve_wit_28.
Proof.
  unfold OSQPend_partial_solve_wit_28, OSQPend_partial_solve_wit_28_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_29_pure : OSQPend_partial_solve_wit_29_pure.
Proof.
  unfold OSQPend_partial_solve_wit_29_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_29 : OSQPend_partial_solve_wit_29.
Proof.
  unfold OSQPend_partial_solve_wit_29, OSQPend_partial_solve_wit_29_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_30_pure : OSQPend_partial_solve_wit_30_pure.
Proof.
  unfold OSQPend_partial_solve_wit_30_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQPend_partial_solve_wit_30 : OSQPend_partial_solve_wit_30.
Proof.
  unfold OSQPend_partial_solve_wit_30, OSQPend_partial_solve_wit_30_aux; qcp_t_split_cancel.
Qed.

