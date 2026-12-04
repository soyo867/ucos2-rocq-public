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
From Ucos2Verify.VC.code.task Require Import task_del_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.task.spec.task_del_api_spec Ucos2Verify.VC.code.sched.spec.sched_continuation_history_spec.
Require Import Ucos2Verify.lib.ucos2_verify_state_def Ucos2Verify.lib.stable_glob_vars Ucos2Verify.lib.ucos2_verify_inv Ucos2Verify.lib.ucos2_rules_lib Ucos2Verify.lib.task Ucos2Verify.lib.task_storage Ucos2Verify.lib.task_retirement Ucos2Verify.lib.interrupt Ucos2Verify.lib.kernel_program_storage.
Require Import Ucos2Verify.VC.code.sched.spec.sched_spec Ucos2Verify.VC.code.sched.spec.kernel_call_save_heap_spec Ucos2Verify.VC.code.task.spec.task_tcb_init_stack_interface_spec.
Import TaskStateDef SchedStateDef UCOS2_C_Rules ListNotations.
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
Local Ltac qcp_extract_store_ranges :=
  repeat match goal with
  | |- ?P |-- _ =>
      match P with
      | context[store_uchar ?p ?v] =>
          match goal with
          | _ : 0 <= v, _ : v <= Byte.max_unsigned |- _ => fail 1
          | _ : 0 <= v <= Byte.max_unsigned |- _ => fail 1
          | _ => prop_apply (store_uchar_range p v); Intros
          end
      | context[store_ushort ?p ?v] =>
          match goal with
          | _ : 0 <= v, _ : v <= 65535 |- _ => fail 1
          | _ : 0 <= v <= 65535 |- _ => fail 1
          | _ => prop_apply (store_ushort_range p v); Intros
          end
      | context[store_uint ?p ?v] =>
          match goal with
          | _ : 0 <= v, _ : v <= Int.max_unsigned |- _ => fail 1
          | _ : 0 <= v <= Int.max_unsigned |- _ => fail 1
          | _ => prop_apply (store_uint_range p v); Intros
          end
      | context[store_int ?p ?v] =>
          match goal with
          | _ : Int.min_signed <= v, _ : v <= Int.max_signed |- _ => fail 1
          | _ : Int.min_signed <= v <= Int.max_signed |- _ => fail 1
          | _ => prop_apply (store_int_range p v); Intros
          end
      | context[store_char ?p ?v] =>
          match goal with
          | _ : Byte.min_signed <= v, _ : v <= Byte.max_signed |- _ => fail 1
          | _ : Byte.min_signed <= v <= Byte.max_signed |- _ => fail 1
          | _ => prop_apply (store_char_range p v); Intros
          end
      | context[store_short ?p ?v] =>
          match goal with
          | _ : -32768 <= v, _ : v <= 32767 |- _ => fail 1
          | _ : -32768 <= v <= 32767 |- _ => fail 1
          | _ => prop_apply (store_short_range p v); Intros
          end
      end
  end.

Local Ltac qcp_unfold_bounds :=
  try (unfold unsigned_last_nbits, signed_last_nbits,
              Byte.max_unsigned, Byte.min_signed, Byte.max_signed,
              Int.max_unsigned, Int.min_signed, Int.max_signed in *);
  try (rewrite Z.rem_mod_nonneg in * by lia);
  try (rewrite Z.mod_small in * by lia).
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
Local Ltac qcp_t_bounds_nbits :=
  intros;
  try poly_store_unfold;
  try qcp_extract_store_ranges;
  qcp_unfold_bounds;
  try subst;
  qcp_split_andp;
  match goal with
  | |- _ |-- “ _ ” => apply dump_spatial_left; qcp_unfold_bounds; qcp_pure_nia
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ =>
      first [
        solve [try sepcon_assoc_change; sepcon_cancel]
      | solve [entailer!; try (qcp_unfold_bounds; qcp_pure_nia)]
      ]
  end.

Lemma proof_of_OSTaskDel_safety_wit_1 : OSTaskDel_safety_wit_1.
Proof.
  unfold OSTaskDel_safety_wit_1; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_2 : OSTaskDel_safety_wit_2.
Proof.
  unfold OSTaskDel_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_3 : OSTaskDel_safety_wit_3.
Proof.
  unfold OSTaskDel_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_4 : OSTaskDel_safety_wit_4.
Proof.
  unfold OSTaskDel_safety_wit_4; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_5 : OSTaskDel_safety_wit_5.
Proof.
  unfold OSTaskDel_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_6 : OSTaskDel_safety_wit_6.
Proof.
  unfold OSTaskDel_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_7 : OSTaskDel_safety_wit_7.
Proof.
  unfold OSTaskDel_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_8 : OSTaskDel_safety_wit_8.
Proof.
  unfold OSTaskDel_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_9 : OSTaskDel_safety_wit_9.
Proof.
  unfold OSTaskDel_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_10 : OSTaskDel_safety_wit_10.
Proof.
  unfold OSTaskDel_safety_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_11 : OSTaskDel_safety_wit_11.
Proof.
  unfold OSTaskDel_safety_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_12 : OSTaskDel_safety_wit_12.
Proof.
  unfold OSTaskDel_safety_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_13 : OSTaskDel_safety_wit_13.
Proof.
  unfold OSTaskDel_safety_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_14 : OSTaskDel_safety_wit_14.
Proof.
  unfold OSTaskDel_safety_wit_14; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_15 : OSTaskDel_safety_wit_15.
Proof.
  unfold OSTaskDel_safety_wit_15; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_16 : OSTaskDel_safety_wit_16.
Proof.
  unfold OSTaskDel_safety_wit_16; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_17 : OSTaskDel_safety_wit_17.
Proof.
  unfold OSTaskDel_safety_wit_17; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_18 : OSTaskDel_safety_wit_18.
Proof.
  unfold OSTaskDel_safety_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_19 : OSTaskDel_safety_wit_19.
Proof.
  unfold OSTaskDel_safety_wit_19; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_20 : OSTaskDel_safety_wit_20.
Proof.
  unfold OSTaskDel_safety_wit_20; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_21 : OSTaskDel_safety_wit_21.
Proof.
  unfold OSTaskDel_safety_wit_21; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_22 : OSTaskDel_safety_wit_22.
Proof.
  unfold OSTaskDel_safety_wit_22; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_23 : OSTaskDel_safety_wit_23.
Proof.
  unfold OSTaskDel_safety_wit_23; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_24 : OSTaskDel_safety_wit_24.
Proof.
  unfold OSTaskDel_safety_wit_24; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_25 : OSTaskDel_safety_wit_25.
Proof.
  unfold OSTaskDel_safety_wit_25; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_26 : OSTaskDel_safety_wit_26.
Proof.
  unfold OSTaskDel_safety_wit_26; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_27 : OSTaskDel_safety_wit_27.
Proof.
  unfold OSTaskDel_safety_wit_27; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_28 : OSTaskDel_safety_wit_28.
Proof.
  unfold OSTaskDel_safety_wit_28; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_29 : OSTaskDel_safety_wit_29.
Proof.
  unfold OSTaskDel_safety_wit_29; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_30 : OSTaskDel_safety_wit_30.
Proof.
  unfold OSTaskDel_safety_wit_30; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_31 : OSTaskDel_safety_wit_31.
Proof.
  unfold OSTaskDel_safety_wit_31; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_32 : OSTaskDel_safety_wit_32.
Proof.
  unfold OSTaskDel_safety_wit_32; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_33 : OSTaskDel_safety_wit_33.
Proof.
  unfold OSTaskDel_safety_wit_33; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_34 : OSTaskDel_safety_wit_34.
Proof.
  unfold OSTaskDel_safety_wit_34; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_35 : OSTaskDel_safety_wit_35.
Proof.
  unfold OSTaskDel_safety_wit_35; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_36 : OSTaskDel_safety_wit_36.
Proof.
  unfold OSTaskDel_safety_wit_36; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_37 : OSTaskDel_safety_wit_37.
Proof.
  unfold OSTaskDel_safety_wit_37; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_38 : OSTaskDel_safety_wit_38.
Proof.
  unfold OSTaskDel_safety_wit_38; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_39 : OSTaskDel_safety_wit_39.
Proof.
  unfold OSTaskDel_safety_wit_39; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_40 : OSTaskDel_safety_wit_40.
Proof.
  unfold OSTaskDel_safety_wit_40; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_41 : OSTaskDel_safety_wit_41.
Proof.
  unfold OSTaskDel_safety_wit_41; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_42 : OSTaskDel_safety_wit_42.
Proof.
  unfold OSTaskDel_safety_wit_42; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_43 : OSTaskDel_safety_wit_43.
Proof.
  unfold OSTaskDel_safety_wit_43; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_44 : OSTaskDel_safety_wit_44.
Proof.
  unfold OSTaskDel_safety_wit_44; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_45 : OSTaskDel_safety_wit_45.
Proof.
  unfold OSTaskDel_safety_wit_45; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_safety_wit_46 : OSTaskDel_safety_wit_46.
Proof.
  unfold OSTaskDel_safety_wit_46; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_1_1 : OSTaskDel_entail_wit_1_1.
Proof.
  unfold OSTaskDel_entail_wit_1_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_1_2 : OSTaskDel_entail_wit_1_2.
Proof.
  unfold OSTaskDel_entail_wit_1_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_1_3 : OSTaskDel_entail_wit_1_3.
Proof.
  unfold OSTaskDel_entail_wit_1_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_1_4 : OSTaskDel_entail_wit_1_4.
Proof.
  unfold OSTaskDel_entail_wit_1_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_1_5 : OSTaskDel_entail_wit_1_5.
Proof.
  unfold OSTaskDel_entail_wit_1_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_1_6 : OSTaskDel_entail_wit_1_6.
Proof.
  unfold OSTaskDel_entail_wit_1_6; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_entail_wit_2_1 : OSTaskDel_entail_wit_2_1.
Proof.
  unfold OSTaskDel_entail_wit_2_1; intros.
  qcp_peel_pure.
  apply derivable1_sepcon_mono; [| apply derivable1_refl].
  apply derivable1_sepcon_mono; [apply derivable1_refl | apply store_ptr_undef_store_ptr].
Qed.

Lemma proof_of_OSTaskDel_return_wit_1 : OSTaskDel_return_wit_1.
Proof.
  unfold OSTaskDel_return_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_return_wit_2 : OSTaskDel_return_wit_2.
Proof.
  unfold OSTaskDel_return_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_return_wit_3 : OSTaskDel_return_wit_3.
Proof.
  unfold OSTaskDel_return_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_return_wit_4 : OSTaskDel_return_wit_4.
Proof.
  unfold OSTaskDel_return_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_return_wit_5 : OSTaskDel_return_wit_5.
Proof.
  unfold OSTaskDel_return_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_return_wit_6 : OSTaskDel_return_wit_6.
Proof.
  unfold OSTaskDel_return_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_1_pure : OSTaskDel_partial_solve_wit_1_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_1_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_1 : OSTaskDel_partial_solve_wit_1.
Proof.
  unfold OSTaskDel_partial_solve_wit_1, OSTaskDel_partial_solve_wit_1_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_2 : OSTaskDel_partial_solve_wit_2.
Proof.
  unfold OSTaskDel_partial_solve_wit_2, OSTaskDel_partial_solve_wit_2_aux; intros _; intros.
  eapply (qcp_extract_prop_left (task_delete_prefix_passed sg requested initial)).
  { prop_apply (store_uchar_range ( &( "OSIntNesting" ) ) (task_delete_ints initial)); Intros.
    change (0 <= task_delete_ints initial <= 255) in H.
    rewrite (unsigned_last_nbits_eq (task_delete_ints initial) 32 ltac:(change (0 <= (task_delete_ints initial) < 4294967296); lia)) in PreH3.
    pose proof (task_delete_focus_reassemble
      (task_delete_uchar_cell ( &( "OSIntNesting" ) ) (task_delete_ints initial))
      (task_delete_entry environment critical saved_local completed sg requested call mask initial))
      as Hentry.
    unfold task_delete_uchar_cell in Hentry; sep_apply Hentry.
    prop_apply (task_delete_entry_profile_and_priority__prefix_and_error_returns
      environment critical saved_local completed sg requested call mask initial); Intros.
    assert (Hstatic : task_delete_static_profile sg) by tauto.
    assert (Hrequested : 0 <= requested <= 255) by tauto.
    assert (Hpriority : 0 <= prio_pre <= 255) by lia.
    rewrite (unsigned_last_nbits_eq prio_pre 32 ltac:(change (0 <= prio_pre < 4294967296); lia)) in PreH1.
    apply dump_spatial_left.
    unfold task_delete_prefix_passed.
    rewrite task_delete_prefix_error_selected_profile__prefix_and_error_returns by exact Hstatic.
    assert (Hzero : initial.(IntrState).(intNesting) = 0)
      by (unfold task_delete_ints in H, PreH3; lia).
    rewrite Hzero; cbn.
    rewrite (proj2 (Z.eqb_neq requested 63) ltac:(lia)),
      (proj2 (Z.leb_gt 63 requested) ltac:(lia)); reflexivity. }
  intro Hprefix.
  assert (Hprefix2 : task_delete_prefix_passed sg prio_pre initial)
    by (rewrite PreH5; exact Hprefix).
  qcp_peel_pure; apply derivable1_refl.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_3 : OSTaskDel_partial_solve_wit_3.
Proof.
  unfold OSTaskDel_partial_solve_wit_3, OSTaskDel_partial_solve_wit_3_aux; intros _; intros.
  eapply (qcp_extract_prop_left (task_delete_prefix_passed sg requested initial)).
  { prop_apply (store_uchar_range ( &( "OSIntNesting" ) ) (task_delete_ints initial)); Intros.
    change (0 <= task_delete_ints initial <= 255) in H.
    rewrite (unsigned_last_nbits_eq (task_delete_ints initial) 32 ltac:(change (0 <= (task_delete_ints initial) < 4294967296); lia)) in PreH4.
    pose proof (task_delete_focus_reassemble
      (task_delete_uchar_cell ( &( "OSIntNesting" ) ) (task_delete_ints initial))
      (task_delete_entry environment critical saved_local completed sg requested call mask initial))
      as Hentry.
    unfold task_delete_uchar_cell in Hentry; sep_apply Hentry.
    prop_apply (task_delete_entry_profile_and_priority__prefix_and_error_returns
      environment critical saved_local completed sg requested call mask initial); Intros.
    assert (Hstatic : task_delete_static_profile sg) by tauto.
    assert (Hrequested : 0 <= requested <= 255) by tauto.
    assert (Hpriority : 0 <= prio_pre <= 255) by lia.
    rewrite (unsigned_last_nbits_eq prio_pre 32 ltac:(change (0 <= prio_pre < 4294967296); lia)) in PreH1.
    apply dump_spatial_left.
    unfold task_delete_prefix_passed.
    rewrite task_delete_prefix_error_selected_profile__prefix_and_error_returns by exact Hstatic.
    assert (Hzero : initial.(IntrState).(intNesting) = 0)
      by (unfold task_delete_ints in H, PreH4; lia).
    rewrite Hzero; cbn.
    assert (Hself : requested = 255) by lia.
    rewrite Hself; reflexivity. }
  intro Hprefix.
  assert (Hprefix2 : task_delete_prefix_passed sg prio_pre initial)
    by (rewrite PreH6; exact Hprefix).
  qcp_peel_pure; apply derivable1_refl.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_4_pure : OSTaskDel_partial_solve_wit_4_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_4_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_4 : OSTaskDel_partial_solve_wit_4.
Proof.
  unfold OSTaskDel_partial_solve_wit_4, OSTaskDel_partial_solve_wit_4_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_5_pure : OSTaskDel_partial_solve_wit_5_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_5 : OSTaskDel_partial_solve_wit_5.
Proof.
  unfold OSTaskDel_partial_solve_wit_5, OSTaskDel_partial_solve_wit_5_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_6 : OSTaskDel_partial_solve_wit_6.
Proof.
  unfold OSTaskDel_partial_solve_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_7 : OSTaskDel_partial_solve_wit_7.
Proof.
  unfold OSTaskDel_partial_solve_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_8_pure : OSTaskDel_partial_solve_wit_8_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_8_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_8 : OSTaskDel_partial_solve_wit_8.
Proof.
  unfold OSTaskDel_partial_solve_wit_8, OSTaskDel_partial_solve_wit_8_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_9_pure : OSTaskDel_partial_solve_wit_9_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_9_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_9 : OSTaskDel_partial_solve_wit_9.
Proof.
  unfold OSTaskDel_partial_solve_wit_9, OSTaskDel_partial_solve_wit_9_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_10_pure : OSTaskDel_partial_solve_wit_10_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_10 : OSTaskDel_partial_solve_wit_10.
Proof.
  unfold OSTaskDel_partial_solve_wit_10, OSTaskDel_partial_solve_wit_10_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_11_pure : OSTaskDel_partial_solve_wit_11_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_11 : OSTaskDel_partial_solve_wit_11.
Proof.
  unfold OSTaskDel_partial_solve_wit_11, OSTaskDel_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_12 : OSTaskDel_partial_solve_wit_12.
Proof.
  unfold OSTaskDel_partial_solve_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_13 : OSTaskDel_partial_solve_wit_13.
Proof.
  unfold OSTaskDel_partial_solve_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_14 : OSTaskDel_partial_solve_wit_14.
Proof.
  unfold OSTaskDel_partial_solve_wit_14; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_15 : OSTaskDel_partial_solve_wit_15.
Proof.
  unfold OSTaskDel_partial_solve_wit_15, OSTaskDel_partial_solve_wit_15_aux; intro H_pure;
    intros; subst priority requested.
    assert (Hself : sg.(osPrioSelf) = 255).
    { destruct PreH6 as [Hprofile _].
      unfold selected_kernel_profile, valid_stable_glob_vars in Hprofile; tauto. }
    assert (Hselection : task_delete_selection sg prio_pre acquired.(TskState)
      acquired.(SchedState) prio_pre).
    { apply (proj2 (task_delete_selection_explicit sg prio_pre _ _ prio_pre
        ltac:(rewrite Hself; exact PreH2))); reflexivity. }
    pose proof (task_delete_lookup_selected_in_range sg prio_pre call initial current
      acquired prio_pre PreH3 Hselection) as Hrange.
    unfold task_delete_selected; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_16 : OSTaskDel_partial_solve_wit_16.
Proof.
  unfold OSTaskDel_partial_solve_wit_16, OSTaskDel_partial_solve_wit_16_aux; qcp_t_bounds_nbits.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_17 : OSTaskDel_partial_solve_wit_17.
Proof.
  unfold OSTaskDel_partial_solve_wit_17, OSTaskDel_partial_solve_wit_17_aux; intro H_pure;
    intros; subst priority.
    pose proof (task_delete_lookup_selected_in_range sg requested call initial current
      acquired caller_node.(curPrio) PreH6 (proj1 PreH2)) as Hrange.
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_18 : OSTaskDel_partial_solve_wit_18.
Proof.
  unfold OSTaskDel_partial_solve_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_19 : OSTaskDel_partial_solve_wit_19.
Proof.
  unfold OSTaskDel_partial_solve_wit_19; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_20 : OSTaskDel_partial_solve_wit_20.
Proof.
  unfold OSTaskDel_partial_solve_wit_20; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_21 : OSTaskDel_partial_solve_wit_21.
Proof.
  unfold OSTaskDel_partial_solve_wit_21; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_22 : OSTaskDel_partial_solve_wit_22.
Proof.
  unfold OSTaskDel_partial_solve_wit_22; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_23 : OSTaskDel_partial_solve_wit_23.
Proof.
  unfold OSTaskDel_partial_solve_wit_23; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_24_pure : OSTaskDel_partial_solve_wit_24_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_24_pure; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_24 : OSTaskDel_partial_solve_wit_24.
Proof.
  unfold OSTaskDel_partial_solve_wit_24, OSTaskDel_partial_solve_wit_24_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_25_pure : OSTaskDel_partial_solve_wit_25_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_25_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_25 : OSTaskDel_partial_solve_wit_25.
Proof.
  unfold OSTaskDel_partial_solve_wit_25, OSTaskDel_partial_solve_wit_25_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_26_pure : OSTaskDel_partial_solve_wit_26_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_26_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_26 : OSTaskDel_partial_solve_wit_26.
Proof.
  unfold OSTaskDel_partial_solve_wit_26, OSTaskDel_partial_solve_wit_26_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_27 : OSTaskDel_partial_solve_wit_27.
Proof.
  unfold OSTaskDel_partial_solve_wit_27; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_28 : OSTaskDel_partial_solve_wit_28.
Proof.
  unfold OSTaskDel_partial_solve_wit_28; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_29 : OSTaskDel_partial_solve_wit_29.
Proof.
  unfold OSTaskDel_partial_solve_wit_29; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_30_pure : OSTaskDel_partial_solve_wit_30_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_30_pure; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_30 : OSTaskDel_partial_solve_wit_30.
Proof.
  unfold OSTaskDel_partial_solve_wit_30, OSTaskDel_partial_solve_wit_30_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_31_pure : OSTaskDel_partial_solve_wit_31_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_31_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_31 : OSTaskDel_partial_solve_wit_31.
Proof.
  unfold OSTaskDel_partial_solve_wit_31, OSTaskDel_partial_solve_wit_31_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_32_pure : OSTaskDel_partial_solve_wit_32_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_32_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_32 : OSTaskDel_partial_solve_wit_32.
Proof.
  unfold OSTaskDel_partial_solve_wit_32, OSTaskDel_partial_solve_wit_32_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_33_pure : OSTaskDel_partial_solve_wit_33_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_33_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_33 : OSTaskDel_partial_solve_wit_33.
Proof.
  unfold OSTaskDel_partial_solve_wit_33, OSTaskDel_partial_solve_wit_33_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_34_pure : OSTaskDel_partial_solve_wit_34_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_34_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_34 : OSTaskDel_partial_solve_wit_34.
Proof.
  unfold OSTaskDel_partial_solve_wit_34, OSTaskDel_partial_solve_wit_34_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_35_pure : OSTaskDel_partial_solve_wit_35_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_35_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_35 : OSTaskDel_partial_solve_wit_35.
Proof.
  unfold OSTaskDel_partial_solve_wit_35, OSTaskDel_partial_solve_wit_35_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_36_pure : OSTaskDel_partial_solve_wit_36_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_36_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_36 : OSTaskDel_partial_solve_wit_36.
Proof.
  unfold OSTaskDel_partial_solve_wit_36, OSTaskDel_partial_solve_wit_36_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_37_pure : OSTaskDel_partial_solve_wit_37_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_37_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_37 : OSTaskDel_partial_solve_wit_37.
Proof.
  unfold OSTaskDel_partial_solve_wit_37, OSTaskDel_partial_solve_wit_37_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_38_pure : OSTaskDel_partial_solve_wit_38_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_38_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_38 : OSTaskDel_partial_solve_wit_38.
Proof.
  unfold OSTaskDel_partial_solve_wit_38, OSTaskDel_partial_solve_wit_38_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_39 : OSTaskDel_partial_solve_wit_39.
Proof.
  unfold OSTaskDel_partial_solve_wit_39, OSTaskDel_partial_solve_wit_39_aux; intro H_pure;
    intros.
    unfold event_task_remove_group, event_task_remove_cleared.
    apply Z.eqb_neq in PreH1; rewrite PreH1; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_40 : OSTaskDel_partial_solve_wit_40.
Proof.
  unfold OSTaskDel_partial_solve_wit_40, OSTaskDel_partial_solve_wit_40_aux; intro H_pure;
    intros.
    unfold event_task_remove_group, event_task_remove_cleared.
    apply Z.eqb_neq in PreH1; rewrite PreH1; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_41 : OSTaskDel_partial_solve_wit_41.
Proof.
  unfold OSTaskDel_partial_solve_wit_41, OSTaskDel_partial_solve_wit_41_aux; intro H_pure;
    intros.
    unfold event_task_remove_group, event_task_remove_cleared.
    apply Z.eqb_neq in PreH1; rewrite PreH1; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_42 : OSTaskDel_partial_solve_wit_42.
Proof.
  unfold OSTaskDel_partial_solve_wit_42, OSTaskDel_partial_solve_wit_42_aux; intro H_pure;
    intros.
    unfold event_task_remove_group, event_task_remove_cleared.
    rewrite PreH1; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_43 : OSTaskDel_partial_solve_wit_43.
Proof.
  unfold OSTaskDel_partial_solve_wit_43, OSTaskDel_partial_solve_wit_43_aux; intro H_pure;
    intros.
    unfold event_task_remove_group, event_task_remove_cleared.
    rewrite PreH1; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_44 : OSTaskDel_partial_solve_wit_44.
Proof.
  unfold OSTaskDel_partial_solve_wit_44, OSTaskDel_partial_solve_wit_44_aux; intro H_pure;
    intros.
    unfold event_task_remove_group, event_task_remove_cleared.
    rewrite PreH1; qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_45 : OSTaskDel_partial_solve_wit_45.
Proof.
  unfold OSTaskDel_partial_solve_wit_45; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_46 : OSTaskDel_partial_solve_wit_46.
Proof.
  unfold OSTaskDel_partial_solve_wit_46; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_47 : OSTaskDel_partial_solve_wit_47.
Proof.
  unfold OSTaskDel_partial_solve_wit_47; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_48 : OSTaskDel_partial_solve_wit_48.
Proof.
  unfold OSTaskDel_partial_solve_wit_48; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_49 : OSTaskDel_partial_solve_wit_49.
Proof.
  unfold OSTaskDel_partial_solve_wit_49; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_50 : OSTaskDel_partial_solve_wit_50.
Proof.
  unfold OSTaskDel_partial_solve_wit_50; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_51_pure : OSTaskDel_partial_solve_wit_51_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_51_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_51 : OSTaskDel_partial_solve_wit_51.
Proof.
  unfold OSTaskDel_partial_solve_wit_51, OSTaskDel_partial_solve_wit_51_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_52_pure : OSTaskDel_partial_solve_wit_52_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_52_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_52 : OSTaskDel_partial_solve_wit_52.
Proof.
  unfold OSTaskDel_partial_solve_wit_52, OSTaskDel_partial_solve_wit_52_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_53_pure : OSTaskDel_partial_solve_wit_53_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_53_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_53 : OSTaskDel_partial_solve_wit_53.
Proof.
  unfold OSTaskDel_partial_solve_wit_53, OSTaskDel_partial_solve_wit_53_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_54_pure : OSTaskDel_partial_solve_wit_54_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_54_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_54 : OSTaskDel_partial_solve_wit_54.
Proof.
  unfold OSTaskDel_partial_solve_wit_54, OSTaskDel_partial_solve_wit_54_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_55_pure : OSTaskDel_partial_solve_wit_55_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_55_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_55 : OSTaskDel_partial_solve_wit_55.
Proof.
  unfold OSTaskDel_partial_solve_wit_55, OSTaskDel_partial_solve_wit_55_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_56_pure : OSTaskDel_partial_solve_wit_56_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_56_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_56 : OSTaskDel_partial_solve_wit_56.
Proof.
  unfold OSTaskDel_partial_solve_wit_56, OSTaskDel_partial_solve_wit_56_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_57 : OSTaskDel_partial_solve_wit_57.
Proof.
  unfold OSTaskDel_partial_solve_wit_57; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_58 : OSTaskDel_partial_solve_wit_58.
Proof.
  unfold OSTaskDel_partial_solve_wit_58; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_59 : OSTaskDel_partial_solve_wit_59.
Proof.
  unfold OSTaskDel_partial_solve_wit_59; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_60 : OSTaskDel_partial_solve_wit_60.
Proof.
  unfold OSTaskDel_partial_solve_wit_60; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_61 : OSTaskDel_partial_solve_wit_61.
Proof.
  unfold OSTaskDel_partial_solve_wit_61; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_62 : OSTaskDel_partial_solve_wit_62.
Proof.
  unfold OSTaskDel_partial_solve_wit_62; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_63 : OSTaskDel_partial_solve_wit_63.
Proof.
  unfold OSTaskDel_partial_solve_wit_63; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_64 : OSTaskDel_partial_solve_wit_64.
Proof.
  unfold OSTaskDel_partial_solve_wit_64; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_65 : OSTaskDel_partial_solve_wit_65.
Proof.
  unfold OSTaskDel_partial_solve_wit_65; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_66 : OSTaskDel_partial_solve_wit_66.
Proof.
  unfold OSTaskDel_partial_solve_wit_66; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_67 : OSTaskDel_partial_solve_wit_67.
Proof.
  unfold OSTaskDel_partial_solve_wit_67; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_68 : OSTaskDel_partial_solve_wit_68.
Proof.
  unfold OSTaskDel_partial_solve_wit_68; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_69 : OSTaskDel_partial_solve_wit_69.
Proof.
  unfold OSTaskDel_partial_solve_wit_69; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_70_pure : OSTaskDel_partial_solve_wit_70_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_70_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_70 : OSTaskDel_partial_solve_wit_70.
Proof.
  unfold OSTaskDel_partial_solve_wit_70, OSTaskDel_partial_solve_wit_70_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_71_pure : OSTaskDel_partial_solve_wit_71_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_71_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_71 : OSTaskDel_partial_solve_wit_71.
Proof.
  unfold OSTaskDel_partial_solve_wit_71, OSTaskDel_partial_solve_wit_71_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_72 : OSTaskDel_partial_solve_wit_72.
Proof.
  unfold OSTaskDel_partial_solve_wit_72; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_73_pure : OSTaskDel_partial_solve_wit_73_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_73_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_73 : OSTaskDel_partial_solve_wit_73.
Proof.
  unfold OSTaskDel_partial_solve_wit_73, OSTaskDel_partial_solve_wit_73_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_74 : OSTaskDel_partial_solve_wit_74.
Proof.
  unfold OSTaskDel_partial_solve_wit_74, OSTaskDel_partial_solve_wit_74_aux; intro H_pure;
    intros.
    unfold task_delete_locks, task_delete_prepare_state, task_delete_lock_state.
    cbn [replace_IntrS IntrState lockNesting].
    assert (Htest : (lockNesting (IntrState flagged) <? 255)%Z = false).
    { apply Z.ltb_ge; unfold task_delete_locks in *; lia. }
    qcp_entailer_bridge; rewrite Htest; reflexivity.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_75 : OSTaskDel_partial_solve_wit_75.
Proof.
  unfold OSTaskDel_partial_solve_wit_75, OSTaskDel_partial_solve_wit_75_aux; intro H_pure;
    intros.
    unfold task_delete_locks, task_delete_prepare_state, task_delete_lock_state.
    cbn [replace_IntrS IntrState lockNesting].
    assert (Htest : (lockNesting (IntrState flagged) <? 255)%Z = true).
    { apply Z.ltb_lt; unfold task_delete_locks in *; lia. }
    qcp_entailer_bridge; rewrite Htest; reflexivity.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_76 : OSTaskDel_partial_solve_wit_76.
Proof.
  unfold OSTaskDel_partial_solve_wit_76; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_77_pure : OSTaskDel_partial_solve_wit_77_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_77_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_77 : OSTaskDel_partial_solve_wit_77.
Proof.
  unfold OSTaskDel_partial_solve_wit_77, OSTaskDel_partial_solve_wit_77_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_78_pure : OSTaskDel_partial_solve_wit_78_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_78_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_78 : OSTaskDel_partial_solve_wit_78.
Proof.
  unfold OSTaskDel_partial_solve_wit_78, OSTaskDel_partial_solve_wit_78_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_79 : OSTaskDel_partial_solve_wit_79.
Proof.
  unfold OSTaskDel_partial_solve_wit_79; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_80_pure : OSTaskDel_partial_solve_wit_80_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_80_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_80 : OSTaskDel_partial_solve_wit_80.
Proof.
  unfold OSTaskDel_partial_solve_wit_80, OSTaskDel_partial_solve_wit_80_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_81 : OSTaskDel_partial_solve_wit_81.
Proof.
  unfold OSTaskDel_partial_solve_wit_81; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_82_pure : OSTaskDel_partial_solve_wit_82_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_82_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_82 : OSTaskDel_partial_solve_wit_82.
Proof.
  unfold OSTaskDel_partial_solve_wit_82, OSTaskDel_partial_solve_wit_82_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_83_pure : OSTaskDel_partial_solve_wit_83_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_83_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_83 : OSTaskDel_partial_solve_wit_83.
Proof.
  unfold OSTaskDel_partial_solve_wit_83, OSTaskDel_partial_solve_wit_83_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_84 : OSTaskDel_partial_solve_wit_84.
Proof.
  unfold OSTaskDel_partial_solve_wit_84, OSTaskDel_partial_solve_wit_84_aux; intro H_pure;
    intros.
    unfold task_delete_locks in *.
    unfold task_delete_released, task_delete_release_state.
    cbn [replace_IntrS IntrState lockNesting].
    rewrite (proj2 (Z.ltb_ge _ _) PreH1), Bool.andb_false_r.
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_85 : OSTaskDel_partial_solve_wit_85.
Proof.
  unfold OSTaskDel_partial_solve_wit_85, OSTaskDel_partial_solve_wit_85_aux; intros _; intros.
  assert (Hlocks : task_delete_locks resumed = task_delete_locks (task_delete_released prepared resumed)).
  { unfold task_delete_added_value in PreH9, PreH1.
    destruct (task_delete_lock_added (IntrState prepared)) eqn:Hadded;
      destruct (task_delete_lock_added (IntrState flagged));
      cbn in PreH9, PreH1; try discriminate; try contradiction.
    unfold task_delete_locks, task_delete_released, task_delete_release_state.
    rewrite Hadded; reflexivity. }
  qcp_peel_pure; rewrite Hlocks; apply derivable1_refl.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_86 : OSTaskDel_partial_solve_wit_86.
Proof.
  unfold OSTaskDel_partial_solve_wit_86, OSTaskDel_partial_solve_wit_86_aux; intros _; intros.
  assert (Hlocks : task_delete_locks resumed - 1 = task_delete_locks (task_delete_released prepared resumed)).
  { unfold task_delete_added_value in PreH10, PreH2.
    destruct (task_delete_lock_added (IntrState prepared)) eqn:Hadded;
      destruct (task_delete_lock_added (IntrState flagged));
      cbn in PreH10, PreH2; try discriminate.
    unfold task_delete_locks in *.
    unfold task_delete_released, task_delete_release_state.
    rewrite Hadded; cbn [replace_IntrS IntrState lockNesting andb].
    rewrite (proj2 (Z.ltb_lt 0 resumed.(IntrState).(lockNesting)) ltac:(lia)); reflexivity. }
  qcp_peel_pure; rewrite Hlocks; apply derivable1_refl.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_87 : OSTaskDel_partial_solve_wit_87.
Proof.
  unfold OSTaskDel_partial_solve_wit_87; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_88 : OSTaskDel_partial_solve_wit_88.
Proof.
  unfold OSTaskDel_partial_solve_wit_88; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_89 : OSTaskDel_partial_solve_wit_89.
Proof.
  unfold OSTaskDel_partial_solve_wit_89; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_90_pure : OSTaskDel_partial_solve_wit_90_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_90_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_90 : OSTaskDel_partial_solve_wit_90.
Proof.
  unfold OSTaskDel_partial_solve_wit_90, OSTaskDel_partial_solve_wit_90_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_91_pure : OSTaskDel_partial_solve_wit_91_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_91_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_91 : OSTaskDel_partial_solve_wit_91.
Proof.
  unfold OSTaskDel_partial_solve_wit_91, OSTaskDel_partial_solve_wit_91_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_92_pure : OSTaskDel_partial_solve_wit_92_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_92_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_92 : OSTaskDel_partial_solve_wit_92.
Proof.
  unfold OSTaskDel_partial_solve_wit_92, OSTaskDel_partial_solve_wit_92_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_93_pure : OSTaskDel_partial_solve_wit_93_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_93_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_93 : OSTaskDel_partial_solve_wit_93.
Proof.
  unfold OSTaskDel_partial_solve_wit_93, OSTaskDel_partial_solve_wit_93_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_94_pure : OSTaskDel_partial_solve_wit_94_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_94_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_94 : OSTaskDel_partial_solve_wit_94.
Proof.
  unfold OSTaskDel_partial_solve_wit_94, OSTaskDel_partial_solve_wit_94_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_95_pure : OSTaskDel_partial_solve_wit_95_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_95_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_95 : OSTaskDel_partial_solve_wit_95.
Proof.
  unfold OSTaskDel_partial_solve_wit_95, OSTaskDel_partial_solve_wit_95_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_96_pure : OSTaskDel_partial_solve_wit_96_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_96_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_96 : OSTaskDel_partial_solve_wit_96.
Proof.
  unfold OSTaskDel_partial_solve_wit_96, OSTaskDel_partial_solve_wit_96_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_97_pure : OSTaskDel_partial_solve_wit_97_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_97_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_97 : OSTaskDel_partial_solve_wit_97.
Proof.
  unfold OSTaskDel_partial_solve_wit_97, OSTaskDel_partial_solve_wit_97_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_98_pure : OSTaskDel_partial_solve_wit_98_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_98_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_98 : OSTaskDel_partial_solve_wit_98.
Proof.
  unfold OSTaskDel_partial_solve_wit_98, OSTaskDel_partial_solve_wit_98_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_99_pure : OSTaskDel_partial_solve_wit_99_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_99_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_99 : OSTaskDel_partial_solve_wit_99.
Proof.
  unfold OSTaskDel_partial_solve_wit_99, OSTaskDel_partial_solve_wit_99_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_100_pure : OSTaskDel_partial_solve_wit_100_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_100_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_100 : OSTaskDel_partial_solve_wit_100.
Proof.
  unfold OSTaskDel_partial_solve_wit_100, OSTaskDel_partial_solve_wit_100_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_101_pure : OSTaskDel_partial_solve_wit_101_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_101_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_101 : OSTaskDel_partial_solve_wit_101.
Proof.
  unfold OSTaskDel_partial_solve_wit_101, OSTaskDel_partial_solve_wit_101_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_102_pure : OSTaskDel_partial_solve_wit_102_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_102_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_102 : OSTaskDel_partial_solve_wit_102.
Proof.
  unfold OSTaskDel_partial_solve_wit_102, OSTaskDel_partial_solve_wit_102_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_103_pure : OSTaskDel_partial_solve_wit_103_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_103_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_103 : OSTaskDel_partial_solve_wit_103.
Proof.
  unfold OSTaskDel_partial_solve_wit_103, OSTaskDel_partial_solve_wit_103_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_104_pure : OSTaskDel_partial_solve_wit_104_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_104_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_104 : OSTaskDel_partial_solve_wit_104.
Proof.
  unfold OSTaskDel_partial_solve_wit_104, OSTaskDel_partial_solve_wit_104_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_105 : OSTaskDel_partial_solve_wit_105.
Proof.
  unfold OSTaskDel_partial_solve_wit_105, OSTaskDel_partial_solve_wit_105_aux; intros _; intros.
  assert (Hcount : 0 < task_delete_count (task_delete_released prepared resumed)).
  { match goal with Hw : task_delete_window_history _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hw as [_ [_ [Hrely _]]] end.
     destruct Hrely as [_ [_ [Hvalid _]]].
     destruct Hvalid as [_ [Htasks [[Hprepared _] _]]].
     destruct Hprepared as [_ [resumed_node [Hnode _]]].
     change (0 < taskCount (TskState resumed)).
     eapply task_active_count_positive__byte_and_cut_observations;
       [exact (proj1 (proj2 Htasks)) | exact Hnode]. }
  assert (Hbyte : unsigned_last_nbits
    (task_delete_count (task_delete_released prepared resumed) - 1) 8 =
    Z.rem (task_delete_count (task_delete_released prepared resumed) - 1) 256).
  { unfold unsigned_last_nbits.
     rewrite Z.rem_mod_nonneg by lia; reflexivity. }
  assert (Hhead :
    task_delete_list_head sg (task_delete_released prepared resumed) =
    task_delete_list_head sg
      (task_delete_cut sg prepared resumed tid priority node (LitMap "?"%string))).
  { change (encode_task_link sg (tcbListHead (TskState resumed)) =
       encode_task_link sg
         (match prevTCB node with
          | None => nextTCB node | Some _ => tcbListHead (TskState resumed)
          end)).
     change (encode_task_link sg (prevTCB node) <> 0) in PreH1.
     destruct (prevTCB node); [reflexivity | contradiction]. }
  assert (Hlit : (LitMap "?"%string) + 0 * sizeof(CHAR) = LitMap "?"%string)
    by (change (sizeof(CHAR)) with 1; lia).
  qcp_peel_pure.
  rewrite Hbyte, Hhead, Hlit.
  sep_apply (GlobalStrings_merge LitMap "?"%string).
  try sepcon_assoc_change; sepcon_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_106 : OSTaskDel_partial_solve_wit_106.
Proof.
  unfold OSTaskDel_partial_solve_wit_106, OSTaskDel_partial_solve_wit_106_aux; intros _; intros.
  assert (Hcount : 0 < task_delete_count (task_delete_released prepared resumed)).
  { match goal with Hw : task_delete_window_history _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hw as [_ [_ [Hrely _]]] end.
     destruct Hrely as [_ [_ [Hvalid _]]].
     destruct Hvalid as [_ [Htasks [[Hprepared _] _]]].
     destruct Hprepared as [_ [resumed_node [Hnode _]]].
     change (0 < taskCount (TskState resumed)).
     eapply task_active_count_positive__byte_and_cut_observations;
       [exact (proj1 (proj2 Htasks)) | exact Hnode]. }
  assert (Hbyte : unsigned_last_nbits
    (task_delete_count (task_delete_released prepared resumed) - 1) 8 =
    Z.rem (task_delete_count (task_delete_released prepared resumed) - 1) 256).
  { unfold unsigned_last_nbits.
     rewrite Z.rem_mod_nonneg by lia; reflexivity. }
  assert (Hhead :
    task_delete_list_head sg (task_delete_released prepared resumed) =
    task_delete_list_head sg
      (task_delete_cut sg prepared resumed tid priority node (LitMap "?"%string))).
  { change (encode_task_link sg (tcbListHead (TskState resumed)) =
       encode_task_link sg
         (match prevTCB node with
          | None => nextTCB node | Some _ => tcbListHead (TskState resumed)
          end)).
     change (encode_task_link sg (prevTCB node) <> 0) in PreH1.
     destruct (prevTCB node); [reflexivity | contradiction]. }
  assert (Hlit : (LitMap "?"%string) + 0 * sizeof(CHAR) = LitMap "?"%string)
    by (change (sizeof(CHAR)) with 1; lia).
  qcp_peel_pure.
  rewrite Hbyte, Hhead, Hlit.
  sep_apply (GlobalStrings_merge LitMap "?"%string).
  try sepcon_assoc_change; sepcon_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_107 : OSTaskDel_partial_solve_wit_107.
Proof.
  unfold OSTaskDel_partial_solve_wit_107, OSTaskDel_partial_solve_wit_107_aux; intros _; intros.
  assert (Hcount : 0 < task_delete_count (task_delete_released prepared resumed)).
  { match goal with Hw : task_delete_window_history _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hw as [_ [_ [Hrely _]]] end.
     destruct Hrely as [_ [_ [Hvalid _]]].
     destruct Hvalid as [_ [Htasks [[Hprepared _] _]]].
     destruct Hprepared as [_ [resumed_node [Hnode _]]].
     change (0 < taskCount (TskState resumed)).
     eapply task_active_count_positive__byte_and_cut_observations;
       [exact (proj1 (proj2 Htasks)) | exact Hnode]. }
  assert (Hbyte : unsigned_last_nbits
    (task_delete_count (task_delete_released prepared resumed) - 1) 8 =
    Z.rem (task_delete_count (task_delete_released prepared resumed) - 1) 256).
  { unfold unsigned_last_nbits.
     rewrite Z.rem_mod_nonneg by lia; reflexivity. }
  assert (Hhead :
    task_delete_list_head sg (task_delete_released prepared resumed) =
    task_delete_list_head sg
      (task_delete_cut sg prepared resumed tid priority node (LitMap "?"%string))).
  { change (encode_task_link sg (tcbListHead (TskState resumed)) =
       encode_task_link sg
         (match prevTCB node with
          | None => nextTCB node | Some _ => tcbListHead (TskState resumed)
          end)).
     change (encode_task_link sg (prevTCB node) <> 0) in PreH1.
     destruct (prevTCB node); [reflexivity | contradiction]. }
  assert (Hlit : (LitMap "?"%string) + 0 * sizeof(CHAR) = LitMap "?"%string)
    by (change (sizeof(CHAR)) with 1; lia).
  qcp_peel_pure.
  rewrite Hbyte, Hhead, Hlit.
  sep_apply (GlobalStrings_merge LitMap "?"%string).
  try sepcon_assoc_change; sepcon_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_108 : OSTaskDel_partial_solve_wit_108.
Proof.
  unfold OSTaskDel_partial_solve_wit_108, OSTaskDel_partial_solve_wit_108_aux; intros _; intros.
  assert (Hcount : 0 < task_delete_count (task_delete_released prepared resumed)).
  { match goal with Hw : task_delete_window_history _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hw as [_ [_ [Hrely _]]] end.
     destruct Hrely as [_ [_ [Hvalid _]]].
     destruct Hvalid as [_ [Htasks [[Hprepared _] _]]].
     destruct Hprepared as [_ [resumed_node [Hnode _]]].
     change (0 < taskCount (TskState resumed)).
     eapply task_active_count_positive__byte_and_cut_observations;
       [exact (proj1 (proj2 Htasks)) | exact Hnode]. }
  assert (Hbyte : unsigned_last_nbits
    (task_delete_count (task_delete_released prepared resumed) - 1) 8 =
    Z.rem (task_delete_count (task_delete_released prepared resumed) - 1) 256).
  { unfold unsigned_last_nbits.
     rewrite Z.rem_mod_nonneg by lia; reflexivity. }
  assert (Hnone : prevTCB node = None).
  { match goal with Hp : task_delete_preparation_history _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hp as [[Hlookup [_ [Htable _]]] _] end.
     destruct Hlookup as [_ [_ [_ [_ [Hrely _]]]]].
     destruct Hrely as [_ [_ [[Hvalid _] _]]].
     destruct Hvalid as [Hprofile [Htasks _]].
     pose proof (proj2 (task_delete_table_lookup_live _ _ _ _ Htable)) as Hnode.
     eapply task_active_prev_encode_zero__byte_and_cut_observations;
       [exact Hprofile | exact Htasks | exact Hnode |].
     exact PreH1. }
  assert (Hhead :
    task_delete_next sg (task_delete_prepared_node node) =
    task_delete_list_head sg
      (task_delete_cut sg prepared resumed tid priority node (LitMap "?"%string))).
  { change (encode_task_link sg (nextTCB node) =
       encode_task_link sg
         (match prevTCB node with
          | None => nextTCB node | Some _ => tcbListHead (TskState resumed)
          end)).
     rewrite Hnone; reflexivity. }
  assert (Hlit : (LitMap "?"%string) + 0 * sizeof(CHAR) = LitMap "?"%string)
    by (change (sizeof(CHAR)) with 1; lia).
  qcp_peel_pure.
  rewrite Hbyte, Hhead, Hlit.
  sep_apply (GlobalStrings_merge LitMap "?"%string).
  try sepcon_assoc_change; sepcon_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_109 : OSTaskDel_partial_solve_wit_109.
Proof.
  unfold OSTaskDel_partial_solve_wit_109, OSTaskDel_partial_solve_wit_109_aux; intros _; intros.
  assert (Hcount : 0 < task_delete_count (task_delete_released prepared resumed)).
  { match goal with Hw : task_delete_window_history _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hw as [_ [_ [Hrely _]]] end.
     destruct Hrely as [_ [_ [Hvalid _]]].
     destruct Hvalid as [_ [Htasks [[Hprepared _] _]]].
     destruct Hprepared as [_ [resumed_node [Hnode _]]].
     change (0 < taskCount (TskState resumed)).
     eapply task_active_count_positive__byte_and_cut_observations;
       [exact (proj1 (proj2 Htasks)) | exact Hnode]. }
  assert (Hbyte : unsigned_last_nbits
    (task_delete_count (task_delete_released prepared resumed) - 1) 8 =
    Z.rem (task_delete_count (task_delete_released prepared resumed) - 1) 256).
  { unfold unsigned_last_nbits.
     rewrite Z.rem_mod_nonneg by lia; reflexivity. }
  assert (Hnone : prevTCB node = None).
  { match goal with Hp : task_delete_preparation_history _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hp as [[Hlookup [_ [Htable _]]] _] end.
     destruct Hlookup as [_ [_ [_ [_ [Hrely _]]]]].
     destruct Hrely as [_ [_ [[Hvalid _] _]]].
     destruct Hvalid as [Hprofile [Htasks _]].
     pose proof (proj2 (task_delete_table_lookup_live _ _ _ _ Htable)) as Hnode.
     eapply task_active_prev_encode_zero__byte_and_cut_observations;
       [exact Hprofile | exact Htasks | exact Hnode |].
     exact PreH1. }
  assert (Hhead :
    task_delete_next sg (task_delete_prepared_node node) =
    task_delete_list_head sg
      (task_delete_cut sg prepared resumed tid priority node (LitMap "?"%string))).
  { change (encode_task_link sg (nextTCB node) =
       encode_task_link sg
         (match prevTCB node with
          | None => nextTCB node | Some _ => tcbListHead (TskState resumed)
          end)).
     rewrite Hnone; reflexivity. }
  assert (Hlit : (LitMap "?"%string) + 0 * sizeof(CHAR) = LitMap "?"%string)
    by (change (sizeof(CHAR)) with 1; lia).
  qcp_peel_pure.
  rewrite Hbyte, Hhead, Hlit.
  sep_apply (GlobalStrings_merge LitMap "?"%string).
  try sepcon_assoc_change; sepcon_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_110 : OSTaskDel_partial_solve_wit_110.
Proof.
  unfold OSTaskDel_partial_solve_wit_110, OSTaskDel_partial_solve_wit_110_aux; intros _; intros.
  assert (Hcount : 0 < task_delete_count (task_delete_released prepared resumed)).
  { match goal with Hw : task_delete_window_history _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hw as [_ [_ [Hrely _]]] end.
     destruct Hrely as [_ [_ [Hvalid _]]].
     destruct Hvalid as [_ [Htasks [[Hprepared _] _]]].
     destruct Hprepared as [_ [resumed_node [Hnode _]]].
     change (0 < taskCount (TskState resumed)).
     eapply task_active_count_positive__byte_and_cut_observations;
       [exact (proj1 (proj2 Htasks)) | exact Hnode]. }
  assert (Hbyte : unsigned_last_nbits
    (task_delete_count (task_delete_released prepared resumed) - 1) 8 =
    Z.rem (task_delete_count (task_delete_released prepared resumed) - 1) 256).
  { unfold unsigned_last_nbits.
     rewrite Z.rem_mod_nonneg by lia; reflexivity. }
  assert (Hnone : prevTCB node = None).
  { match goal with Hp : task_delete_preparation_history _ _ _ _ _ _ _ _ _ _ _ |- _ =>
       pose proof Hp as [[Hlookup [_ [Htable _]]] _] end.
     destruct Hlookup as [_ [_ [_ [_ [Hrely _]]]]].
     destruct Hrely as [_ [_ [[Hvalid _] _]]].
     destruct Hvalid as [Hprofile [Htasks _]].
     pose proof (proj2 (task_delete_table_lookup_live _ _ _ _ Htable)) as Hnode.
     eapply task_active_prev_encode_zero__byte_and_cut_observations;
       [exact Hprofile | exact Htasks | exact Hnode |].
     exact PreH1. }
  assert (Hhead :
    task_delete_next sg (task_delete_prepared_node node) =
    task_delete_list_head sg
      (task_delete_cut sg prepared resumed tid priority node (LitMap "?"%string))).
  { change (encode_task_link sg (nextTCB node) =
       encode_task_link sg
         (match prevTCB node with
          | None => nextTCB node | Some _ => tcbListHead (TskState resumed)
          end)).
     rewrite Hnone; reflexivity. }
  assert (Hlit : (LitMap "?"%string) + 0 * sizeof(CHAR) = LitMap "?"%string)
    by (change (sizeof(CHAR)) with 1; lia).
  qcp_peel_pure.
  rewrite Hbyte, Hhead, Hlit.
  sep_apply (GlobalStrings_merge LitMap "?"%string).
  try sepcon_assoc_change; sepcon_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_111 : OSTaskDel_partial_solve_wit_111.
Proof.
  unfold OSTaskDel_partial_solve_wit_111; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_112 : OSTaskDel_partial_solve_wit_112.
Proof.
  unfold OSTaskDel_partial_solve_wit_112; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_113 : OSTaskDel_partial_solve_wit_113.
Proof.
  unfold OSTaskDel_partial_solve_wit_113; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_114 : OSTaskDel_partial_solve_wit_114.
Proof.
  unfold OSTaskDel_partial_solve_wit_114; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_115 : OSTaskDel_partial_solve_wit_115.
Proof.
  unfold OSTaskDel_partial_solve_wit_115; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_116 : OSTaskDel_partial_solve_wit_116.
Proof.
  unfold OSTaskDel_partial_solve_wit_116; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_117_pure : OSTaskDel_partial_solve_wit_117_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_117_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_117 : OSTaskDel_partial_solve_wit_117.
Proof.
  unfold OSTaskDel_partial_solve_wit_117, OSTaskDel_partial_solve_wit_117_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_118_pure : OSTaskDel_partial_solve_wit_118_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_118_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_118 : OSTaskDel_partial_solve_wit_118.
Proof.
  unfold OSTaskDel_partial_solve_wit_118, OSTaskDel_partial_solve_wit_118_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_119_pure : OSTaskDel_partial_solve_wit_119_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_119_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_119 : OSTaskDel_partial_solve_wit_119.
Proof.
  unfold OSTaskDel_partial_solve_wit_119, OSTaskDel_partial_solve_wit_119_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_120_pure : OSTaskDel_partial_solve_wit_120_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_120_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_120 : OSTaskDel_partial_solve_wit_120.
Proof.
  unfold OSTaskDel_partial_solve_wit_120, OSTaskDel_partial_solve_wit_120_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_121_pure : OSTaskDel_partial_solve_wit_121_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_121_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_121 : OSTaskDel_partial_solve_wit_121.
Proof.
  unfold OSTaskDel_partial_solve_wit_121, OSTaskDel_partial_solve_wit_121_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_122_pure : OSTaskDel_partial_solve_wit_122_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_122_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_122 : OSTaskDel_partial_solve_wit_122.
Proof.
  unfold OSTaskDel_partial_solve_wit_122, OSTaskDel_partial_solve_wit_122_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_123_pure : OSTaskDel_partial_solve_wit_123_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_123_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_123 : OSTaskDel_partial_solve_wit_123.
Proof.
  unfold OSTaskDel_partial_solve_wit_123, OSTaskDel_partial_solve_wit_123_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_124_pure : OSTaskDel_partial_solve_wit_124_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_124_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_124 : OSTaskDel_partial_solve_wit_124.
Proof.
  unfold OSTaskDel_partial_solve_wit_124, OSTaskDel_partial_solve_wit_124_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_125_pure : OSTaskDel_partial_solve_wit_125_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_125_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_125 : OSTaskDel_partial_solve_wit_125.
Proof.
  unfold OSTaskDel_partial_solve_wit_125, OSTaskDel_partial_solve_wit_125_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_126_pure : OSTaskDel_partial_solve_wit_126_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_126_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_126 : OSTaskDel_partial_solve_wit_126.
Proof.
  unfold OSTaskDel_partial_solve_wit_126, OSTaskDel_partial_solve_wit_126_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_127_pure : OSTaskDel_partial_solve_wit_127_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_127_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_127 : OSTaskDel_partial_solve_wit_127.
Proof.
  unfold OSTaskDel_partial_solve_wit_127, OSTaskDel_partial_solve_wit_127_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_128_pure : OSTaskDel_partial_solve_wit_128_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_128_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_128 : OSTaskDel_partial_solve_wit_128.
Proof.
  unfold OSTaskDel_partial_solve_wit_128, OSTaskDel_partial_solve_wit_128_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_129_pure : OSTaskDel_partial_solve_wit_129_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_129_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_129 : OSTaskDel_partial_solve_wit_129.
Proof.
  unfold OSTaskDel_partial_solve_wit_129, OSTaskDel_partial_solve_wit_129_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_130_pure : OSTaskDel_partial_solve_wit_130_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_130_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_130 : OSTaskDel_partial_solve_wit_130.
Proof.
  unfold OSTaskDel_partial_solve_wit_130, OSTaskDel_partial_solve_wit_130_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_131_pure : OSTaskDel_partial_solve_wit_131_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_131_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_131 : OSTaskDel_partial_solve_wit_131.
Proof.
  unfold OSTaskDel_partial_solve_wit_131, OSTaskDel_partial_solve_wit_131_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_132_pure : OSTaskDel_partial_solve_wit_132_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_132_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_132 : OSTaskDel_partial_solve_wit_132.
Proof.
  unfold OSTaskDel_partial_solve_wit_132, OSTaskDel_partial_solve_wit_132_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_133_pure : OSTaskDel_partial_solve_wit_133_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_133_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_133 : OSTaskDel_partial_solve_wit_133.
Proof.
  unfold OSTaskDel_partial_solve_wit_133, OSTaskDel_partial_solve_wit_133_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_134_pure : OSTaskDel_partial_solve_wit_134_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_134_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_134 : OSTaskDel_partial_solve_wit_134.
Proof.
  unfold OSTaskDel_partial_solve_wit_134, OSTaskDel_partial_solve_wit_134_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_135 : OSTaskDel_partial_solve_wit_135.
Proof.
  unfold OSTaskDel_partial_solve_wit_135, OSTaskDel_partial_solve_wit_135_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_136 : OSTaskDel_partial_solve_wit_136.
Proof.
  unfold OSTaskDel_partial_solve_wit_136, OSTaskDel_partial_solve_wit_136_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_137 : OSTaskDel_partial_solve_wit_137.
Proof.
  unfold OSTaskDel_partial_solve_wit_137, OSTaskDel_partial_solve_wit_137_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_138 : OSTaskDel_partial_solve_wit_138.
Proof.
  unfold OSTaskDel_partial_solve_wit_138, OSTaskDel_partial_solve_wit_138_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_139 : OSTaskDel_partial_solve_wit_139.
Proof.
  unfold OSTaskDel_partial_solve_wit_139, OSTaskDel_partial_solve_wit_139_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_140 : OSTaskDel_partial_solve_wit_140.
Proof.
  unfold OSTaskDel_partial_solve_wit_140, OSTaskDel_partial_solve_wit_140_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_141_pure : OSTaskDel_partial_solve_wit_141_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_141_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_141 : OSTaskDel_partial_solve_wit_141.
Proof.
  unfold OSTaskDel_partial_solve_wit_141, OSTaskDel_partial_solve_wit_141_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_142_pure : OSTaskDel_partial_solve_wit_142_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_142_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_142 : OSTaskDel_partial_solve_wit_142.
Proof.
  unfold OSTaskDel_partial_solve_wit_142, OSTaskDel_partial_solve_wit_142_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_143_pure : OSTaskDel_partial_solve_wit_143_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_143_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_143 : OSTaskDel_partial_solve_wit_143.
Proof.
  unfold OSTaskDel_partial_solve_wit_143, OSTaskDel_partial_solve_wit_143_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_144_pure : OSTaskDel_partial_solve_wit_144_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_144_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_144 : OSTaskDel_partial_solve_wit_144.
Proof.
  unfold OSTaskDel_partial_solve_wit_144, OSTaskDel_partial_solve_wit_144_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_145_pure : OSTaskDel_partial_solve_wit_145_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_145_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_145 : OSTaskDel_partial_solve_wit_145.
Proof.
  unfold OSTaskDel_partial_solve_wit_145, OSTaskDel_partial_solve_wit_145_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_146_pure : OSTaskDel_partial_solve_wit_146_pure.
Proof.
  unfold OSTaskDel_partial_solve_wit_146_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_146 : OSTaskDel_partial_solve_wit_146.
Proof.
  unfold OSTaskDel_partial_solve_wit_146, OSTaskDel_partial_solve_wit_146_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_147 : OSTaskDel_partial_solve_wit_147.
Proof.
  unfold OSTaskDel_partial_solve_wit_147; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_148 : OSTaskDel_partial_solve_wit_148.
Proof.
  unfold OSTaskDel_partial_solve_wit_148; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_149 : OSTaskDel_partial_solve_wit_149.
Proof.
  unfold OSTaskDel_partial_solve_wit_149; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_150 : OSTaskDel_partial_solve_wit_150.
Proof.
  unfold OSTaskDel_partial_solve_wit_150; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_151 : OSTaskDel_partial_solve_wit_151.
Proof.
  unfold OSTaskDel_partial_solve_wit_151; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_152 : OSTaskDel_partial_solve_wit_152.
Proof.
  unfold OSTaskDel_partial_solve_wit_152; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_153 : OSTaskDel_partial_solve_wit_153.
Proof.
  unfold OSTaskDel_partial_solve_wit_153; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_154 : OSTaskDel_partial_solve_wit_154.
Proof.
  unfold OSTaskDel_partial_solve_wit_154; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_155 : OSTaskDel_partial_solve_wit_155.
Proof.
  unfold OSTaskDel_partial_solve_wit_155; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_156 : OSTaskDel_partial_solve_wit_156.
Proof.
  unfold OSTaskDel_partial_solve_wit_156; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_157 : OSTaskDel_partial_solve_wit_157.
Proof.
  unfold OSTaskDel_partial_solve_wit_157; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDel_partial_solve_wit_158 : OSTaskDel_partial_solve_wit_158.
Proof.
  unfold OSTaskDel_partial_solve_wit_158; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskDel_which_implies_wit_3 : OSTaskDel_which_implies_wit_3.
Proof.
  unfold OSTaskDel_which_implies_wit_3; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_which_implies_wit_7 : OSTaskDel_which_implies_wit_7.
Proof.
  unfold OSTaskDel_which_implies_wit_7; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDel_which_implies_wit_25 : OSTaskDel_which_implies_wit_25.
Proof.
  unfold OSTaskDel_which_implies_wit_25; qcp_t_split_entail.
Qed.

