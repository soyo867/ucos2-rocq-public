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
From Ucos2Verify.VC.code.queue Require Import q_del_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.queue.spec.q_del_spec.
From MonadLib Require Import Monad.
From MonadLib.StateRelMonad Require Import StateRelBasic safeexec_lib.
Import UCOS2_C_Rules Monad MonadNotation.
Local Open Scope Z_scope.
Local Open Scope sac_scope.
Local Open Scope monad_scope.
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

Lemma proof_of_OSQDel_safety_wit_1 : OSQDel_safety_wit_1.
Proof.
  unfold OSQDel_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_2 : OSQDel_safety_wit_2.
Proof.
  unfold OSQDel_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_3 : OSQDel_safety_wit_3.
Proof.
  unfold OSQDel_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_4 : OSQDel_safety_wit_4.
Proof.
  unfold OSQDel_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_5 : OSQDel_safety_wit_5.
Proof.
  unfold OSQDel_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_6 : OSQDel_safety_wit_6.
Proof.
  unfold OSQDel_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_7 : OSQDel_safety_wit_7.
Proof.
  unfold OSQDel_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_8 : OSQDel_safety_wit_8.
Proof.
  unfold OSQDel_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_safety_wit_9 : OSQDel_safety_wit_9.
Proof.
  unfold OSQDel_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_entail_wit_4 : OSQDel_entail_wit_4.
Proof.
  unfold OSQDel_entail_wit_4.
  intros.
  Exists active_2 acquired_3 initial_3 acquired_3 initial_3 (@nil Z).
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ => rewrite PreH2; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_entail_wit_5 : OSQDel_entail_wit_5.
Proof.
  unfold OSQDel_entail_wit_5.
  intros.
  Exists retval active_2 acquired_2 initial_2 state_3 node_3 processed_2 tid_2 old_2.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ => rewrite PreH2; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_entail_wit_6 : OSQDel_entail_wit_6.
Proof.
  unfold OSQDel_entail_wit_6; qcp_t15_ex_sp_first.
Qed.

Lemma proof_of_OSQDel_entail_wit_8_1 : OSQDel_entail_wit_8_1.
Proof.
  unfold OSQDel_entail_wit_8_1.
  intros.
  Exists 0.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ => repeat poly_store_unfold; qcp_coerce_undef_stores; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_entail_wit_8_2 : OSQDel_entail_wit_8_2.
Proof.
  unfold OSQDel_entail_wit_8_2.
  intros.
  Exists 73.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ => repeat poly_store_unfold; qcp_coerce_undef_stores; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_entail_wit_8_3 : OSQDel_entail_wit_8_3.
Proof.
  unfold OSQDel_entail_wit_8_3.
  intros.
  Exists 0.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ => repeat poly_store_unfold; qcp_coerce_undef_stores; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_entail_wit_8_4 : OSQDel_entail_wit_8_4.
Proof.
  unfold OSQDel_entail_wit_8_4.
  intros; rewrite !Z.add_0_r.
  Exists 7.
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
       | |- _ |-- _ => repeat poly_store_unfold; qcp_coerce_undef_stores; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_1_pure : OSQDel_partial_solve_wit_1_pure.
Proof.
  unfold OSQDel_partial_solve_wit_1_pure; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_1 : OSQDel_partial_solve_wit_1.
Proof.
  unfold OSQDel_partial_solve_wit_1, OSQDel_partial_solve_wit_1_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_2_pure : OSQDel_partial_solve_wit_2_pure.
Proof.
  unfold OSQDel_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_2 : OSQDel_partial_solve_wit_2.
Proof.
  unfold OSQDel_partial_solve_wit_2, OSQDel_partial_solve_wit_2_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_3_pure : OSQDel_partial_solve_wit_3_pure.
Proof.
  unfold OSQDel_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_3 : OSQDel_partial_solve_wit_3.
Proof.
  unfold OSQDel_partial_solve_wit_3, OSQDel_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_4 : OSQDel_partial_solve_wit_4.
Proof.
  unfold OSQDel_partial_solve_wit_4; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_5_pure : OSQDel_partial_solve_wit_5_pure.
Proof.
  unfold OSQDel_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_5 : OSQDel_partial_solve_wit_5.
Proof.
  unfold OSQDel_partial_solve_wit_5, OSQDel_partial_solve_wit_5_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_6_pure : OSQDel_partial_solve_wit_6_pure.
Proof.
  unfold OSQDel_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_6 : OSQDel_partial_solve_wit_6.
Proof.
  unfold OSQDel_partial_solve_wit_6, OSQDel_partial_solve_wit_6_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_7 : OSQDel_partial_solve_wit_7.
Proof.
  unfold OSQDel_partial_solve_wit_7, OSQDel_partial_solve_wit_7_aux; intro H_pure;
    intros.
    unfold q_del_waiting in *.
    destruct (Z.eqb (q_post_group acquired initial) 0); cbn in PreH1;
      try discriminate; qcp_entailer_bridge_subst; lia.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_8 : OSQDel_partial_solve_wit_8.
Proof.
  unfold OSQDel_partial_solve_wit_8, OSQDel_partial_solve_wit_8_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_9_pure : OSQDel_partial_solve_wit_9_pure.
Proof.
  unfold OSQDel_partial_solve_wit_9_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_9 : OSQDel_partial_solve_wit_9.
Proof.
  unfold OSQDel_partial_solve_wit_9, OSQDel_partial_solve_wit_9_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_10_pure : OSQDel_partial_solve_wit_10_pure.
Proof.
  unfold OSQDel_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_10 : OSQDel_partial_solve_wit_10.
Proof.
  unfold OSQDel_partial_solve_wit_10, OSQDel_partial_solve_wit_10_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_11 : OSQDel_partial_solve_wit_11.
Proof.
  unfold OSQDel_partial_solve_wit_11; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_12 : OSQDel_partial_solve_wit_12.
Proof.
  unfold OSQDel_partial_solve_wit_12, OSQDel_partial_solve_wit_12_aux; intro H_pure;
    intros.
    assert (Hwaiting : q_del_waiting acquired initial <> 0).
    { intro Hzero; rewrite Hzero in PreH1; apply PreH1; reflexivity. }
    qcp_entailer_bridge_subst.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_13_pure : OSQDel_partial_solve_wit_13_pure.
Proof.
  unfold OSQDel_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_13 : OSQDel_partial_solve_wit_13.
Proof.
  unfold OSQDel_partial_solve_wit_13, OSQDel_partial_solve_wit_13_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_14 : OSQDel_partial_solve_wit_14.
Proof.
  unfold OSQDel_partial_solve_wit_14; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_15 : OSQDel_partial_solve_wit_15.
Proof.
  unfold OSQDel_partial_solve_wit_15, OSQDel_partial_solve_wit_15_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_16 : OSQDel_partial_solve_wit_16.
Proof.
  unfold OSQDel_partial_solve_wit_16, OSQDel_partial_solve_wit_16_aux; intro H_pure;
    intros.
    unfold os_sched_global_addresses, sched_new_global_addresses in PreH9.
    qcp_entailer_bridge; tauto.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_17_pure : OSQDel_partial_solve_wit_17_pure.
Proof.
  unfold OSQDel_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_17 : OSQDel_partial_solve_wit_17.
Proof.
  unfold OSQDel_partial_solve_wit_17, OSQDel_partial_solve_wit_17_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_18 : OSQDel_partial_solve_wit_18.
Proof.
  unfold OSQDel_partial_solve_wit_18, OSQDel_partial_solve_wit_18_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_19 : OSQDel_partial_solve_wit_19.
Proof.
  unfold OSQDel_partial_solve_wit_19, OSQDel_partial_solve_wit_19_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_20_pure : OSQDel_partial_solve_wit_20_pure.
Proof.
  unfold OSQDel_partial_solve_wit_20_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_20 : OSQDel_partial_solve_wit_20.
Proof.
  unfold OSQDel_partial_solve_wit_20, OSQDel_partial_solve_wit_20_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_21_pure : OSQDel_partial_solve_wit_21_pure.
Proof.
  unfold OSQDel_partial_solve_wit_21_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_21 : OSQDel_partial_solve_wit_21.
Proof.
  unfold OSQDel_partial_solve_wit_21, OSQDel_partial_solve_wit_21_aux; qcp_t_split_subst_cancel.
Qed.

Local Ltac qcp_b3_leaf tac :=
  lazymatch goal with
  | |- ?A ** ?B |-- _ => first [ apply qcp_sepcon_prop_l; qcp_b3_leaf tac | apply qcp_sepcon_prop_r; qcp_b3_leaf tac ]
  | |- ?A && ?B |-- _ => first [ apply qcp_andp_prop_l; qcp_b3_leaf tac | apply qcp_andp_prop_r; qcp_b3_leaf tac ]
  | |- _ |-- _ => tac
  end.

Local Lemma qcp_b3_q_del_restore_post_sched :
  forall environment critical saved_local sg caller mask pe eid opt before pointer error schedule buffer,
  q_del_restore_post environment critical saved_local sg caller mask pe eid opt before pointer error schedule buffer |--
  “ schedule = 1 \/ schedule = 0 ”.
Proof.
  intros environment critical saved_local sg caller mask pe eid opt before pointer error schedule buffer
    s [returned [current [[[request [Hreq _]] _] _]]].
  destruct request; cbn in Hreq; [left | right]; exact Hreq.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_22 : OSQDel_partial_solve_wit_22.
Proof.
  unfold OSQDel_partial_solve_wit_22, OSQDel_partial_solve_wit_22_aux.
  intros _; intros.
  eapply (qcp_extract_prop_left (tasks_waiting = 1 \/ tasks_waiting = 0));
    [ qcp_b3_leaf ltac:(apply qcp_b3_q_del_restore_post_sched) | intro Htw ].
  assert (Hge1 : 1 <= tasks_waiting).
  {
    destruct Htw as [-> | ->].
    - lia.
    - vm_compute in PreH1; discriminate.
  }
  qcp_split_andp.
  all: match goal with
       | |- _ |-- “ _ ” => apply dump_spatial_left; first [ exact Hge1 | assumption | reflexivity | lia ]
       | |- _ |-- _ => rewrite PreH2, PreH8; try sepcon_assoc_change; sepcon_cancel
       end.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_23_pure : OSQDel_partial_solve_wit_23_pure.
Proof.
  unfold OSQDel_partial_solve_wit_23_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_23 : OSQDel_partial_solve_wit_23.
Proof.
  unfold OSQDel_partial_solve_wit_23, OSQDel_partial_solve_wit_23_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_24_pure : OSQDel_partial_solve_wit_24_pure.
Proof.
  unfold OSQDel_partial_solve_wit_24_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_24 : OSQDel_partial_solve_wit_24.
Proof.
  unfold OSQDel_partial_solve_wit_24, OSQDel_partial_solve_wit_24_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_25 : OSQDel_partial_solve_wit_25.
Proof.
  unfold OSQDel_partial_solve_wit_25; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_26 : OSQDel_partial_solve_wit_26.
Proof.
  unfold OSQDel_partial_solve_wit_26; intros; rewrite !Z.add_0_r; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_27_pure : OSQDel_partial_solve_wit_27_pure.
Proof.
  unfold OSQDel_partial_solve_wit_27_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_27 : OSQDel_partial_solve_wit_27.
Proof.
  unfold OSQDel_partial_solve_wit_27, OSQDel_partial_solve_wit_27_aux; intros; rewrite !Z.add_0_r; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQDel_partial_solve_wit_28 : OSQDel_partial_solve_wit_28.
Proof.
  unfold OSQDel_partial_solve_wit_28, OSQDel_partial_solve_wit_28_aux; intros.
  prop_apply (store_uchar_range (&("opt")) choice); Intros.
  assert (Hrange : 0 <= choice <= 255) by (change (0 <= choice <= Byte.max_unsigned); assumption).
  replace (choice + 0) with choice by lia.
  rewrite <- PreH2.
  qcp_peel_pure; try sepcon_assoc_change; sepcon_cancel.
Qed.

