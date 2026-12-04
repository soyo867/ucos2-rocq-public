From SimpleC.Verification Require Import VCPrelude.
From Ucos2Verify.VC.code.timer Require Import tmr_stop_goal.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
Require Import Ucos2Verify.VC.code.timer.spec.timer_callback_semantics.
Import TimerCallback_C_Rules.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_unlink_spec.
Require Import Ucos2Verify.VC.code.timer.spec.timer_callee_lift_spec.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_stop_fields_spec.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_stop_call_resources_spec.
Import TimerCallback_C_Rules TimerCallback_C_Rules.Rules.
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
    lazymatch goal with H : ?P |- ?P => exact H end
  | lazymatch goal with |- ?x = ?x => reflexivity end
  | assumption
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


Local Lemma qcp_st_andp_r : forall st (A B : Assertion),
  A st -> B st -> (A && B) st.
Proof. intros st A B HA HB; exact (conj HA HB). Qed.

Local Lemma qcp_st_prop : forall st (P : Prop),
  P -> (“ P ”) st.
Proof. intros st P HP; exact HP. Qed.

Local Lemma qcp_st_and1 : forall st (A : Assertion) (P1 : Prop),
  A st -> P1 -> (A && “ P1 ”) st.
Proof. intros st A P1 HA H1; exact (conj HA H1). Qed.

Local Lemma qcp_st_and8 : forall st (A : Assertion)
  (P1 P2 P3 P4 P5 P6 P7 P8 : Prop),
  A st -> P1 -> P2 -> P3 -> P4 -> P5 -> P6 -> P7 -> P8 ->
  (A && “ P1 ” && “ P2 ” && “ P3 ” && “ P4 ” && “ P5 ” && “ P6 ” && “ P7 ” && “ P8 ”) st.
Proof.
  intros st A P1 P2 P3 P4 P5 P6 P7 P8 HA H1 H2 H3 H4 H5 H6 H7 H8.
  exact (conj (conj (conj (conj (conj (conj (conj (conj HA H1) H2) H3) H4) H5) H6) H7) H8).
Qed.

Local Lemma qcp_st_and32 : forall st (A : Assertion)
  (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16
   P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 : Prop),
  A st ->
  P1 -> P2 -> P3 -> P4 -> P5 -> P6 -> P7 -> P8 ->
  P9 -> P10 -> P11 -> P12 -> P13 -> P14 -> P15 -> P16 ->
  P17 -> P18 -> P19 -> P20 -> P21 -> P22 -> P23 -> P24 ->
  P25 -> P26 -> P27 -> P28 -> P29 -> P30 -> P31 -> P32 ->
  (A && “ P1 ” && “ P2 ” && “ P3 ” && “ P4 ” && “ P5 ” && “ P6 ” && “ P7 ” && “ P8 ”
     && “ P9 ” && “ P10 ” && “ P11 ” && “ P12 ” && “ P13 ” && “ P14 ” && “ P15 ” && “ P16 ”
     && “ P17 ” && “ P18 ” && “ P19 ” && “ P20 ” && “ P21 ” && “ P22 ” && “ P23 ” && “ P24 ”
     && “ P25 ” && “ P26 ” && “ P27 ” && “ P28 ” && “ P29 ” && “ P30 ” && “ P31 ” && “ P32 ”) st.
Proof.
  intros.
  apply qcp_st_and8; try assumption.
  apply qcp_st_and8; try assumption.
  apply qcp_st_and8; try assumption.
  apply qcp_st_and8; assumption.
Qed.

Local Lemma qcp_sep2_comm : forall st (A B : Assertion),
  (A ** B) st -> (B ** A) st.
Proof.
  intros st A B H; revert st H;
  change (A ** B |-- B ** A); try sepcon_assoc_change; sepcon_cancel.
Qed.

Local Lemma qcp_sep3_rotl : forall st (A B C : Assertion),
  (A ** B ** C) st -> (B ** C ** A) st.
Proof.
  intros st A B C H; revert st H;
  change (A ** B ** C |-- B ** C ** A); try sepcon_assoc_change; sepcon_cancel.
Qed.

Local Lemma qcp_sep3_swap12 : forall st (A B C : Assertion),
  (A ** B ** C) st -> (B ** A ** C) st.
Proof.
  intros st A B C H; revert st H;
  change (A ** B ** C |-- B ** A ** C); try sepcon_assoc_change; sepcon_cancel.
Qed.

Local Lemma qcp_sep3_rotr : forall st (A B C : Assertion),
  (A ** B ** C) st -> (C ** A ** B) st.
Proof.
  intros st A B C H; revert st H;
  change (A ** B ** C |-- C ** A ** B); try sepcon_assoc_change; sepcon_cancel.
Qed.

Local Ltac qcp_exact_hyp :=
  first [
    lazymatch goal with H : ?P |- ?P => exact H end
  | lazymatch goal with |- ?x = ?x => reflexivity end
  | lia
  | congruence
  | subst; lazymatch goal with H : ?P |- ?P => exact H end
  ].

Local Ltac qcp_peel_st_pures :=
  repeat (
    lazymatch goal with
    | |- (?A && “ ?P1 ” && “ ?P2 ” && “ ?P3 ” && “ ?P4 ” && “ ?P5 ” && “ ?P6 ” && “ ?P7 ” && “ ?P8 ”
            && “ ?P9 ” && “ ?P10 ” && “ ?P11 ” && “ ?P12 ” && “ ?P13 ” && “ ?P14 ” && “ ?P15 ” && “ ?P16 ”
            && “ ?P17 ” && “ ?P18 ” && “ ?P19 ” && “ ?P20 ” && “ ?P21 ” && “ ?P22 ” && “ ?P23 ” && “ ?P24 ”
            && “ ?P25 ” && “ ?P26 ” && “ ?P27 ” && “ ?P28 ” && “ ?P29 ” && “ ?P30 ” && “ ?P31 ” && “ ?P32 ”) ?st =>
        refine (qcp_st_and32 st A P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16
                  P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
        [ | qcp_exact_hyp .. ]
    | |- (?A && “ ?P1 ” && “ ?P2 ” && “ ?P3 ” && “ ?P4 ” && “ ?P5 ” && “ ?P6 ” && “ ?P7 ” && “ ?P8 ”) ?st =>
        refine (qcp_st_and8 st A P1 P2 P3 P4 P5 P6 P7 P8 _ _ _ _ _ _ _ _ _);
        [ | qcp_exact_hyp .. ]
    | |- (?A && “ ?P1 ”) ?st =>
        refine (qcp_st_and1 st A P1 _ _);
        [ | qcp_exact_hyp ]
    | |- (“ ?P1 ”) ?st =>
        refine (qcp_st_prop st P1 _);
        qcp_exact_hyp
    end).

Local Ltac qcp_st_spatial Hs :=
  first [
    exact Hs
  | apply qcp_sep2_comm; exact Hs
  | apply qcp_sep3_rotl; exact Hs
  | apply qcp_sep3_rotr; exact Hs
  | apply qcp_sep3_swap12; exact Hs
  | revert Hs;
    lazymatch goal with
    | |- ?L ?s -> ?R ?s =>
        revert s; change (L |-- R); try sepcon_assoc_change; sepcon_cancel
    end
  ].

Local Ltac qcp_tmr_stop_fast :=
  intros _; intros; intros st Hs;
  apply qcp_st_andp_r; [ qcp_peel_st_pures | qcp_st_spatial Hs ].

Local Ltac qcp_tmr_stop_fp_fast :=
  intros _; intros; intros st [HsS HsF];
  apply qcp_st_andp_r;
  [ apply qcp_st_andp_r; [ qcp_peel_st_pures | qcp_st_spatial HsS ]
  | exact HsF ].


Lemma proof_of_OSTmrStop_safety_wit_1 : OSTmrStop_safety_wit_1.
Proof.
  unfold OSTmrStop_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_safety_wit_2 : OSTmrStop_safety_wit_2.
Proof.
  unfold OSTmrStop_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_safety_wit_3 : OSTmrStop_safety_wit_3.
Proof.
  unfold OSTmrStop_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_1 : OSTmrStop_return_wit_1.
Proof.
  unfold OSTmrStop_return_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_2 : OSTmrStop_return_wit_2.
Proof.
  unfold OSTmrStop_return_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_3 : OSTmrStop_return_wit_3.
Proof.
  unfold OSTmrStop_return_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_4 : OSTmrStop_return_wit_4.
Proof.
  unfold OSTmrStop_return_wit_4; intros; intros st [H1 _]; exact H1.
Qed.

Lemma proof_of_OSTmrStop_return_wit_5 : OSTmrStop_return_wit_5.
Proof.
  unfold OSTmrStop_return_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_6 : OSTmrStop_return_wit_6.
Proof.
  unfold OSTmrStop_return_wit_6; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTmrStop_return_wit_7 : OSTmrStop_return_wit_7.
Proof.
  unfold OSTmrStop_return_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_8 : OSTmrStop_return_wit_8.
Proof.
  unfold OSTmrStop_return_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_9 : OSTmrStop_return_wit_9.
Proof.
  unfold OSTmrStop_return_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_10 : OSTmrStop_return_wit_10.
Proof.
  unfold OSTmrStop_return_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_11 : OSTmrStop_return_wit_11.
Proof.
  unfold OSTmrStop_return_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_return_wit_12 : OSTmrStop_return_wit_12.
Proof.
  unfold OSTmrStop_return_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_1_pure : OSTmrStop_partial_solve_wit_1_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_1_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_1 : OSTmrStop_partial_solve_wit_1.
Proof.
  unfold OSTmrStop_partial_solve_wit_1, OSTmrStop_partial_solve_wit_1_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_2_pure : OSTmrStop_partial_solve_wit_2_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_2 : OSTmrStop_partial_solve_wit_2.
Proof.
  unfold OSTmrStop_partial_solve_wit_2, OSTmrStop_partial_solve_wit_2_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_3_pure : OSTmrStop_partial_solve_wit_3_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_3 : OSTmrStop_partial_solve_wit_3.
Proof.
  unfold OSTmrStop_partial_solve_wit_3, OSTmrStop_partial_solve_wit_3_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_4_pure : OSTmrStop_partial_solve_wit_4_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_4_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_4 : OSTmrStop_partial_solve_wit_4.
Proof.
  unfold OSTmrStop_partial_solve_wit_4, OSTmrStop_partial_solve_wit_4_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_5 : OSTmrStop_partial_solve_wit_5.
Proof.
  unfold OSTmrStop_partial_solve_wit_5, OSTmrStop_partial_solve_wit_5_aux; intro H_pure;
    intros.
    assert (Htype : ty <> 100).
    { intro Hequal; apply PreH1; rewrite Hequal; reflexivity. }
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_6_pure : OSTmrStop_partial_solve_wit_6_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_6 : OSTmrStop_partial_solve_wit_6.
Proof.
  unfold OSTmrStop_partial_solve_wit_6, OSTmrStop_partial_solve_wit_6_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_7_pure : OSTmrStop_partial_solve_wit_7_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_7_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_7 : OSTmrStop_partial_solve_wit_7.
Proof.
  unfold OSTmrStop_partial_solve_wit_7, OSTmrStop_partial_solve_wit_7_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_8 : OSTmrStop_partial_solve_wit_8.
Proof.
  unfold OSTmrStop_partial_solve_wit_8, OSTmrStop_partial_solve_wit_8_aux; intro H_pure;
    intros.
    assert (Hrange : forall address value,
      (address # UChar |-> value) |-- coq_prop (0 <= value <= Byte.max_unsigned)).
    { intros address value heap Hcell.
      destruct (proj1 Hcell) as [_ [Hlower Hupper]]. split; lia. }
    prop_apply_p (Hrange (&((p_timer_stop_public_spec) # "os_tmr" ->ₛ "OSTmrType")) ty).
    Intros.
    assert (Htype : ty = 100).
    { rewrite unsigned_last_nbits_eq in PreH1; [exact PreH1|].
      change (0 <= ty < 4294967296); change (0 <= ty <= 255) in H; lia. }
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_9_pure : OSTmrStop_partial_solve_wit_9_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_9_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_9 : OSTmrStop_partial_solve_wit_9.
Proof.
  unfold OSTmrStop_partial_solve_wit_9, OSTmrStop_partial_solve_wit_9_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_10_pure : OSTmrStop_partial_solve_wit_10_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_10 : OSTmrStop_partial_solve_wit_10.
Proof.
  unfold OSTmrStop_partial_solve_wit_10, OSTmrStop_partial_solve_wit_10_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_11_pure : OSTmrStop_partial_solve_wit_11_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_11 : OSTmrStop_partial_solve_wit_11.
Proof.
  unfold OSTmrStop_partial_solve_wit_11, OSTmrStop_partial_solve_wit_11_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_12_pure : OSTmrStop_partial_solve_wit_12_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_12_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_12 : OSTmrStop_partial_solve_wit_12.
Proof.
  unfold OSTmrStop_partial_solve_wit_12, OSTmrStop_partial_solve_wit_12_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_13_pure : OSTmrStop_partial_solve_wit_13_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_13 : OSTmrStop_partial_solve_wit_13.
Proof.
  unfold OSTmrStop_partial_solve_wit_13, OSTmrStop_partial_solve_wit_13_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_14_pure : OSTmrStop_partial_solve_wit_14_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_14 : OSTmrStop_partial_solve_wit_14.
Proof.
  unfold OSTmrStop_partial_solve_wit_14, OSTmrStop_partial_solve_wit_14_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_15 : OSTmrStop_partial_solve_wit_15.
Proof.
  unfold OSTmrStop_partial_solve_wit_15, OSTmrStop_partial_solve_wit_15_aux; intro H_pure;
    intros.
    destruct PreH4 as [Hrunning [Hinterrupts [Hlocks Hremaining]]].
    unfold os_sched_lock_global_addresses.
    qcp_entailer_bridge.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_16_pure : OSTmrStop_partial_solve_wit_16_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_16_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_16 : OSTmrStop_partial_solve_wit_16.
Proof.
  unfold OSTmrStop_partial_solve_wit_16, OSTmrStop_partial_solve_wit_16_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_17_pure : OSTmrStop_partial_solve_wit_17_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_17 : OSTmrStop_partial_solve_wit_17.
Proof.
  unfold OSTmrStop_partial_solve_wit_17, OSTmrStop_partial_solve_wit_17_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_18_pure : OSTmrStop_partial_solve_wit_18_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_18_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_18 : OSTmrStop_partial_solve_wit_18.
Proof.
  unfold OSTmrStop_partial_solve_wit_18, OSTmrStop_partial_solve_wit_18_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_19_pure : OSTmrStop_partial_solve_wit_19_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_19_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_19 : OSTmrStop_partial_solve_wit_19.
Proof.
  unfold OSTmrStop_partial_solve_wit_19, OSTmrStop_partial_solve_wit_19_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_20_pure : OSTmrStop_partial_solve_wit_20_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_20_pure; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_20 : OSTmrStop_partial_solve_wit_20.
Proof.
  unfold OSTmrStop_partial_solve_wit_20, OSTmrStop_partial_solve_wit_20_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_21_pure : OSTmrStop_partial_solve_wit_21_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_21_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_21 : OSTmrStop_partial_solve_wit_21.
Proof.
  unfold OSTmrStop_partial_solve_wit_21, OSTmrStop_partial_solve_wit_21_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_22_pure : OSTmrStop_partial_solve_wit_22_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_22_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_22 : OSTmrStop_partial_solve_wit_22.
Proof.
  unfold OSTmrStop_partial_solve_wit_22, OSTmrStop_partial_solve_wit_22_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_23_pure : OSTmrStop_partial_solve_wit_23_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_23_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_23 : OSTmrStop_partial_solve_wit_23.
Proof.
  unfold OSTmrStop_partial_solve_wit_23, OSTmrStop_partial_solve_wit_23_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_24_pure : OSTmrStop_partial_solve_wit_24_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_24_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_24 : OSTmrStop_partial_solve_wit_24.
Proof.
  unfold OSTmrStop_partial_solve_wit_24, OSTmrStop_partial_solve_wit_24_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_25_pure : OSTmrStop_partial_solve_wit_25_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_25_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_25 : OSTmrStop_partial_solve_wit_25.
Proof.
  unfold OSTmrStop_partial_solve_wit_25, OSTmrStop_partial_solve_wit_25_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_26_pure : OSTmrStop_partial_solve_wit_26_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_26_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_26 : OSTmrStop_partial_solve_wit_26.
Proof.
  unfold OSTmrStop_partial_solve_wit_26, OSTmrStop_partial_solve_wit_26_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_27_pure : OSTmrStop_partial_solve_wit_27_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_27_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_27 : OSTmrStop_partial_solve_wit_27.
Proof.
  unfold OSTmrStop_partial_solve_wit_27, OSTmrStop_partial_solve_wit_27_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_28_pure : OSTmrStop_partial_solve_wit_28_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_28_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_28 : OSTmrStop_partial_solve_wit_28.
Proof.
  unfold OSTmrStop_partial_solve_wit_28, OSTmrStop_partial_solve_wit_28_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_29 : OSTmrStop_partial_solve_wit_29.
Proof.
  unfold OSTmrStop_partial_solve_wit_29, OSTmrStop_partial_solve_wit_29_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_30_pure : OSTmrStop_partial_solve_wit_30_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_30_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_30 : OSTmrStop_partial_solve_wit_30.
Proof.
  unfold OSTmrStop_partial_solve_wit_30, OSTmrStop_partial_solve_wit_30_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_31_pure : OSTmrStop_partial_solve_wit_31_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_31_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_31 : OSTmrStop_partial_solve_wit_31.
Proof.
  unfold OSTmrStop_partial_solve_wit_31, OSTmrStop_partial_solve_wit_31_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_32_pure : OSTmrStop_partial_solve_wit_32_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_32_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_32 : OSTmrStop_partial_solve_wit_32.
Proof.
  unfold OSTmrStop_partial_solve_wit_32, OSTmrStop_partial_solve_wit_32_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_33_pure : OSTmrStop_partial_solve_wit_33_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_33_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_33 : OSTmrStop_partial_solve_wit_33.
Proof.
  unfold OSTmrStop_partial_solve_wit_33, OSTmrStop_partial_solve_wit_33_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_34_pure : OSTmrStop_partial_solve_wit_34_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_34_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_34 : OSTmrStop_partial_solve_wit_34.
Proof.
  unfold OSTmrStop_partial_solve_wit_34, OSTmrStop_partial_solve_wit_34_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_35_pure : OSTmrStop_partial_solve_wit_35_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_35_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_35 : OSTmrStop_partial_solve_wit_35.
Proof.
  unfold OSTmrStop_partial_solve_wit_35, OSTmrStop_partial_solve_wit_35_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_36_pure : OSTmrStop_partial_solve_wit_36_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_36_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_36 : OSTmrStop_partial_solve_wit_36.
Proof.
  unfold OSTmrStop_partial_solve_wit_36, OSTmrStop_partial_solve_wit_36_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_37_pure : OSTmrStop_partial_solve_wit_37_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_37_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_37 : OSTmrStop_partial_solve_wit_37.
Proof.
  unfold OSTmrStop_partial_solve_wit_37, OSTmrStop_partial_solve_wit_37_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_38 : OSTmrStop_partial_solve_wit_38.
Proof.
  unfold OSTmrStop_partial_solve_wit_38, OSTmrStop_partial_solve_wit_38_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_39_pure : OSTmrStop_partial_solve_wit_39_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_39_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_39 : OSTmrStop_partial_solve_wit_39.
Proof.
  unfold OSTmrStop_partial_solve_wit_39, OSTmrStop_partial_solve_wit_39_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_40_pure : OSTmrStop_partial_solve_wit_40_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_40_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_40 : OSTmrStop_partial_solve_wit_40.
Proof.
  unfold OSTmrStop_partial_solve_wit_40, OSTmrStop_partial_solve_wit_40_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_41_pure : OSTmrStop_partial_solve_wit_41_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_41_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_41 : OSTmrStop_partial_solve_wit_41.
Proof.
  unfold OSTmrStop_partial_solve_wit_41, OSTmrStop_partial_solve_wit_41_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_42_pure : OSTmrStop_partial_solve_wit_42_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_42_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_42 : OSTmrStop_partial_solve_wit_42.
Proof.
  unfold OSTmrStop_partial_solve_wit_42, OSTmrStop_partial_solve_wit_42_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_43_pure : OSTmrStop_partial_solve_wit_43_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_43_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_43 : OSTmrStop_partial_solve_wit_43.
Proof.
  unfold OSTmrStop_partial_solve_wit_43, OSTmrStop_partial_solve_wit_43_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_44_pure : OSTmrStop_partial_solve_wit_44_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_44_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_44 : OSTmrStop_partial_solve_wit_44.
Proof.
  unfold OSTmrStop_partial_solve_wit_44, OSTmrStop_partial_solve_wit_44_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_45_pure : OSTmrStop_partial_solve_wit_45_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_45_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_45 : OSTmrStop_partial_solve_wit_45.
Proof.
  unfold OSTmrStop_partial_solve_wit_45, OSTmrStop_partial_solve_wit_45_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_46_pure : OSTmrStop_partial_solve_wit_46_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_46_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_46 : OSTmrStop_partial_solve_wit_46.
Proof.
  unfold OSTmrStop_partial_solve_wit_46, OSTmrStop_partial_solve_wit_46_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_47_pure : OSTmrStop_partial_solve_wit_47_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_47_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_47 : OSTmrStop_partial_solve_wit_47.
Proof.
  unfold OSTmrStop_partial_solve_wit_47, OSTmrStop_partial_solve_wit_47_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_48_pure : OSTmrStop_partial_solve_wit_48_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_48_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_48 : OSTmrStop_partial_solve_wit_48.
Proof.
  unfold OSTmrStop_partial_solve_wit_48, OSTmrStop_partial_solve_wit_48_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_49_pure : OSTmrStop_partial_solve_wit_49_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_49_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_49 : OSTmrStop_partial_solve_wit_49.
Proof.
  unfold OSTmrStop_partial_solve_wit_49, OSTmrStop_partial_solve_wit_49_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_50_pure : OSTmrStop_partial_solve_wit_50_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_50_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_50 : OSTmrStop_partial_solve_wit_50.
Proof.
  unfold OSTmrStop_partial_solve_wit_50, OSTmrStop_partial_solve_wit_50_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_51_pure : OSTmrStop_partial_solve_wit_51_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_51_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_51 : OSTmrStop_partial_solve_wit_51.
Proof.
  unfold OSTmrStop_partial_solve_wit_51, OSTmrStop_partial_solve_wit_51_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_52_pure : OSTmrStop_partial_solve_wit_52_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_52_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_52 : OSTmrStop_partial_solve_wit_52.
Proof.
  unfold OSTmrStop_partial_solve_wit_52, OSTmrStop_partial_solve_wit_52_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_53_pure : OSTmrStop_partial_solve_wit_53_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_53_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_53 : OSTmrStop_partial_solve_wit_53.
Proof.
  unfold OSTmrStop_partial_solve_wit_53, OSTmrStop_partial_solve_wit_53_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_54_pure : OSTmrStop_partial_solve_wit_54_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_54_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_54 : OSTmrStop_partial_solve_wit_54.
Proof.
  unfold OSTmrStop_partial_solve_wit_54, OSTmrStop_partial_solve_wit_54_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_55_pure : OSTmrStop_partial_solve_wit_55_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_55_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_55 : OSTmrStop_partial_solve_wit_55.
Proof.
  unfold OSTmrStop_partial_solve_wit_55, OSTmrStop_partial_solve_wit_55_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_56_pure : OSTmrStop_partial_solve_wit_56_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_56_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_56 : OSTmrStop_partial_solve_wit_56.
Proof.
  unfold OSTmrStop_partial_solve_wit_56, OSTmrStop_partial_solve_wit_56_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_57_pure : OSTmrStop_partial_solve_wit_57_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_57_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_57 : OSTmrStop_partial_solve_wit_57.
Proof.
  unfold OSTmrStop_partial_solve_wit_57, OSTmrStop_partial_solve_wit_57_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_58_pure : OSTmrStop_partial_solve_wit_58_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_58_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_58 : OSTmrStop_partial_solve_wit_58.
Proof.
  unfold OSTmrStop_partial_solve_wit_58, OSTmrStop_partial_solve_wit_58_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_59_pure : OSTmrStop_partial_solve_wit_59_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_59_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_59 : OSTmrStop_partial_solve_wit_59.
Proof.
  unfold OSTmrStop_partial_solve_wit_59, OSTmrStop_partial_solve_wit_59_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_60_pure : OSTmrStop_partial_solve_wit_60_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_60_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_60 : OSTmrStop_partial_solve_wit_60.
Proof.
  unfold OSTmrStop_partial_solve_wit_60, OSTmrStop_partial_solve_wit_60_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_61_pure : OSTmrStop_partial_solve_wit_61_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_61_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_61 : OSTmrStop_partial_solve_wit_61.
Proof.
  unfold OSTmrStop_partial_solve_wit_61, OSTmrStop_partial_solve_wit_61_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_62_pure : OSTmrStop_partial_solve_wit_62_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_62_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_62 : OSTmrStop_partial_solve_wit_62.
Proof.
  unfold OSTmrStop_partial_solve_wit_62, OSTmrStop_partial_solve_wit_62_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_63_pure : OSTmrStop_partial_solve_wit_63_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_63_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_63 : OSTmrStop_partial_solve_wit_63.
Proof.
  unfold OSTmrStop_partial_solve_wit_63, OSTmrStop_partial_solve_wit_63_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_64_pure : OSTmrStop_partial_solve_wit_64_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_64_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_64 : OSTmrStop_partial_solve_wit_64.
Proof.
  unfold OSTmrStop_partial_solve_wit_64, OSTmrStop_partial_solve_wit_64_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_65_pure : OSTmrStop_partial_solve_wit_65_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_65_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_65 : OSTmrStop_partial_solve_wit_65.
Proof.
  unfold OSTmrStop_partial_solve_wit_65, OSTmrStop_partial_solve_wit_65_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_66_pure : OSTmrStop_partial_solve_wit_66_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_66_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_66 : OSTmrStop_partial_solve_wit_66.
Proof.
  unfold OSTmrStop_partial_solve_wit_66, OSTmrStop_partial_solve_wit_66_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_67_pure : OSTmrStop_partial_solve_wit_67_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_67_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_67 : OSTmrStop_partial_solve_wit_67.
Proof.
  unfold OSTmrStop_partial_solve_wit_67, OSTmrStop_partial_solve_wit_67_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_68_pure : OSTmrStop_partial_solve_wit_68_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_68_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_68 : OSTmrStop_partial_solve_wit_68.
Proof.
  unfold OSTmrStop_partial_solve_wit_68, OSTmrStop_partial_solve_wit_68_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_69_pure : OSTmrStop_partial_solve_wit_69_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_69_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_69 : OSTmrStop_partial_solve_wit_69.
Proof.
  unfold OSTmrStop_partial_solve_wit_69, OSTmrStop_partial_solve_wit_69_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_70_pure : OSTmrStop_partial_solve_wit_70_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_70_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_70 : OSTmrStop_partial_solve_wit_70.
Proof.
  unfold OSTmrStop_partial_solve_wit_70, OSTmrStop_partial_solve_wit_70_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_71_pure : OSTmrStop_partial_solve_wit_71_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_71_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_71 : OSTmrStop_partial_solve_wit_71.
Proof.
  unfold OSTmrStop_partial_solve_wit_71, OSTmrStop_partial_solve_wit_71_aux; qcp_tmr_stop_fp_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_72 : OSTmrStop_partial_solve_wit_72.
Proof.
  unfold OSTmrStop_partial_solve_wit_72, OSTmrStop_partial_solve_wit_72_aux; intro H_pure;
    intros.
    qcp_entailer_bridge; unfold tmr_stop_call_stopped_status; lia.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_73 : OSTmrStop_partial_solve_wit_73.
Proof.
  unfold OSTmrStop_partial_solve_wit_73, OSTmrStop_partial_solve_wit_73_aux; intro H_pure;
    intros.
    qcp_entailer_bridge; unfold tmr_stop_call_stopped_status; lia.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_74_pure : OSTmrStop_partial_solve_wit_74_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_74_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_74 : OSTmrStop_partial_solve_wit_74.
Proof.
  unfold OSTmrStop_partial_solve_wit_74, OSTmrStop_partial_solve_wit_74_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_75_pure : OSTmrStop_partial_solve_wit_75_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_75_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_75 : OSTmrStop_partial_solve_wit_75.
Proof.
  unfold OSTmrStop_partial_solve_wit_75, OSTmrStop_partial_solve_wit_75_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_76_pure : OSTmrStop_partial_solve_wit_76_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_76_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_76 : OSTmrStop_partial_solve_wit_76.
Proof.
  unfold OSTmrStop_partial_solve_wit_76, OSTmrStop_partial_solve_wit_76_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_77_pure : OSTmrStop_partial_solve_wit_77_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_77_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_77 : OSTmrStop_partial_solve_wit_77.
Proof.
  unfold OSTmrStop_partial_solve_wit_77, OSTmrStop_partial_solve_wit_77_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_78_pure : OSTmrStop_partial_solve_wit_78_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_78_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_78 : OSTmrStop_partial_solve_wit_78.
Proof.
  unfold OSTmrStop_partial_solve_wit_78, OSTmrStop_partial_solve_wit_78_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_79_pure : OSTmrStop_partial_solve_wit_79_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_79_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_79 : OSTmrStop_partial_solve_wit_79.
Proof.
  unfold OSTmrStop_partial_solve_wit_79, OSTmrStop_partial_solve_wit_79_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_80_pure : OSTmrStop_partial_solve_wit_80_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_80_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_80 : OSTmrStop_partial_solve_wit_80.
Proof.
  unfold OSTmrStop_partial_solve_wit_80, OSTmrStop_partial_solve_wit_80_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_81_pure : OSTmrStop_partial_solve_wit_81_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_81_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_81 : OSTmrStop_partial_solve_wit_81.
Proof.
  unfold OSTmrStop_partial_solve_wit_81, OSTmrStop_partial_solve_wit_81_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_82_pure : OSTmrStop_partial_solve_wit_82_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_82_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_82 : OSTmrStop_partial_solve_wit_82.
Proof.
  unfold OSTmrStop_partial_solve_wit_82, OSTmrStop_partial_solve_wit_82_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_83_pure : OSTmrStop_partial_solve_wit_83_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_83_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_83 : OSTmrStop_partial_solve_wit_83.
Proof.
  unfold OSTmrStop_partial_solve_wit_83, OSTmrStop_partial_solve_wit_83_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_84_pure : OSTmrStop_partial_solve_wit_84_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_84_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_84 : OSTmrStop_partial_solve_wit_84.
Proof.
  unfold OSTmrStop_partial_solve_wit_84, OSTmrStop_partial_solve_wit_84_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_85_pure : OSTmrStop_partial_solve_wit_85_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_85_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_85 : OSTmrStop_partial_solve_wit_85.
Proof.
  unfold OSTmrStop_partial_solve_wit_85, OSTmrStop_partial_solve_wit_85_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_86_pure : OSTmrStop_partial_solve_wit_86_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_86_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_86 : OSTmrStop_partial_solve_wit_86.
Proof.
  unfold OSTmrStop_partial_solve_wit_86, OSTmrStop_partial_solve_wit_86_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_87_pure : OSTmrStop_partial_solve_wit_87_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_87_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_87 : OSTmrStop_partial_solve_wit_87.
Proof.
  unfold OSTmrStop_partial_solve_wit_87, OSTmrStop_partial_solve_wit_87_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_88_pure : OSTmrStop_partial_solve_wit_88_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_88_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_88 : OSTmrStop_partial_solve_wit_88.
Proof.
  unfold OSTmrStop_partial_solve_wit_88, OSTmrStop_partial_solve_wit_88_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_89_pure : OSTmrStop_partial_solve_wit_89_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_89_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_89 : OSTmrStop_partial_solve_wit_89.
Proof.
  unfold OSTmrStop_partial_solve_wit_89, OSTmrStop_partial_solve_wit_89_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_90_pure : OSTmrStop_partial_solve_wit_90_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_90_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_90 : OSTmrStop_partial_solve_wit_90.
Proof.
  unfold OSTmrStop_partial_solve_wit_90, OSTmrStop_partial_solve_wit_90_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_91_pure : OSTmrStop_partial_solve_wit_91_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_91_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_91 : OSTmrStop_partial_solve_wit_91.
Proof.
  unfold OSTmrStop_partial_solve_wit_91, OSTmrStop_partial_solve_wit_91_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_92_pure : OSTmrStop_partial_solve_wit_92_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_92_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_92 : OSTmrStop_partial_solve_wit_92.
Proof.
  unfold OSTmrStop_partial_solve_wit_92, OSTmrStop_partial_solve_wit_92_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_93_pure : OSTmrStop_partial_solve_wit_93_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_93_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_93 : OSTmrStop_partial_solve_wit_93.
Proof.
  unfold OSTmrStop_partial_solve_wit_93, OSTmrStop_partial_solve_wit_93_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_94_pure : OSTmrStop_partial_solve_wit_94_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_94_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_94 : OSTmrStop_partial_solve_wit_94.
Proof.
  unfold OSTmrStop_partial_solve_wit_94, OSTmrStop_partial_solve_wit_94_aux; qcp_tmr_stop_fast.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_95_pure : OSTmrStop_partial_solve_wit_95_pure.
Proof.
  unfold OSTmrStop_partial_solve_wit_95_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTmrStop_partial_solve_wit_95 : OSTmrStop_partial_solve_wit_95.
Proof.
  unfold OSTmrStop_partial_solve_wit_95, OSTmrStop_partial_solve_wit_95_aux; qcp_tmr_stop_fast.
Qed.

