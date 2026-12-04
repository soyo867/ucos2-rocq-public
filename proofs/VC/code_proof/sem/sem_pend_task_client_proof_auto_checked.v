From SimpleC.Verification Require Import VCPrelude.
From Ucos2Verify.VC.code.sem Require Import sem_pend_task_client_goal.
Require Import Ucos2Verify.lib.stable_glob_vars.
Require Import Ucos2Verify.lib.ucos2_verify_state_def.
Require Import Ucos2Verify.lib.ucos2_verify_inv.
Require Import Ucos2Verify.lib.interrupt.
Require Import Ucos2Verify.lib.task.
Require Import Ucos2Verify.lib.task_storage.
Require Import Ucos2Verify.lib.event.
Require Import Ucos2Verify.lib.sem.
Require Import Ucos2Verify.lib.flag_fields_resources.
Require Import Ucos2Verify.lib.mutex_query_spec.
Require Import Ucos2Verify.VC.code.sched.spec.kernel_call_save_heap_spec.
Require Import Ucos2Verify.VC.code.task.spec.task_stack_coverage_spec.
Require Import Ucos2Verify.VC.code.core.spec.kernel_stack_world_spec.
Require Import Ucos2Verify.VC.code.task.spec.task_tcb_init_stack_interface_spec.
Require Import Ucos2Verify.VC.code.event.spec.event_task_remove_spec.
Require Import Ucos2Verify.VC.code.sched.spec.kernel_stack_call_history_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_query_call_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_call_spec.
Require Import Ucos2Verify.VC.code.event.spec.event_task_wait_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_checkpoint_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_stack_interface_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_phase_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_clear_status_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_clear_status_phase_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_acquire_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_return_source_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_restore_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_program_spec.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_task_client_clear_status_pend_spec.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_task_client_return_fields_spec.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_task_source_multi_pointer_spec.
Require Import Ucos2Verify.VC.code.flag.spec.flag_pend_call_protocol.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_source_fields_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_continuation_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_resource_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_wait_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_cleanup_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_sched_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_call_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_fields_sched_source_spec.
Require Import Ucos2Verify.VC.code.sched.spec.sched_fields_continuation_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_phase_interface_spec.
Require Import Ucos2Verify.VC.code.sched.spec.kernel_call_modular_spec.
Require Import Ucos2Verify.VC.code.sched.spec.sched_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_modular_call_spec.
Require Import Ucos2Verify.VC.code.sched.spec.task_resume_spec.
Require Import Ucos2Verify.lib.sched.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_task_client_case_lib.
Require Import Ucos2Verify.VC.code.sem.spec.sem_pend_client_sched_call_spec.
Import UCOS2_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
From MonadLib Require Import Monad.
From MonadLib.StateRelMonad Require Export StateRelBasic safeexec_lib.
Import Monad MonadNotation.
Local Open Scope monad_scope.
Local Open Scope sac.
Require Ucos2Verify.VC.code.sem.spec.sem_pend_task_client_annotation_spec.
Require Ucos2Verify.VC.code.sched.spec.kernel_continuation_world_spec.
Require Ucos2Verify.VC.code.sched.spec.sched_call_protocol_spec Ucos2Verify.lib.kernel_runtime_inv.
Require Ucos2Verify.VC.code.sched.spec.kernel_c_idle_frames_spec.
Require Ucos2Verify.VC.code.timer.spec.tmr_task_unlock_fields_spec.
Require Ucos2Verify.VC.code.sem.spec.sem_pend_spec.
Require Ucos2Verify.lib.error_codes Ucos2Verify.lib.ucos2_spatial.
Import Ucos2Verify.VC.code.sem.spec.sem_pend_task_client_annotation_spec.
Import Ucos2Verify.VC.code.sched.spec.kernel_continuation_world_spec.
Import Ucos2Verify.VC.code.sched.spec.sched_call_protocol_spec Ucos2Verify.lib.kernel_runtime_inv.
Import Ucos2Verify.VC.code.sched.spec.kernel_c_idle_frames_spec.
Import Ucos2Verify.VC.code.timer.spec.tmr_task_unlock_fields_spec.
Import Ucos2Verify.VC.code.sem.spec.sem_pend_spec.
Import Ucos2Verify.lib.error_codes Ucos2Verify.lib.ucos2_spatial.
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

Local Fixpoint qcp_sep_list (l : list Assertion) : Assertion :=
  match l with
  | nil => emp
  | cons a l' => a ** qcp_sep_list l'
  end.

Local Lemma qcp_sep_list_app : forall l1 l2,
  qcp_sep_list (l1 ++ l2) --||-- qcp_sep_list l1 ** qcp_sep_list l2.
Proof.
  induction l1 as [| a l1 IH]; intros l2; cbn [app qcp_sep_list].
  - rewrite logic_equiv_sepcon_comm, logic_equiv_sepcon_emp; reflexivity.
  - rewrite IH, logic_equiv_sepcon_assoc; reflexivity.
Qed.

Local Lemma qcp_sep_list_perm : forall l1 l2,
  Permutation l1 l2 -> qcp_sep_list l1 |-- qcp_sep_list l2.
Proof.
  intros l1 l2 Hperm; induction Hperm; cbn [qcp_sep_list].
  - apply derivable1_refl.
  - apply derivable1_sepcon_mono; [apply derivable1_refl | exact IHHperm].
  - rewrite (logic_equiv_sepcon_assoc y x (qcp_sep_list l)).
    rewrite (logic_equiv_sepcon_comm y x).
    rewrite <- logic_equiv_sepcon_assoc.
    apply derivable1_refl.
  - eapply derivable1_trans; [exact IHHperm1 | exact IHHperm2].
Qed.

Local Lemma qcp_to_sep_list_atom : forall a, a |-- qcp_sep_list (a :: nil).
Proof. intros a; cbn [qcp_sep_list]; rewrite logic_equiv_sepcon_emp; apply derivable1_refl. Qed.

Local Lemma qcp_to_sep_list_app : forall P Q l1 l2,
  P |-- qcp_sep_list l1 -> Q |-- qcp_sep_list l2 -> P ** Q |-- qcp_sep_list (l1 ++ l2).
Proof.
  intros P Q l1 l2 HP HQ; rewrite qcp_sep_list_app.
  apply derivable1_sepcon_mono; assumption.
Qed.

Local Lemma qcp_from_sep_list_atom : forall a, qcp_sep_list (a :: nil) |-- a.
Proof. intros a; cbn [qcp_sep_list]; rewrite logic_equiv_sepcon_emp; apply derivable1_refl. Qed.

Local Lemma qcp_from_sep_list_app : forall P Q l1 l2,
  qcp_sep_list l1 |-- P -> qcp_sep_list l2 |-- Q -> qcp_sep_list (l1 ++ l2) |-- P ** Q.
Proof.
  intros P Q l1 l2 HP HQ; rewrite qcp_sep_list_app.
  apply derivable1_sepcon_mono; assumption.
Qed.

Local Fixpoint qcp_remove (n : nat) (l : list Assertion) : option (Assertion * list Assertion) :=
  match n, l with
  | O, a :: rest => Some (a, rest)
  | S n', a :: rest =>
      match qcp_remove n' rest with
      | Some (b, rest') => Some (b, a :: rest')
      | None => None
      end
  | _, nil => None
  end.

Local Lemma qcp_remove_perm : forall n l a l',
  qcp_remove n l = Some (a, l') -> Permutation l (a :: l').
Proof.
  induction n as [| n IH]; intros [| h t] a l' H; cbn in H; try discriminate.
  - injection H as -> ->; apply Permutation_refl.
  - destruct (qcp_remove n t) as [[b t']|] eqn:E; try discriminate.
    inversion H; subst; clear H.
    eapply perm_trans; [apply perm_skip; apply IH; exact E | apply perm_swap].
Qed.

Local Lemma qcp_perm_step : forall n x xs ys ys',
  qcp_remove n ys = Some (x, ys') ->
  Permutation xs ys' ->
  Permutation (x :: xs) ys.
Proof.
  intros n x xs ys ys' Hrem Hrest.
  eapply perm_trans; [apply perm_skip; exact Hrest | apply Permutation_sym; eapply qcp_remove_perm; exact Hrem].
Qed.

Local Ltac qcp_find_idx x l :=
  match l with
  | x :: _ => constr:(O)
  | _ :: ?rest => let k := qcp_find_idx x rest in constr:(S k)
  end.

Local Ltac qcp_solve_perm :=
  repeat lazymatch goal with
  | |- Permutation nil nil => apply perm_nil
  | |- Permutation (?x :: ?xs) (?x :: ?ys) => apply perm_skip
  | |- Permutation (?x :: ?xs) ?ys =>
      let n := qcp_find_idx x ys in
      eapply (qcp_perm_step n); [ cbn [qcp_remove]; reflexivity | ]
  end.

Local Ltac qcp_to_sep_list :=
  lazymatch goal with
  | |- ?P ** ?Q |-- _ => apply qcp_to_sep_list_app; [ qcp_to_sep_list | qcp_to_sep_list ]
  | |- _ |-- _ => apply qcp_to_sep_list_atom
  end.

Local Ltac qcp_from_sep_list :=
  lazymatch goal with
  | |- _ |-- ?P ** ?Q => apply qcp_from_sep_list_app; [ qcp_from_sep_list | qcp_from_sep_list ]
  | |- _ |-- _ => apply qcp_from_sep_list_atom
  end.

Local Ltac qcp_ac_perm :=
  eapply derivable1_trans;
  [ qcp_to_sep_list
  | eapply derivable1_trans;
    [ apply qcp_sep_list_perm
    | qcp_from_sep_list ] ];
  cbn [app]; qcp_solve_perm.

Local Ltac qcp_peel_pure_fast :=
  repeat match goal with
  | |- _ |-- _ && “ _ ” => apply qcp_andp_r; [ | apply dump_spatial_left; first [ assumption | reflexivity | lia ] ]
  | |- _ |-- “ _ ” && _ => apply qcp_andp_r; [ apply dump_spatial_left; first [ assumption | reflexivity | lia ] | ]
  | |- _ |-- (?A && ?B) && ?C => apply qcp_andp_r; [ qcp_peel_pure_fast | ]
  | |- _ |-- “ _ ” => apply dump_spatial_left; first [ assumption | reflexivity | lia ]
  end.


Local Ltac qcp_spatial_finish :=
  first [
    solve [apply derivable1_refl]
  | solve [qcp_ac_perm]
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
  | |- _ |-- _ => first [ solve [qcp_ac_perm] | try sepcon_assoc_change; sepcon_cancel ]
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
  | |- _ |-- _ => first [ solve [qcp_ac_perm] | try sepcon_assoc_change; sepcon_cancel ]
  end.


Lemma proof_of_OSSemPend_safety_wit_1 : OSSemPend_safety_wit_1.
Proof.
  unfold OSSemPend_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_2 : OSSemPend_safety_wit_2.
Proof.
  unfold OSSemPend_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_3 : OSSemPend_safety_wit_3.
Proof.
  unfold OSSemPend_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_4 : OSSemPend_safety_wit_4.
Proof.
  unfold OSSemPend_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_5 : OSSemPend_safety_wit_5.
Proof.
  unfold OSSemPend_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_6 : OSSemPend_safety_wit_6.
Proof.
  unfold OSSemPend_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_7 : OSSemPend_safety_wit_7.
Proof.
  unfold OSSemPend_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_8 : OSSemPend_safety_wit_8.
Proof.
  unfold OSSemPend_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_9 : OSSemPend_safety_wit_9.
Proof.
  unfold OSSemPend_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_10 : OSSemPend_safety_wit_10.
Proof.
  unfold OSSemPend_safety_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_11 : OSSemPend_safety_wit_11.
Proof.
  unfold OSSemPend_safety_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_12 : OSSemPend_safety_wit_12.
Proof.
  unfold OSSemPend_safety_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_13 : OSSemPend_safety_wit_13.
Proof.
  unfold OSSemPend_safety_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_14 : OSSemPend_safety_wit_14.
Proof.
  unfold OSSemPend_safety_wit_14; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_15 : OSSemPend_safety_wit_15.
Proof.
  unfold OSSemPend_safety_wit_15; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_16 : OSSemPend_safety_wit_16.
Proof.
  unfold OSSemPend_safety_wit_16; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_17 : OSSemPend_safety_wit_17.
Proof.
  unfold OSSemPend_safety_wit_17; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_18 : OSSemPend_safety_wit_18.
Proof.
  unfold OSSemPend_safety_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_19 : OSSemPend_safety_wit_19.
Proof.
  unfold OSSemPend_safety_wit_19; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_20 : OSSemPend_safety_wit_20.
Proof.
  unfold OSSemPend_safety_wit_20; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_21 : OSSemPend_safety_wit_21.
Proof.
  unfold OSSemPend_safety_wit_21; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_22 : OSSemPend_safety_wit_22.
Proof.
  unfold OSSemPend_safety_wit_22; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_23 : OSSemPend_safety_wit_23.
Proof.
  unfold OSSemPend_safety_wit_23; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_24 : OSSemPend_safety_wit_24.
Proof.
  unfold OSSemPend_safety_wit_24; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_25 : OSSemPend_safety_wit_25.
Proof.
  unfold OSSemPend_safety_wit_25; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_26 : OSSemPend_safety_wit_26.
Proof.
  unfold OSSemPend_safety_wit_26; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_27 : OSSemPend_safety_wit_27.
Proof.
  unfold OSSemPend_safety_wit_27; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_28 : OSSemPend_safety_wit_28.
Proof.
  unfold OSSemPend_safety_wit_28; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_29 : OSSemPend_safety_wit_29.
Proof.
  unfold OSSemPend_safety_wit_29; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_30 : OSSemPend_safety_wit_30.
Proof.
  unfold OSSemPend_safety_wit_30; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_safety_wit_31 : OSSemPend_safety_wit_31.
Proof.
  unfold OSSemPend_safety_wit_31; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_entail_wit_1_1 : OSSemPend_entail_wit_1_1.
Proof.
  unfold OSSemPend_entail_wit_1_1; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_entail_wit_1_2 : OSSemPend_entail_wit_1_2.
Proof.
  unfold OSSemPend_entail_wit_1_2; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_entail_wit_1_3 : OSSemPend_entail_wit_1_3.
Proof.
  unfold OSSemPend_entail_wit_1_3; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_1 : OSSemPend_partial_solve_wit_1.
Proof.
  unfold OSSemPend_partial_solve_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_2 : OSSemPend_partial_solve_wit_2.
Proof.
  unfold OSSemPend_partial_solve_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_3 : OSSemPend_partial_solve_wit_3.
Proof.
  unfold OSSemPend_partial_solve_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_4 : OSSemPend_partial_solve_wit_4.
Proof.
  unfold OSSemPend_partial_solve_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_5 : OSSemPend_partial_solve_wit_5.
Proof.
  unfold OSSemPend_partial_solve_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_6 : OSSemPend_partial_solve_wit_6.
Proof.
  unfold OSSemPend_partial_solve_wit_6; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_7 : OSSemPend_partial_solve_wit_7.
Proof.
  unfold OSSemPend_partial_solve_wit_7; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_8 : OSSemPend_partial_solve_wit_8.
Proof.
  unfold OSSemPend_partial_solve_wit_8; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_9 : OSSemPend_partial_solve_wit_9.
Proof.
  unfold OSSemPend_partial_solve_wit_9; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_10 : OSSemPend_partial_solve_wit_10.
Proof.
  unfold OSSemPend_partial_solve_wit_10; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_11_pure : OSSemPend_partial_solve_wit_11_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_11 : OSSemPend_partial_solve_wit_11.
Proof.
  unfold OSSemPend_partial_solve_wit_11, OSSemPend_partial_solve_wit_11_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_12_pure : OSSemPend_partial_solve_wit_12_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_12_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_12 : OSSemPend_partial_solve_wit_12.
Proof.
  unfold OSSemPend_partial_solve_wit_12, OSSemPend_partial_solve_wit_12_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_13_pure : OSSemPend_partial_solve_wit_13_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_13 : OSSemPend_partial_solve_wit_13.
Proof.
  unfold OSSemPend_partial_solve_wit_13, OSSemPend_partial_solve_wit_13_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_14_pure : OSSemPend_partial_solve_wit_14_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_14 : OSSemPend_partial_solve_wit_14.
Proof.
  unfold OSSemPend_partial_solve_wit_14, OSSemPend_partial_solve_wit_14_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_15_pure : OSSemPend_partial_solve_wit_15_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_15_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_15 : OSSemPend_partial_solve_wit_15.
Proof.
  unfold OSSemPend_partial_solve_wit_15, OSSemPend_partial_solve_wit_15_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_16_pure : OSSemPend_partial_solve_wit_16_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_16_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_16 : OSSemPend_partial_solve_wit_16.
Proof.
  unfold OSSemPend_partial_solve_wit_16, OSSemPend_partial_solve_wit_16_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_17_pure : OSSemPend_partial_solve_wit_17_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_17 : OSSemPend_partial_solve_wit_17.
Proof.
  unfold OSSemPend_partial_solve_wit_17, OSSemPend_partial_solve_wit_17_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_18_pure : OSSemPend_partial_solve_wit_18_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_18_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_18 : OSSemPend_partial_solve_wit_18.
Proof.
  unfold OSSemPend_partial_solve_wit_18, OSSemPend_partial_solve_wit_18_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_19_pure : OSSemPend_partial_solve_wit_19_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_19_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_19 : OSSemPend_partial_solve_wit_19.
Proof.
  unfold OSSemPend_partial_solve_wit_19, OSSemPend_partial_solve_wit_19_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_20_pure : OSSemPend_partial_solve_wit_20_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_20_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_20 : OSSemPend_partial_solve_wit_20.
Proof.
  unfold OSSemPend_partial_solve_wit_20, OSSemPend_partial_solve_wit_20_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_21_pure : OSSemPend_partial_solve_wit_21_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_21_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_21 : OSSemPend_partial_solve_wit_21.
Proof.
  unfold OSSemPend_partial_solve_wit_21, OSSemPend_partial_solve_wit_21_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_22 : OSSemPend_partial_solve_wit_22.
Proof.
  unfold OSSemPend_partial_solve_wit_22; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_23 : OSSemPend_partial_solve_wit_23.
Proof.
  unfold OSSemPend_partial_solve_wit_23; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_24_pure : OSSemPend_partial_solve_wit_24_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_24_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_24 : OSSemPend_partial_solve_wit_24.
Proof.
  unfold OSSemPend_partial_solve_wit_24, OSSemPend_partial_solve_wit_24_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_25_pure : OSSemPend_partial_solve_wit_25_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_25_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_25 : OSSemPend_partial_solve_wit_25.
Proof.
  unfold OSSemPend_partial_solve_wit_25, OSSemPend_partial_solve_wit_25_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_26_pure : OSSemPend_partial_solve_wit_26_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_26_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_26 : OSSemPend_partial_solve_wit_26.
Proof.
  unfold OSSemPend_partial_solve_wit_26, OSSemPend_partial_solve_wit_26_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_27_pure : OSSemPend_partial_solve_wit_27_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_27_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_27 : OSSemPend_partial_solve_wit_27.
Proof.
  unfold OSSemPend_partial_solve_wit_27, OSSemPend_partial_solve_wit_27_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_28_pure : OSSemPend_partial_solve_wit_28_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_28_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_28 : OSSemPend_partial_solve_wit_28.
Proof.
  unfold OSSemPend_partial_solve_wit_28, OSSemPend_partial_solve_wit_28_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_29_pure : OSSemPend_partial_solve_wit_29_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_29_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_29 : OSSemPend_partial_solve_wit_29.
Proof.
  unfold OSSemPend_partial_solve_wit_29, OSSemPend_partial_solve_wit_29_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_30_pure : OSSemPend_partial_solve_wit_30_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_30_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_30 : OSSemPend_partial_solve_wit_30.
Proof.
  unfold OSSemPend_partial_solve_wit_30, OSSemPend_partial_solve_wit_30_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_31_pure : OSSemPend_partial_solve_wit_31_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_31_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_31 : OSSemPend_partial_solve_wit_31.
Proof.
  unfold OSSemPend_partial_solve_wit_31, OSSemPend_partial_solve_wit_31_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_32_pure : OSSemPend_partial_solve_wit_32_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_32_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_32 : OSSemPend_partial_solve_wit_32.
Proof.
  unfold OSSemPend_partial_solve_wit_32, OSSemPend_partial_solve_wit_32_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_33_pure : OSSemPend_partial_solve_wit_33_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_33_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_33 : OSSemPend_partial_solve_wit_33.
Proof.
  unfold OSSemPend_partial_solve_wit_33, OSSemPend_partial_solve_wit_33_aux; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_34 : OSSemPend_partial_solve_wit_34.
Proof.
  unfold OSSemPend_partial_solve_wit_34; qcp_t15_subst.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_35 : OSSemPend_partial_solve_wit_35.
Proof.
  unfold OSSemPend_partial_solve_wit_35; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_36 : OSSemPend_partial_solve_wit_36.
Proof.
  unfold OSSemPend_partial_solve_wit_36; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_37 : OSSemPend_partial_solve_wit_37.
Proof.
  unfold OSSemPend_partial_solve_wit_37; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_38 : OSSemPend_partial_solve_wit_38.
Proof.
  unfold OSSemPend_partial_solve_wit_38; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_39_pure : OSSemPend_partial_solve_wit_39_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_39_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_39 : OSSemPend_partial_solve_wit_39.
Proof.
  unfold OSSemPend_partial_solve_wit_39, OSSemPend_partial_solve_wit_39_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_40_pure : OSSemPend_partial_solve_wit_40_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_40_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_40 : OSSemPend_partial_solve_wit_40.
Proof.
  unfold OSSemPend_partial_solve_wit_40, OSSemPend_partial_solve_wit_40_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_41_pure : OSSemPend_partial_solve_wit_41_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_41_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_41 : OSSemPend_partial_solve_wit_41.
Proof.
  unfold OSSemPend_partial_solve_wit_41, OSSemPend_partial_solve_wit_41_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_42_pure : OSSemPend_partial_solve_wit_42_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_42_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_42 : OSSemPend_partial_solve_wit_42.
Proof.
  unfold OSSemPend_partial_solve_wit_42, OSSemPend_partial_solve_wit_42_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_43_pure : OSSemPend_partial_solve_wit_43_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_43_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_43 : OSSemPend_partial_solve_wit_43.
Proof.
  unfold OSSemPend_partial_solve_wit_43, OSSemPend_partial_solve_wit_43_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_44 : OSSemPend_partial_solve_wit_44.
Proof.
  unfold OSSemPend_partial_solve_wit_44; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_45 : OSSemPend_partial_solve_wit_45.
Proof.
  unfold OSSemPend_partial_solve_wit_45; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_46_pure : OSSemPend_partial_solve_wit_46_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_46_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_46 : OSSemPend_partial_solve_wit_46.
Proof.
  unfold OSSemPend_partial_solve_wit_46, OSSemPend_partial_solve_wit_46_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_47_pure : OSSemPend_partial_solve_wit_47_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_47_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_47 : OSSemPend_partial_solve_wit_47.
Proof.
  unfold OSSemPend_partial_solve_wit_47, OSSemPend_partial_solve_wit_47_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_48_pure : OSSemPend_partial_solve_wit_48_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_48_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_48 : OSSemPend_partial_solve_wit_48.
Proof.
  unfold OSSemPend_partial_solve_wit_48, OSSemPend_partial_solve_wit_48_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_49_pure : OSSemPend_partial_solve_wit_49_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_49_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_49 : OSSemPend_partial_solve_wit_49.
Proof.
  unfold OSSemPend_partial_solve_wit_49, OSSemPend_partial_solve_wit_49_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_50_pure : OSSemPend_partial_solve_wit_50_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_50_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_50 : OSSemPend_partial_solve_wit_50.
Proof.
  unfold OSSemPend_partial_solve_wit_50, OSSemPend_partial_solve_wit_50_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_51_pure : OSSemPend_partial_solve_wit_51_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_51_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_51 : OSSemPend_partial_solve_wit_51.
Proof.
  unfold OSSemPend_partial_solve_wit_51, OSSemPend_partial_solve_wit_51_aux.
  intros _; intros.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_52_pure : OSSemPend_partial_solve_wit_52_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_52_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_52 : OSSemPend_partial_solve_wit_52.
Proof.
  unfold OSSemPend_partial_solve_wit_52, OSSemPend_partial_solve_wit_52_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_53_pure : OSSemPend_partial_solve_wit_53_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_53_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_53 : OSSemPend_partial_solve_wit_53.
Proof.
  unfold OSSemPend_partial_solve_wit_53, OSSemPend_partial_solve_wit_53_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_54_pure : OSSemPend_partial_solve_wit_54_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_54_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_54 : OSSemPend_partial_solve_wit_54.
Proof.
  unfold OSSemPend_partial_solve_wit_54, OSSemPend_partial_solve_wit_54_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_55_pure : OSSemPend_partial_solve_wit_55_pure.
Proof.
  unfold OSSemPend_partial_solve_wit_55_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSSemPend_partial_solve_wit_55 : OSSemPend_partial_solve_wit_55.
Proof.
  unfold OSSemPend_partial_solve_wit_55, OSSemPend_partial_solve_wit_55_aux; qcp_t15_fast.
Qed.

Lemma proof_of_OSSemPend_which_implies_wit_5 : OSSemPend_which_implies_wit_5.
Proof.
  unfold OSSemPend_which_implies_wit_5; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSSemPend_which_implies_wit_11 : OSSemPend_which_implies_wit_11.
Proof.
  unfold OSSemPend_which_implies_wit_11; intros.
  apply exp_right_exists; exists current_2.
  apply exp_right_exists; exists entry_2.
  apply exp_right_exists; exists first_returned_2.
  qcp_peel_pure_fast.
  qcp_ac_perm.
Qed.

