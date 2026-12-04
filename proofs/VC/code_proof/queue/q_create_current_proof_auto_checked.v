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
From Ucos2Verify.VC.code.queue Require Import q_create_current_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.queue.spec.q_create_proof_helpers.
Require Import Ucos2Verify.lib.stable_glob_vars Ucos2Verify.lib.ucos2_verify_state_def.
Require Import Ucos2Verify.lib.ucos2_verify_inv Ucos2Verify.lib.event_pool Ucos2Verify.lib.queue_core.
Require Import Ucos2Verify.lib.event.
Require Import Ucos2Verify.lib.interrupt Ucos2Verify.VC.code.sched.spec.sched_spec.
Require Import Ucos2Verify.VC.code.task.spec.task_tcb_init_stack_interface_spec.
Require Import Ucos2Verify.VC.code.sched.spec.kernel_call_modular_spec.
Require Import Ucos2Verify.VC.code.event.spec.event_wait_list_init_spec.
Require Import Ucos2Verify.VC.code.event.spec.event_create_spec.
Require Import Ucos2Verify.VC.code.sem.spec.sem_create_source_spec.
From MonadLib Require Import Monad.
From MonadLib.StateRelMonad Require Export StateRelBasic safeexec_lib.
Import Monad MonadNotation UCOS2_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope monad_scope.
Local Open Scope sac.

(* Machine-checked proofs for all generated auto obligations (0 Admitted). *)
Local Lemma qcp_andp_r : forall (P A B : Assertion),
  P |-- A -> P |-- B -> P |-- A && B.
Proof. intros P A B HA HB st Hs; split; auto. Qed.

Local Ltac qcp_pure_ultra :=
  first [
    assumption
  | reflexivity
  | match goal with |- _ <= _ => lia | |- _ < _ => lia | |- _ >= _ => lia | |- _ > _ => lia end
  | lia
  | easy
  | match goal with |- _ = _ => congruence | |- _ <> _ => congruence | |- False => congruence end
  ].

Local Ltac qcp_pure_nia :=
  first [ qcp_pure_ultra | nia | congruence ].

Local Ltac qcp_split_andp :=
  repeat match goal with |- _ |-- _ && _ => apply qcp_andp_r end.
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

Lemma proof_of_OSQCreate_safety_wit_1 : OSQCreate_safety_wit_1.
Proof.
  unfold OSQCreate_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_2 : OSQCreate_safety_wit_2.
Proof.
  unfold OSQCreate_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_3 : OSQCreate_safety_wit_3.
Proof.
  unfold OSQCreate_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_4 : OSQCreate_safety_wit_4.
Proof.
  unfold OSQCreate_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_5 : OSQCreate_safety_wit_5.
Proof.
  unfold OSQCreate_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_6 : OSQCreate_safety_wit_6.
Proof.
  unfold OSQCreate_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_7 : OSQCreate_safety_wit_7.
Proof.
  unfold OSQCreate_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_8 : OSQCreate_safety_wit_8.
Proof.
  unfold OSQCreate_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_9 : OSQCreate_safety_wit_9.
Proof.
  unfold OSQCreate_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_safety_wit_10 : OSQCreate_safety_wit_10.
Proof.
  unfold OSQCreate_safety_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_entail_wit_13_1 : OSQCreate_entail_wit_13_1.
Proof.
  unfold OSQCreate_entail_wit_13_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_entail_wit_13_2 : OSQCreate_entail_wit_13_2.
Proof.
  unfold OSQCreate_entail_wit_13_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_return_wit_1 : OSQCreate_return_wit_1.
Proof.
  unfold OSQCreate_return_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_1 : OSQCreate_partial_solve_wit_1.
Proof.
  unfold OSQCreate_partial_solve_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_2_pure : OSQCreate_partial_solve_wit_2_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_2 : OSQCreate_partial_solve_wit_2.
Proof.
  unfold OSQCreate_partial_solve_wit_2, OSQCreate_partial_solve_wit_2_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_3_pure : OSQCreate_partial_solve_wit_3_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_3 : OSQCreate_partial_solve_wit_3.
Proof.
  unfold OSQCreate_partial_solve_wit_3, OSQCreate_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_4 : OSQCreate_partial_solve_wit_4.
Proof.
  unfold OSQCreate_partial_solve_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_5 : OSQCreate_partial_solve_wit_5.
Proof.
  unfold OSQCreate_partial_solve_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_6_pure : OSQCreate_partial_solve_wit_6_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_6 : OSQCreate_partial_solve_wit_6.
Proof.
  unfold OSQCreate_partial_solve_wit_6, OSQCreate_partial_solve_wit_6_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_7_pure : OSQCreate_partial_solve_wit_7_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_7_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_7 : OSQCreate_partial_solve_wit_7.
Proof.
  unfold OSQCreate_partial_solve_wit_7, OSQCreate_partial_solve_wit_7_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_8 : OSQCreate_partial_solve_wit_8.
Proof.
  unfold OSQCreate_partial_solve_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_9 : OSQCreate_partial_solve_wit_9.
Proof.
  unfold OSQCreate_partial_solve_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_10_pure : OSQCreate_partial_solve_wit_10_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_10 : OSQCreate_partial_solve_wit_10.
Proof.
  unfold OSQCreate_partial_solve_wit_10, OSQCreate_partial_solve_wit_10_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_11_pure : OSQCreate_partial_solve_wit_11_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_11 : OSQCreate_partial_solve_wit_11.
Proof.
  unfold OSQCreate_partial_solve_wit_11, OSQCreate_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_12 : OSQCreate_partial_solve_wit_12.
Proof.
  unfold OSQCreate_partial_solve_wit_12; qcp_t_split_entail.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_13 : OSQCreate_partial_solve_wit_13.
Proof.
  unfold OSQCreate_partial_solve_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_14_pure : OSQCreate_partial_solve_wit_14_pure.
Proof.
  unfold OSQCreate_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSQCreate_partial_solve_wit_14 : OSQCreate_partial_solve_wit_14.
Proof.
  unfold OSQCreate_partial_solve_wit_14, OSQCreate_partial_solve_wit_14_aux; qcp_t_split_cancel.
Qed.

