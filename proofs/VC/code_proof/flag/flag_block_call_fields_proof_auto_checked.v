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
From Ucos2Verify.VC.code.flag Require Import flag_block_call_fields_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.lib.stable_glob_vars Ucos2Verify.lib.ucos2_verify_state_def Ucos2Verify.lib.ucos2_rules_lib.
Require Import Ucos2Verify.lib.task Ucos2Verify.lib.task_storage Ucos2Verify.lib.sched Ucos2Verify.lib.flag Ucos2Verify.lib.flag_execution.
Require Import Ucos2Verify.VC.code.flag.spec.flag_block_call_fields_spec.
Import UCOS2_C_Rules TaskStateDef SchedStateDef.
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

Lemma proof_of_OS_FlagBlock_safety_wit_1 : OS_FlagBlock_safety_wit_1.
Proof.
  unfold OS_FlagBlock_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_safety_wit_2 : OS_FlagBlock_safety_wit_2.
Proof.
  unfold OS_FlagBlock_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_return_wit_1 : OS_FlagBlock_return_wit_1.
Proof.
  unfold OS_FlagBlock_return_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_1_pure : OS_FlagBlock_partial_solve_wit_1_pure.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_1_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_1 : OS_FlagBlock_partial_solve_wit_1.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_1, OS_FlagBlock_partial_solve_wit_1_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_2_pure : OS_FlagBlock_partial_solve_wit_2_pure.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_2 : OS_FlagBlock_partial_solve_wit_2.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_2, OS_FlagBlock_partial_solve_wit_2_aux; qcp_t_split_entail.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_3_pure : OS_FlagBlock_partial_solve_wit_3_pure.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_3 : OS_FlagBlock_partial_solve_wit_3.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_3, OS_FlagBlock_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_4_pure : OS_FlagBlock_partial_solve_wit_4_pure.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_4_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_4 : OS_FlagBlock_partial_solve_wit_4.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_4, OS_FlagBlock_partial_solve_wit_4_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_5_pure : OS_FlagBlock_partial_solve_wit_5_pure.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagBlock_partial_solve_wit_5 : OS_FlagBlock_partial_solve_wit_5.
Proof.
  unfold OS_FlagBlock_partial_solve_wit_5, OS_FlagBlock_partial_solve_wit_5_aux; qcp_t_split_cancel.
Qed.

