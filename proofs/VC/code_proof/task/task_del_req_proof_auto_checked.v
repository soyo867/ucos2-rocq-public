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
From Ucos2Verify.VC.code.task Require Import task_del_req_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.task.spec.task_del_req_spec.
Import UCOS2_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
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
Local Ltac qcp_t_split_entail :=
  intros;
  qcp_split_andp;
  match goal with
  | |- _ |-- “ _ ” => apply dump_spatial_left; qcp_pure_nia
  | |- ?P |-- ?P => apply derivable1_refl
  | |- _ |-- _ => try subst; entailer!; try qcp_pure_nia
  end.

Lemma proof_of_OSTaskDelReq_safety_wit_1 : OSTaskDelReq_safety_wit_1.
Proof.
  unfold OSTaskDelReq_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_2 : OSTaskDelReq_safety_wit_2.
Proof.
  unfold OSTaskDelReq_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_3 : OSTaskDelReq_safety_wit_3.
Proof.
  unfold OSTaskDelReq_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_4 : OSTaskDelReq_safety_wit_4.
Proof.
  unfold OSTaskDelReq_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_5 : OSTaskDelReq_safety_wit_5.
Proof.
  unfold OSTaskDelReq_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_6 : OSTaskDelReq_safety_wit_6.
Proof.
  unfold OSTaskDelReq_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_7 : OSTaskDelReq_safety_wit_7.
Proof.
  unfold OSTaskDelReq_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_8 : OSTaskDelReq_safety_wit_8.
Proof.
  unfold OSTaskDelReq_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_9 : OSTaskDelReq_safety_wit_9.
Proof.
  unfold OSTaskDelReq_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_10 : OSTaskDelReq_safety_wit_10.
Proof.
  unfold OSTaskDelReq_safety_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_safety_wit_11 : OSTaskDelReq_safety_wit_11.
Proof.
  unfold OSTaskDelReq_safety_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_1 : OSTaskDelReq_partial_solve_wit_1.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_1; qcp_t_split_entail.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_2 : OSTaskDelReq_partial_solve_wit_2.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_3_pure : OSTaskDelReq_partial_solve_wit_3_pure.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_3 : OSTaskDelReq_partial_solve_wit_3.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_3, OSTaskDelReq_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_4 : OSTaskDelReq_partial_solve_wit_4.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_5 : OSTaskDelReq_partial_solve_wit_5.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_6_pure : OSTaskDelReq_partial_solve_wit_6_pure.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_6 : OSTaskDelReq_partial_solve_wit_6.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_6, OSTaskDelReq_partial_solve_wit_6_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_7_pure : OSTaskDelReq_partial_solve_wit_7_pure.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_7_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_7 : OSTaskDelReq_partial_solve_wit_7.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_7, OSTaskDelReq_partial_solve_wit_7_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_8_pure : OSTaskDelReq_partial_solve_wit_8_pure.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_8_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskDelReq_partial_solve_wit_8 : OSTaskDelReq_partial_solve_wit_8.
Proof.
  unfold OSTaskDelReq_partial_solve_wit_8, OSTaskDelReq_partial_solve_wit_8_aux; qcp_t_split_cancel.
Qed.

