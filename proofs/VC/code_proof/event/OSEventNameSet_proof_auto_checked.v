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
From Ucos2Verify.VC.code.event Require Import OSEventNameSet_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.lib.ucos2_rules_lib.
Require Import Ucos2Verify.lib.ucos2_verify_state_def.
Require Import Ucos2Verify.lib.interrupt.
Require Import Ucos2Verify.VC.code.event.spec.event_name_set_call_spec.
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

Lemma proof_of_OSEventNameSet_safety_wit_1 : OSEventNameSet_safety_wit_1.
Proof.
  unfold OSEventNameSet_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_2 : OSEventNameSet_safety_wit_2.
Proof.
  unfold OSEventNameSet_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_3 : OSEventNameSet_safety_wit_3.
Proof.
  unfold OSEventNameSet_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_4 : OSEventNameSet_safety_wit_4.
Proof.
  unfold OSEventNameSet_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_5 : OSEventNameSet_safety_wit_5.
Proof.
  unfold OSEventNameSet_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_6 : OSEventNameSet_safety_wit_6.
Proof.
  unfold OSEventNameSet_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_7 : OSEventNameSet_safety_wit_7.
Proof.
  unfold OSEventNameSet_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_8 : OSEventNameSet_safety_wit_8.
Proof.
  unfold OSEventNameSet_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_9 : OSEventNameSet_safety_wit_9.
Proof.
  unfold OSEventNameSet_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_safety_wit_10 : OSEventNameSet_safety_wit_10.
Proof.
  unfold OSEventNameSet_safety_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_1_pure : OSEventNameSet_partial_solve_wit_1_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_1_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_1 : OSEventNameSet_partial_solve_wit_1.
Proof.
  unfold OSEventNameSet_partial_solve_wit_1, OSEventNameSet_partial_solve_wit_1_aux; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_2_pure : OSEventNameSet_partial_solve_wit_2_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_2 : OSEventNameSet_partial_solve_wit_2.
Proof.
  unfold OSEventNameSet_partial_solve_wit_2, OSEventNameSet_partial_solve_wit_2_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_3_pure : OSEventNameSet_partial_solve_wit_3_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_3 : OSEventNameSet_partial_solve_wit_3.
Proof.
  unfold OSEventNameSet_partial_solve_wit_3, OSEventNameSet_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_4_pure : OSEventNameSet_partial_solve_wit_4_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_4_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_4 : OSEventNameSet_partial_solve_wit_4.
Proof.
  unfold OSEventNameSet_partial_solve_wit_4, OSEventNameSet_partial_solve_wit_4_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_5_pure : OSEventNameSet_partial_solve_wit_5_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_5 : OSEventNameSet_partial_solve_wit_5.
Proof.
  unfold OSEventNameSet_partial_solve_wit_5, OSEventNameSet_partial_solve_wit_5_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_6 : OSEventNameSet_partial_solve_wit_6.
Proof.
  unfold OSEventNameSet_partial_solve_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_7 : OSEventNameSet_partial_solve_wit_7.
Proof.
  unfold OSEventNameSet_partial_solve_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_8 : OSEventNameSet_partial_solve_wit_8.
Proof.
  unfold OSEventNameSet_partial_solve_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_9 : OSEventNameSet_partial_solve_wit_9.
Proof.
  unfold OSEventNameSet_partial_solve_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_10_pure : OSEventNameSet_partial_solve_wit_10_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_10 : OSEventNameSet_partial_solve_wit_10.
Proof.
  unfold OSEventNameSet_partial_solve_wit_10, OSEventNameSet_partial_solve_wit_10_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_11_pure : OSEventNameSet_partial_solve_wit_11_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_11 : OSEventNameSet_partial_solve_wit_11.
Proof.
  unfold OSEventNameSet_partial_solve_wit_11, OSEventNameSet_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_12_pure : OSEventNameSet_partial_solve_wit_12_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_12_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_12 : OSEventNameSet_partial_solve_wit_12.
Proof.
  unfold OSEventNameSet_partial_solve_wit_12, OSEventNameSet_partial_solve_wit_12_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_13_pure : OSEventNameSet_partial_solve_wit_13_pure.
Proof.
  unfold OSEventNameSet_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSEventNameSet_partial_solve_wit_13 : OSEventNameSet_partial_solve_wit_13.
Proof.
  unfold OSEventNameSet_partial_solve_wit_13, OSEventNameSet_partial_solve_wit_13_aux; qcp_t_split_cancel.
Qed.

