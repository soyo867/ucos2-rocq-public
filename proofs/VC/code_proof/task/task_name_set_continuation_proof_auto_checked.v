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
From Ucos2Verify.VC.code.task Require Import task_name_set_continuation_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.task.spec.task_name_set_continuation_spec.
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

Lemma proof_of_OSTaskNameSet_safety_wit_1 : OSTaskNameSet_safety_wit_1.
Proof.
  unfold OSTaskNameSet_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_2 : OSTaskNameSet_safety_wit_2.
Proof.
  unfold OSTaskNameSet_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_3 : OSTaskNameSet_safety_wit_3.
Proof.
  unfold OSTaskNameSet_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_4 : OSTaskNameSet_safety_wit_4.
Proof.
  unfold OSTaskNameSet_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_5 : OSTaskNameSet_safety_wit_5.
Proof.
  unfold OSTaskNameSet_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_6 : OSTaskNameSet_safety_wit_6.
Proof.
  unfold OSTaskNameSet_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_7 : OSTaskNameSet_safety_wit_7.
Proof.
  unfold OSTaskNameSet_safety_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_8 : OSTaskNameSet_safety_wit_8.
Proof.
  unfold OSTaskNameSet_safety_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_safety_wit_9 : OSTaskNameSet_safety_wit_9.
Proof.
  unfold OSTaskNameSet_safety_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_entail_wit_4_1 : OSTaskNameSet_entail_wit_4_1.
Proof.
  unfold OSTaskNameSet_entail_wit_4_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_1 : OSTaskNameSet_partial_solve_wit_1.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_1; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_2 : OSTaskNameSet_partial_solve_wit_2.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_3 : OSTaskNameSet_partial_solve_wit_3.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_4 : OSTaskNameSet_partial_solve_wit_4.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_5 : OSTaskNameSet_partial_solve_wit_5.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_6 : OSTaskNameSet_partial_solve_wit_6.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_7 : OSTaskNameSet_partial_solve_wit_7.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_8 : OSTaskNameSet_partial_solve_wit_8.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_9 : OSTaskNameSet_partial_solve_wit_9.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_10 : OSTaskNameSet_partial_solve_wit_10.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_11 : OSTaskNameSet_partial_solve_wit_11.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_11; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_12 : OSTaskNameSet_partial_solve_wit_12.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_13_pure : OSTaskNameSet_partial_solve_wit_13_pure.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_13 : OSTaskNameSet_partial_solve_wit_13.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_13, OSTaskNameSet_partial_solve_wit_13_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_14 : OSTaskNameSet_partial_solve_wit_14.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_14; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_15_pure : OSTaskNameSet_partial_solve_wit_15_pure.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_15_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_15 : OSTaskNameSet_partial_solve_wit_15.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_15, OSTaskNameSet_partial_solve_wit_15_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_16 : OSTaskNameSet_partial_solve_wit_16.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_16; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_17_pure : OSTaskNameSet_partial_solve_wit_17_pure.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_17 : OSTaskNameSet_partial_solve_wit_17.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_17, OSTaskNameSet_partial_solve_wit_17_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_18 : OSTaskNameSet_partial_solve_wit_18.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_19_pure : OSTaskNameSet_partial_solve_wit_19_pure.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_19_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSTaskNameSet_partial_solve_wit_19 : OSTaskNameSet_partial_solve_wit_19.
Proof.
  unfold OSTaskNameSet_partial_solve_wit_19, OSTaskNameSet_partial_solve_wit_19_aux; qcp_t_split_cancel.
Qed.

