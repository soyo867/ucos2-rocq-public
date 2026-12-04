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
From Ucos2Verify.VC.code.flag Require Import flag_unlink_fields_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.lib.stable_glob_vars Ucos2Verify.lib.ucos2_verify_state_def Ucos2Verify.lib.ucos2_rules_lib.
Require Import Ucos2Verify.lib.flag Ucos2Verify.lib.task Ucos2Verify.lib.flag_node_fields Ucos2Verify.lib.flag_fields_resources.
Require Import Ucos2Verify.VC.code.flag.spec.flag_unlink_spec Ucos2Verify.VC.code.flag.spec.flag_unlink_fields_spec.
Import UCOS2_C_Rules TaskStateDef.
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

Lemma proof_of_OS_FlagUnlink_safety_wit_1 : OS_FlagUnlink_safety_wit_1.
Proof.
  unfold OS_FlagUnlink_safety_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_safety_wit_2 : OS_FlagUnlink_safety_wit_2.
Proof.
  unfold OS_FlagUnlink_safety_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_safety_wit_3 : OS_FlagUnlink_safety_wit_3.
Proof.
  unfold OS_FlagUnlink_safety_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_safety_wit_4 : OS_FlagUnlink_safety_wit_4.
Proof.
  unfold OS_FlagUnlink_safety_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_safety_wit_5 : OS_FlagUnlink_safety_wit_5.
Proof.
  unfold OS_FlagUnlink_safety_wit_5; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_safety_wit_6 : OS_FlagUnlink_safety_wit_6.
Proof.
  unfold OS_FlagUnlink_safety_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_return_wit_1 : OS_FlagUnlink_return_wit_1.
Proof.
  unfold OS_FlagUnlink_return_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_return_wit_2 : OS_FlagUnlink_return_wit_2.
Proof.
  unfold OS_FlagUnlink_return_wit_2; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_1 : OS_FlagUnlink_partial_solve_wit_1.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_1; qcp_t_split_subst_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_2_pure : OS_FlagUnlink_partial_solve_wit_2_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_2 : OS_FlagUnlink_partial_solve_wit_2.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_2, OS_FlagUnlink_partial_solve_wit_2_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_3_pure : OS_FlagUnlink_partial_solve_wit_3_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_3_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_3 : OS_FlagUnlink_partial_solve_wit_3.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_3, OS_FlagUnlink_partial_solve_wit_3_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_4_pure : OS_FlagUnlink_partial_solve_wit_4_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_4_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_4 : OS_FlagUnlink_partial_solve_wit_4.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_4, OS_FlagUnlink_partial_solve_wit_4_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_5_pure : OS_FlagUnlink_partial_solve_wit_5_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_5 : OS_FlagUnlink_partial_solve_wit_5.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_5, OS_FlagUnlink_partial_solve_wit_5_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_6_pure : OS_FlagUnlink_partial_solve_wit_6_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_6_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_6 : OS_FlagUnlink_partial_solve_wit_6.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_6, OS_FlagUnlink_partial_solve_wit_6_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_7_pure : OS_FlagUnlink_partial_solve_wit_7_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_7_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_7 : OS_FlagUnlink_partial_solve_wit_7.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_7, OS_FlagUnlink_partial_solve_wit_7_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_8_pure : OS_FlagUnlink_partial_solve_wit_8_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_8_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_8 : OS_FlagUnlink_partial_solve_wit_8.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_8, OS_FlagUnlink_partial_solve_wit_8_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_9_pure : OS_FlagUnlink_partial_solve_wit_9_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_9_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_9 : OS_FlagUnlink_partial_solve_wit_9.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_9, OS_FlagUnlink_partial_solve_wit_9_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_10_pure : OS_FlagUnlink_partial_solve_wit_10_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_10_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_10 : OS_FlagUnlink_partial_solve_wit_10.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_10, OS_FlagUnlink_partial_solve_wit_10_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_11_pure : OS_FlagUnlink_partial_solve_wit_11_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_11 : OS_FlagUnlink_partial_solve_wit_11.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_11, OS_FlagUnlink_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_12_pure : OS_FlagUnlink_partial_solve_wit_12_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_12_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_12 : OS_FlagUnlink_partial_solve_wit_12.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_12, OS_FlagUnlink_partial_solve_wit_12_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_13_pure : OS_FlagUnlink_partial_solve_wit_13_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_13_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_13 : OS_FlagUnlink_partial_solve_wit_13.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_13, OS_FlagUnlink_partial_solve_wit_13_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_14_pure : OS_FlagUnlink_partial_solve_wit_14_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_14 : OS_FlagUnlink_partial_solve_wit_14.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_14, OS_FlagUnlink_partial_solve_wit_14_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_15_pure : OS_FlagUnlink_partial_solve_wit_15_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_15_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_15 : OS_FlagUnlink_partial_solve_wit_15.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_15, OS_FlagUnlink_partial_solve_wit_15_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_16_pure : OS_FlagUnlink_partial_solve_wit_16_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_16_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_16 : OS_FlagUnlink_partial_solve_wit_16.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_16, OS_FlagUnlink_partial_solve_wit_16_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_17_pure : OS_FlagUnlink_partial_solve_wit_17_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_17 : OS_FlagUnlink_partial_solve_wit_17.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_17, OS_FlagUnlink_partial_solve_wit_17_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_18_pure : OS_FlagUnlink_partial_solve_wit_18_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_18_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_18 : OS_FlagUnlink_partial_solve_wit_18.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_18, OS_FlagUnlink_partial_solve_wit_18_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_19_pure : OS_FlagUnlink_partial_solve_wit_19_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_19_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_19 : OS_FlagUnlink_partial_solve_wit_19.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_19, OS_FlagUnlink_partial_solve_wit_19_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_20_pure : OS_FlagUnlink_partial_solve_wit_20_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_20_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_20 : OS_FlagUnlink_partial_solve_wit_20.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_20, OS_FlagUnlink_partial_solve_wit_20_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_21_pure : OS_FlagUnlink_partial_solve_wit_21_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_21_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_21 : OS_FlagUnlink_partial_solve_wit_21.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_21, OS_FlagUnlink_partial_solve_wit_21_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_22_pure : OS_FlagUnlink_partial_solve_wit_22_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_22_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_22 : OS_FlagUnlink_partial_solve_wit_22.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_22, OS_FlagUnlink_partial_solve_wit_22_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_23_pure : OS_FlagUnlink_partial_solve_wit_23_pure.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_23_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OS_FlagUnlink_partial_solve_wit_23 : OS_FlagUnlink_partial_solve_wit_23.
Proof.
  unfold OS_FlagUnlink_partial_solve_wit_23, OS_FlagUnlink_partial_solve_wit_23_aux; qcp_t_split_cancel.
Qed.

