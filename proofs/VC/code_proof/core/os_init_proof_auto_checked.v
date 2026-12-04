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
From Ucos2Verify.VC.code.core Require Import os_init_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.interrupt.spec.os_init_hook_begin_spec.
Require Import Ucos2Verify.VC.code.core.spec.init_misc_spec.
Require Import Ucos2Verify.VC.code.sched.spec.init_rdy_list_spec.
Require Import Ucos2Verify.VC.code.core.spec.init_tcb_list_selected_spec.
Require Import Ucos2Verify.VC.code.event.spec.init_event_list_spec.
Require Import Ucos2Verify.VC.code.flag.spec.flag_init_spec.
Require Import Ucos2Verify.VC.code.memory.spec.mem_init_spec.
Require Import Ucos2Verify.VC.code.queue.spec.q_init_generic_spec.
Require Import Ucos2Verify.VC.code.core.spec.init_task_idle_continuation_spec.
Require Import Ucos2Verify.VC.code.core.spec.init_task_stat_continuation_spec.
Require Import Ucos2Verify.VC.code.timer.spec.tmr_init_spec.
Require Import Ucos2Verify.VC.code.interrupt.spec.os_init_hook_end_spec.
Require Import Ucos2Verify.VC.code.core.spec.os_debug_init_spec.
Require Import Ucos2Verify.VC.code.core.spec.os_init_spec.
Import TaskStateDef SchedStateDef UCOS2_C_Rules.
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

Lemma proof_of_OSInit_partial_solve_wit_1 : OSInit_partial_solve_wit_1.
Proof.
  unfold OSInit_partial_solve_wit_1; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_2_pure : OSInit_partial_solve_wit_2_pure.
Proof.
  unfold OSInit_partial_solve_wit_2_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_2 : OSInit_partial_solve_wit_2.
Proof.
  unfold OSInit_partial_solve_wit_2, OSInit_partial_solve_wit_2_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_3 : OSInit_partial_solve_wit_3.
Proof.
  unfold OSInit_partial_solve_wit_3; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_4 : OSInit_partial_solve_wit_4.
Proof.
  unfold OSInit_partial_solve_wit_4; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_5_pure : OSInit_partial_solve_wit_5_pure.
Proof.
  unfold OSInit_partial_solve_wit_5_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_5 : OSInit_partial_solve_wit_5.
Proof.
  unfold OSInit_partial_solve_wit_5, OSInit_partial_solve_wit_5_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_6 : OSInit_partial_solve_wit_6.
Proof.
  unfold OSInit_partial_solve_wit_6; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_7 : OSInit_partial_solve_wit_7.
Proof.
  unfold OSInit_partial_solve_wit_7; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_8 : OSInit_partial_solve_wit_8.
Proof.
  unfold OSInit_partial_solve_wit_8; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_9 : OSInit_partial_solve_wit_9.
Proof.
  unfold OSInit_partial_solve_wit_9; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_10 : OSInit_partial_solve_wit_10.
Proof.
  unfold OSInit_partial_solve_wit_10; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_11_pure : OSInit_partial_solve_wit_11_pure.
Proof.
  unfold OSInit_partial_solve_wit_11_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_11 : OSInit_partial_solve_wit_11.
Proof.
  unfold OSInit_partial_solve_wit_11, OSInit_partial_solve_wit_11_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_12 : OSInit_partial_solve_wit_12.
Proof.
  unfold OSInit_partial_solve_wit_12; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_13 : OSInit_partial_solve_wit_13.
Proof.
  unfold OSInit_partial_solve_wit_13; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_14_pure : OSInit_partial_solve_wit_14_pure.
Proof.
  unfold OSInit_partial_solve_wit_14_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_14 : OSInit_partial_solve_wit_14.
Proof.
  unfold OSInit_partial_solve_wit_14, OSInit_partial_solve_wit_14_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_15 : OSInit_partial_solve_wit_15.
Proof.
  unfold OSInit_partial_solve_wit_15; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_16 : OSInit_partial_solve_wit_16.
Proof.
  unfold OSInit_partial_solve_wit_16; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_17_pure : OSInit_partial_solve_wit_17_pure.
Proof.
  unfold OSInit_partial_solve_wit_17_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_17 : OSInit_partial_solve_wit_17.
Proof.
  unfold OSInit_partial_solve_wit_17, OSInit_partial_solve_wit_17_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_18 : OSInit_partial_solve_wit_18.
Proof.
  unfold OSInit_partial_solve_wit_18; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_19 : OSInit_partial_solve_wit_19.
Proof.
  unfold OSInit_partial_solve_wit_19; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_20_pure : OSInit_partial_solve_wit_20_pure.
Proof.
  unfold OSInit_partial_solve_wit_20_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_20 : OSInit_partial_solve_wit_20.
Proof.
  unfold OSInit_partial_solve_wit_20, OSInit_partial_solve_wit_20_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_21 : OSInit_partial_solve_wit_21.
Proof.
  unfold OSInit_partial_solve_wit_21; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_22 : OSInit_partial_solve_wit_22.
Proof.
  unfold OSInit_partial_solve_wit_22; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_23_pure : OSInit_partial_solve_wit_23_pure.
Proof.
  unfold OSInit_partial_solve_wit_23_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_23 : OSInit_partial_solve_wit_23.
Proof.
  unfold OSInit_partial_solve_wit_23, OSInit_partial_solve_wit_23_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_24 : OSInit_partial_solve_wit_24.
Proof.
  unfold OSInit_partial_solve_wit_24; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_25 : OSInit_partial_solve_wit_25.
Proof.
  unfold OSInit_partial_solve_wit_25; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_26 : OSInit_partial_solve_wit_26.
Proof.
  unfold OSInit_partial_solve_wit_26; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_27_pure : OSInit_partial_solve_wit_27_pure.
Proof.
  unfold OSInit_partial_solve_wit_27_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_27 : OSInit_partial_solve_wit_27.
Proof.
  unfold OSInit_partial_solve_wit_27, OSInit_partial_solve_wit_27_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_28 : OSInit_partial_solve_wit_28.
Proof.
  unfold OSInit_partial_solve_wit_28; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_29 : OSInit_partial_solve_wit_29.
Proof.
  unfold OSInit_partial_solve_wit_29; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_30_pure : OSInit_partial_solve_wit_30_pure.
Proof.
  unfold OSInit_partial_solve_wit_30_pure; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_30 : OSInit_partial_solve_wit_30.
Proof.
  unfold OSInit_partial_solve_wit_30, OSInit_partial_solve_wit_30_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_31 : OSInit_partial_solve_wit_31.
Proof.
  unfold OSInit_partial_solve_wit_31; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_32 : OSInit_partial_solve_wit_32.
Proof.
  unfold OSInit_partial_solve_wit_32; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_33 : OSInit_partial_solve_wit_33.
Proof.
  unfold OSInit_partial_solve_wit_33, OSInit_partial_solve_wit_33_aux; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_34 : OSInit_partial_solve_wit_34.
Proof.
  unfold OSInit_partial_solve_wit_34; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_35 : OSInit_partial_solve_wit_35.
Proof.
  unfold OSInit_partial_solve_wit_35; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_36 : OSInit_partial_solve_wit_36.
Proof.
  unfold OSInit_partial_solve_wit_36; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_37 : OSInit_partial_solve_wit_37.
Proof.
  unfold OSInit_partial_solve_wit_37; qcp_t_split_cancel.
Qed.

Lemma proof_of_OSInit_partial_solve_wit_38 : OSInit_partial_solve_wit_38.
Proof.
  unfold OSInit_partial_solve_wit_38; qcp_t_split_cancel.
Qed.

