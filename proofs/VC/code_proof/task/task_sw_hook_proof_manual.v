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
From Ucos2Verify.VC.code.task Require Import task_sw_hook_goal.
From Ucos2Verify.VC.code.task Require Import task_sw_hook_proof_auto_checked.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules.
Require Import Ucos2Verify.VC.code.task.spec.task_sw_hook_spec.
Import UCOS2_C_Rules.
Local Open Scope sac.

Lemma proof_of_OSTaskSwHook_return_wit_1 : OSTaskSwHook_return_wit_1.
Proof.
  left; intros.
  pose proof (task_sw_hook_step_of_app sg state state PreH1).
  entailer!.
Qed. 

