From Ucos2Verify.VC.code.task Require Import task_create_stack_goal task_create_stack_proof_auto_checked task_create_stack_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include task_create_stack_proof_auto_checked.
  Include task_create_stack_proof_manual.
End VC_Correctness.
