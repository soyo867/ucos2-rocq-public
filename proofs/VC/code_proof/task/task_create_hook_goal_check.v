From Ucos2Verify.VC.code.task Require Import task_create_hook_goal task_create_hook_proof_auto_checked task_create_hook_proof_manual.

Module VC_Correctness : VC_Correct.
  Include task_create_hook_proof_auto_checked.
  Include task_create_hook_proof_manual.
End VC_Correctness.
