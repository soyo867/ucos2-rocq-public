From Ucos2Verify.VC.code.task Require Import task_del_hook_goal task_del_hook_proof_auto_checked task_del_hook_proof_manual.

Module VC_Correctness : VC_Correct.
  Include task_del_hook_proof_auto_checked.
  Include task_del_hook_proof_manual.
End VC_Correctness.
