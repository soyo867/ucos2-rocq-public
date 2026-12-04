From Ucos2Verify.VC.code.task Require Import app_task_return_hook_goal app_task_return_hook_proof_auto_checked app_task_return_hook_proof_manual.

Module VC_Correctness : VC_Correct.
  Include app_task_return_hook_proof_auto_checked.
  Include app_task_return_hook_proof_manual.
End VC_Correctness.
