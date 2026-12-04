From Ucos2Verify.VC.code.timer Require Import tmr_task_goal tmr_task_proof_auto_checked tmr_task_proof_manual.

Module VC_Correctness : VC_Correct.
  Include tmr_task_proof_auto_checked.
  Include tmr_task_proof_manual.
End VC_Correctness.
