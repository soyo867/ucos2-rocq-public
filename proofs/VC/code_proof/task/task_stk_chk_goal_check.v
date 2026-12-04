From Ucos2Verify.VC.code.task Require Import task_stk_chk_goal task_stk_chk_proof_auto_checked task_stk_chk_proof_manual.

Module VC_Correctness : VC_Correct.
  Include task_stk_chk_proof_auto_checked.
  Include task_stk_chk_proof_manual.
End VC_Correctness.
