From Ucos2Verify.VC.code.core Require Import task_stat_stk_chk_goal task_stat_stk_chk_proof_auto_checked task_stat_stk_chk_proof_manual.

Module VC_Correctness : VC_Correct.
  Include task_stat_stk_chk_proof_auto_checked.
  Include task_stat_stk_chk_proof_manual.
End VC_Correctness.
