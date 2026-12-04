From Ucos2Verify.VC.code.core Require Import stat_init_goal stat_init_proof_auto_checked stat_init_proof_manual.

Module VC_Correctness : VC_Correct.
  Include stat_init_proof_auto_checked.
  Include stat_init_proof_manual.
End VC_Correctness.
