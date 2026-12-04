From Ucos2Verify.VC.code.timer Require Import tmr_create_goal tmr_create_proof_auto_checked tmr_create_proof_manual.

Module VC_Correctness : VC_Correct.
  Include tmr_create_proof_auto_checked.
  Include tmr_create_proof_manual.
End VC_Correctness.
