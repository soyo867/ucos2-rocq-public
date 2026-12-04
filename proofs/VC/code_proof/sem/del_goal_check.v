From Ucos2Verify.VC.code.sem Require Import del_goal del_proof_auto_checked del_proof_manual.

Module VC_Correctness : VC_Correct.
  Include del_proof_auto_checked.
  Include del_proof_manual.
End VC_Correctness.
