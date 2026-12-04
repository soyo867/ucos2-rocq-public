From Ucos2Verify.VC.code.sem Require Import accept_goal accept_proof_auto_checked accept_proof_manual.

Module VC_Correctness : VC_Correct.
  Include accept_proof_auto_checked.
  Include accept_proof_manual.
End VC_Correctness.
