From Ucos2Verify.VC.code.sem Require Import create_goal create_proof_auto_checked create_proof_manual.

Module VC_Correctness : VC_Correct.
  Include create_proof_auto_checked.
  Include create_proof_manual.
End VC_Correctness.
