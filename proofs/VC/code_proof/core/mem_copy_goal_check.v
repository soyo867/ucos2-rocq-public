From Ucos2Verify.VC.code.core Require Import mem_copy_goal mem_copy_proof_auto_checked mem_copy_proof_manual.

Module VC_Correctness : VC_Correct.
  Include mem_copy_proof_auto_checked.
  Include mem_copy_proof_manual.
End VC_Correctness.
