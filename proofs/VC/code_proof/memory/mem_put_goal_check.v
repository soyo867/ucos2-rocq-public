From Ucos2Verify.VC.code.memory Require Import mem_put_goal mem_put_proof_auto_checked mem_put_proof_manual.

Module VC_Correctness : VC_Correct.
  Include mem_put_proof_auto_checked.
  Include mem_put_proof_manual.
End VC_Correctness.
