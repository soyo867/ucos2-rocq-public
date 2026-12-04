From Ucos2Verify.VC.code.memory Require Import mem_query_goal mem_query_proof_auto_checked mem_query_proof_manual.

Module VC_Correctness : VC_Correct.
  Include mem_query_proof_auto_checked.
  Include mem_query_proof_manual.
End VC_Correctness.
