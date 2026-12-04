From Ucos2Verify.VC.code.queue Require Import q_query_goal q_query_proof_auto_checked q_query_proof_manual.

Module VC_Correctness : VC_Correct.
  Include q_query_proof_auto_checked.
  Include q_query_proof_manual.
End VC_Correctness.
