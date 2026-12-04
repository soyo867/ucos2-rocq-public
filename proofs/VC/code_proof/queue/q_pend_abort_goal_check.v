From Ucos2Verify.VC.code.queue Require Import q_pend_abort_goal q_pend_abort_proof_auto_checked q_pend_abort_proof_manual.

Module VC_Correctness : VC_Correct.
  Include q_pend_abort_proof_auto_checked.
  Include q_pend_abort_proof_manual.
End VC_Correctness.
