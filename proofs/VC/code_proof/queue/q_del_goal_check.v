From Ucos2Verify.VC.code.queue Require Import q_del_goal q_del_proof_auto_checked q_del_proof_manual.

Module VC_Correctness : VC_Correct.
  Include q_del_proof_auto_checked.
  Include q_del_proof_manual.
End VC_Correctness.
