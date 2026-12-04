From Ucos2Verify.VC.code.sched Require Import sched_continuation_goal sched_continuation_proof_auto_checked sched_continuation_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sched_continuation_proof_auto_checked.
  Include sched_continuation_proof_manual.
End VC_Correctness.
