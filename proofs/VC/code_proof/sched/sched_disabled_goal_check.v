From Ucos2Verify.VC.code.sched Require Import sched_disabled_goal sched_disabled_proof_auto_checked sched_disabled_proof_manual.

Module VC_Correctness : VC_Correct.
  Include sched_disabled_proof_auto_checked.
  Include sched_disabled_proof_manual.
End VC_Correctness.
