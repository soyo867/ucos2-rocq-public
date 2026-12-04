From Ucos2Verify.VC.code.core Require Import init_task_idle_phase_goal init_task_idle_phase_proof_auto_checked init_task_idle_phase_proof_manual.

Module VC_Correctness : VC_Correct.
  Include init_task_idle_phase_proof_auto_checked.
  Include init_task_idle_phase_proof_manual.
End VC_Correctness.
