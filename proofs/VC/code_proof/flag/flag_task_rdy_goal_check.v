From Ucos2Verify.VC.code.flag Require Import flag_task_rdy_goal flag_task_rdy_proof_auto_checked flag_task_rdy_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_task_rdy_proof_auto_checked.
  Include flag_task_rdy_proof_manual.
End VC_Correctness.
