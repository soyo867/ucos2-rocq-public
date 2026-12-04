From Ucos2Verify.VC.code.flag Require Import flag_unlink_goal flag_unlink_proof_auto_checked flag_unlink_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_unlink_proof_auto_checked.
  Include flag_unlink_proof_manual.
End VC_Correctness.
