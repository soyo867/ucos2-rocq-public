From Ucos2Verify.VC.code.flag Require Import flag_post_goal flag_post_proof_auto_checked flag_post_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_post_proof_auto_checked.
  Include flag_post_proof_manual.
End VC_Correctness.
