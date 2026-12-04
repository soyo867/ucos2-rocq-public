From Ucos2Verify.VC.code.flag Require Import flag_create_goal flag_create_proof_auto_checked flag_create_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_create_proof_auto_checked.
  Include flag_create_proof_manual.
End VC_Correctness.
