From Ucos2Verify.VC.code.flag Require Import flag_name_get_goal flag_name_get_proof_auto_checked flag_name_get_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_name_get_proof_auto_checked.
  Include flag_name_get_proof_manual.
End VC_Correctness.
