From Ucos2Verify.VC.code.flag Require Import flag_init_selected_goal flag_init_selected_proof_auto_checked flag_init_selected_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_init_selected_proof_auto_checked.
  Include flag_init_selected_proof_manual.
End VC_Correctness.
