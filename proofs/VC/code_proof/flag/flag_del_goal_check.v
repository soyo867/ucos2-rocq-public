From Ucos2Verify.VC.code.flag Require Import flag_del_goal flag_del_proof_auto_checked flag_del_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_del_proof_auto_checked.
  Include flag_del_proof_manual.
End VC_Correctness.
