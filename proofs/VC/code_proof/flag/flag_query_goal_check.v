From Ucos2Verify.VC.code.flag Require Import flag_query_goal flag_query_proof_auto_checked flag_query_proof_manual.

Module VC_Correctness : VC_Correct.
  Include flag_query_proof_auto_checked.
  Include flag_query_proof_manual.
End VC_Correctness.
