From Ucos2Verify.VC.code.event Require Import init_event_list_named_goal init_event_list_named_proof_auto_checked init_event_list_named_proof_manual.

Module VC_Correctness : VC_Correct.
  Include init_event_list_named_proof_auto_checked.
  Include init_event_list_named_proof_manual.
End VC_Correctness.
