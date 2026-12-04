From Ucos2Verify.VC.code.event Require Import OSEventNameSet_goal OSEventNameSet_proof_auto_checked OSEventNameSet_proof_manual.

Module VC_Correctness : VC_Correct.
  Include OSEventNameSet_proof_auto_checked.
  Include OSEventNameSet_proof_manual.
End VC_Correctness.
