From Ucos2Verify.VC.code.time Require Import time_dly_hmsm_goal time_dly_hmsm_proof_auto_checked time_dly_hmsm_proof_manual.

Module VC_Correctness : VC_Correct.
  Include time_dly_hmsm_proof_auto_checked.
  Include time_dly_hmsm_proof_manual.
End VC_Correctness.
