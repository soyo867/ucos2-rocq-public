From Ucos2Verify.VC.code.interrupt Require Import os_init_hook_begin_goal os_init_hook_begin_proof_auto_checked os_init_hook_begin_proof_manual.

Module VC_Correctness : VC_Correct.
  Include os_init_hook_begin_proof_auto_checked.
  Include os_init_hook_begin_proof_manual.
End VC_Correctness.
