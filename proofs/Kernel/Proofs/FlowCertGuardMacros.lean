import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.ZeroSites
import Kernel.Proofs.FlowCertSites
import Kernel.Proofs.FlowCertCallSites

namespace Kernel.Proofs.Direct.FlowCert
open X86Proofs
set_option autoImplicit false

macro "guard_flow_206f40 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ZeroPage.ip206f40 with [$args,*]
   · direct_guard [$args,*]
   guard_step ZeroPage.ip206f41 with [$args,*]
   guard_step ZeroPage.ip206f44 with [$args,*]
   guard_step ZeroPage.ip206f47 with [$args,*]
   guard_step ZeroPage.ip206f4b with [$args,*]
   guard_step ZeroPage.ip206f55 with [$args,*]
   guard_step ZeroPage.ip206f58 with [$args,*]
   guard_step ZeroPage.ip206f5b with [$args,*]
   guard_step ZeroPage.ip206f5f with [$args,*]
   guard_step ZeroPage.ip206f61 with [$args,*]))

macro "guard_flow_208dcb " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208dcb with [$args,*]))

macro "guard_flow_208dd0 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208dd0 with [$args,*]
   guard_step ip208dd7 with [$args,*]
   refine NicExec.GuardCert.call ip208dda 0x206f40 0x208ddf (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_208ddf " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208ddf with [$args,*]
   refine NicExec.GuardCert.jcc ip208de6 0x208dd0 0x208de8 (by decide +kernel) (by decide) (by decide) rfl ?_
   all_goals try direct_normalize))

macro "guard_flow_208e20 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208e20 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e2b with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e33 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e3e with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e49 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e54 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e5f with [$args,*]
   · direct_guard [$args,*]
   guard_step ip208e6a with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_208e75 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208e75 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip208e7c with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_208e83 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208e83 with [$args,*]
   guard_step ip208e8a with [$args,*]
   refine NicExec.GuardCert.call ip208e91 0x2098a0 0x208e96 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

macro "guard_flow_209fc3 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip209fc3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209fcb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209fd3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209fdb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209fe3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209feb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209ff3 with [$args,*]
   · direct_guard [$args,*]
   guard_step ip209ffb with [$args,*]
   · direct_guard [$args,*]
   guard_step ip20a003 with [Form.legacyStoreImm16,$args,*]
   · direct_guard [$args,*]
   guard_step ip20a009 with [Form.legacyStoreImm8,$args,*]
   · direct_guard [$args,*]
   guard_step ip20a00d with [Form.legacyStoreImm32,$args,*]
   · direct_guard [$args,*]
   guard_step ip20a014 with [$args,*]
   · direct_guard [$args,*]))

macro "guard_flow_20a01c " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip20a01c with [$args,*]
   guard_step ip20a026 with [Form.store64,$args,*]
   · direct_guard [$args,*]
   guard_step ip20a02a with [$args,*]
   guard_step ip20a02e with [$args,*]
   guard_step ip20a035 with [$args,*]
   guard_step ip20a03a with [$args,*]
   refine NicExec.GuardCert.call ip20a03f 0x209d70 0x20a044 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

end Kernel.Proofs.Direct.FlowCert
