import Kernel.Proofs.DirectBytes
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct.NicExec.Attributes
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip208ea6 : Site 0x208ea6 (Form.load32 0 (.base 5 (.d32 0xfffffee0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208eac : Site 0x208eac (Form.cmp32 0xf8 0x20) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208eaf : Site 0x208eaf (Form.jcc 2 0x1f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208eb1 : Site 0x208eb1 (Form.cmp32 0xf8 0x30) :=
  ⟨Form.cmp32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208eb4 : Site 0x208eb4 (Form.jcc 7 0x1a) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208eb6 : Site 0x208eb6 (Form.lea 0x48 7 (.base 5 (.d32 0xfffffee8))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip208ebd : Site 0x208ebd (Form.imm32 0xbe 0x62a9c6) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208ec2 : Site 0x208ec2 (Form.imm32 0xba 6) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip208ec7 : Site 0x208ec7 (Form.call 0xffffe044) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

macro "guard_flow_208eb6 " "[" args:term,* "]" : tactic => `(tactic|
  (guard_step ip208eb6 with [$args,*]
   guard_step ip208ebd with [$args,*]
   guard_step ip208ec2 with [$args,*]
   refine NicExec.GuardCert.call ip208ec7 0x206f10 0x208ecc (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
   all_goals try direct_normalize
   · direct_guard [$args,*]
   · simp [$[$args:term],*]))

end Kernel.Proofs.Direct.NicExec.Attributes
