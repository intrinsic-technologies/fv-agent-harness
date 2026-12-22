import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.Schedule
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip2074fa : Site 0x2074fa (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207504 : Site 0x207504 (Form.imm32 0xb9 0xc0000100) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207509 : Site 0x207509 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20750b : Site 0x20750b (Form.move 0x48 0xfa) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20750e : Site 0x20750e (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207514 : Site 0x207514 (Form.imm32 0xb9 0xc0000101) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207519 : Site 0x207519 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip20751b : Site 0x20751b (Form.xor32 0xd2) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207520 : Site 0x207520 (Form.imm32 0xb9 0xc0000100) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip207525 : Site 0x207525 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip207527 : Site 0x207527 (Form.move 0x48 0xfa) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20752a : Site 0x20752a (Form.shr64 0x48 0xea 0x20) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "schedule_xor " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip2074fa))

macro "schedule_fs " "[" args:term,* "]" : tactic => `(tactic|
  (direct_step ip207504
   reg_step ip207509 with [$args,*]
   direct_step ip20750b
   reg_step ip20750e with [$args,*]))

macro "schedule_gs " "[" _args:term,* "]" : tactic => `(tactic|
  (direct_step ip207514
   direct_step ip207519
   direct_step ip20751b))

end Kernel.Proofs.Direct.Schedule
