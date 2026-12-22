import Kernel.Proofs.DirectRegs

namespace Kernel.Proofs.Direct.UserImage
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ip20bb40 : Site 0x20bb40 (Form.move32 0xf8) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb42 : Site 0x20bb42 (Form.load64 0x48 2 (.abs (some 0) 3 0x20d0a0)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb4a : Site 0x20bb4a (Form.cmpImm32 0x48 0xfa 0x4000001) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb51 : Site 0x20bb51 (Form.jcc 3 4) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb57 : Site 0x20bb57 (Form.addImm32 0x48 0xc2 0xfc000000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb5e : Site 0x20bb5e (Form.shr64 0x48 0xea 0x15) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb62 : Site 0x20bb62 (Form.cmpImm32 0x48 0xfa 0x4000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20bb69 : Site 0x20bb69 (Form.imm32 0xb9 0x4000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20bb6e : Site 0x20bb6e (Form.cmov64 0x48 2 0xca) :=
  ⟨Form.cmov64_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

macro "copy_dst_enter " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bb40 with [$args,*]
   read_step ip20bb42 with [$args,*]
   · direct_guard [$args,*]
   reg_step ip20bb4a with [$args,*]
   direct_jcc ip20bb51 to 0x20bb57 else 0x20bb53))

macro "copy_dst_limit " "[" args:term,* "]" : tactic => `(tactic|
  (reg_step ip20bb57 with [$args,*]
   reg_step ip20bb5e with [$args,*]
   reg_step ip20bb62 with [$args,*]
   direct_step ip20bb69
   reg_step ip20bb6e with [$args,*]))

end Kernel.Proofs.Direct.UserImage
