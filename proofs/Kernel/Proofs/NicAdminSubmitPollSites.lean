import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamilyVerified
import Kernel.Proofs.NicAdminRetrySites
import Kernel.Proofs.ShiftFamilyFixed
import Kernel.Proofs.ShiftFamilyUnary

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip209e1b : Site 0x209e1b (Form.imm32 0xb9 0x1601000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e20 : Site 0x209e20 (Form.move 0x4c 0xea) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e23 : Site 0x209e23 (Form.move 0x49 0xc5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e26 : Site 0x209e26 (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e28 : Site 0x209e28 (Form.test32X 0x45 0xf6) :=
  ⟨Form.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl, Form.test32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e2b : Site 0x209e2b (Form.jcc32 4 0xe7) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e31 : Site 0x209e31 (Form.store64 0x4c 4 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e35 : Site 0x209e35 (Form.store64 0x48 2 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.store64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e39 : Site 0x209e39 (Form.move32 0xd0) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209e3b : Site 0x209e3b (Form.shl32 0xe0 6) :=
  ⟨Form.shl32_ok _ _ rfl rfl, Form.shl32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e3e : Site 0x209e3e (Form.lea 0x4c 4 (.sib 1 (some 0) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209e42 : Site 0x209e42 (Form.addImm32 0x49 0xc4 0x1003) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209e49 : Site 0x209e49 (Form.dec32X 0x41 0xce) :=
  ⟨Form.dec32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.dec32X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e4c : Site 0x209e4c (Form.nop [] (.base 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e55 : Site 0x209e55 (Form.imm83 .band .legacy 0xe0 1) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e58 : Site 0x209e58 (Form.cmpReg32 0xc3) :=
  ⟨Form.cmpReg32_ok _ rfl, Form.cmpReg32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e5a : Site 0x209e5a (Form.jcc 4 0x21) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e61 : Site 0x209e61 (UserMap.sub64 0x4c 0xe8) :=
  ⟨Probe.ip209cb2.checked,Probe.ip209cb2.stable,by decide +kernel,Probe.ip209cb2.trace⟩

theorem ip209e64 : Site 0x209e64 (Probe.budgetSub 0x41 0xee 1) :=
  ⟨Probe.ip209cb5.checked,Probe.ip209cb5.stable,by decide +kernel,Probe.ip209cb5.trace⟩

theorem ip209e68 : Site 0x209e68 (PrepCert.Form.setByte 2 0xc1) :=
  ⟨Probe.ip208d2a.checked,Probe.ip208d2a.stable,by decide +kernel,Probe.ip208d2a.trace⟩

theorem ip209e6b : Site 0x209e6b (Form.cmp64 0x4c 0xf8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip209e6e : Site 0x209e6e (Form.jcc32 3 0xa2) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e74 : Site 0x209e74 (PrepCert.Form.testBytes 0xc9) :=
  ⟨Probe.ip208d39.checked,Probe.ip208d39.stable,by decide +kernel,Probe.ip208d39.trace⟩

theorem ip209e76 : Site 0x209e76 (Form.jcc 4 0xd8) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip209e78 : Site 0x209e78 (Form.jmp32 0x99) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
