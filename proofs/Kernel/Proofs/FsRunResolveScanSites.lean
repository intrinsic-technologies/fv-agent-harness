import Kernel.Proofs.IngressRunSlotRegs
import Kernel.Proofs.UserAllocRunCompare
import Kernel.Proofs.WordCompareOpenModeSites

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

slot_rule PrepMap.cmpImm32X_ok
slot_rule Form.cmpMem8Imm8X_ok
slot_rule Form.cmpMem8Imm8_ok

namespace FsRun.Resolve

theorem ip203f99 : Site 0x203f99 (Direct.PrepMap.cmpImm32X 0x41 0xfd 0xff) :=
  ⟨PrepMap.cmpImm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fa0 : Site 0x203fa0 (Form.jcc32 7 0x275) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fa6 : Site 0x203fa6 (Direct.PrepCert.Form.move32X 0x44 0xe9) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fa9 : Site 0x203fa9 (Form.nop [] (.base 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fb0 : Site 0x203fb0 (Direct.Form.cmpMem8Imm8X 0x41 (.sib 12 (some 1) 0 .none) 0x2f) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Direct.Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fb5 : Site 0x203fb5 (Form.jcc 5 0x11) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fb7 : Site 0x203fb7 (Form.inc64 0x48 0xc1) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fba : Site 0x203fba (Form.cmpImm32 0x48 0xf9 0x100) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fc1 : Site 0x203fc1 (Form.jcc 5 0xed) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fc8 : Site 0x203fc8 (Direct.PrepMap.cmpImm32 0xf9 0xff) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fce : Site 0x203fce (Form.jcc32 7 0x247) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fd4 : Site 0x203fd4 (Direct.PrepCert.Form.move32X 0x41 0xcd) :=
  ⟨PrepCert.Form.move32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fd7 : Site 0x203fd7 (Direct.Form.cmpMem8Imm8X 0x43 (.sib 12 (some 13) 0 .none) 0) :=
  ⟨Form.cmpMem8Imm8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Direct.Form.cmpMem8Imm8X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fdc : Site 0x203fdc (Form.jcc32 4 0x239) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fe2 : Site 0x203fe2 (Form.imm32 0xb8 0x100) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203fe7 : Site 0x203fe7 (Direct.PrepMap.sub32 0xc8) :=
  ⟨PrepMap.sub32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip203fe9 : Site 0x203fe9 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip203feb : Site 0x203feb (Form.nop [] (.sib 0 (some 0) 0 (.d8 0))) :=
  ⟨Form.nop_ok _ _ (by simp [NopPrefix]) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.nop_local _ _, by decide +kernel, by intro s t; rfl⟩

end FsRun.Resolve
end Kernel.Proofs.Direct.SlotModel
