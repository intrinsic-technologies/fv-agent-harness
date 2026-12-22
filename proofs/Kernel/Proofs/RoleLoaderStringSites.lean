import Kernel.Proofs.DirectExtra
import Kernel.Proofs.GprFamilyRegs
import Kernel.Proofs.ImmediateFamily

namespace Kernel.Proofs.Direct.RoleLoader
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip201768 : Site 0x201768 (Form.load64 0x48 1 (.rip 0xf3a9)) :=
  ⟨Form.load64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.load64_local _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20176f : Site 0x20176f (Form.imm64 0x49 0xbe 0x103ef0000) :=
  ⟨Form.imm64_ok _ _ _ (by unfold RexWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201779 : Site 0x201779 (Form.sub64 0x49 0xce) :=
  ⟨Form.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.sub64_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20177c : Site 0x20177c (Form.addImm32 0x49 0xc6 0x100000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip201783 : Site 0x201783 (Form.imm83 .band (.wide 0x49) 0xe6 0xf0) :=
  ⟨Form.imm83_ok _ _ _ _ (by decide) (by decide) (by decide), Form.imm83_local _ _ _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201787 : Site 0x201787 (Form.imm32 0xba 0x210b20) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20178c : Site 0x20178c (Form.move 0x48 0xdf) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip20178f : Site 0x20178f (Form.move 0x4c 0xf6) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip201792 : Site 0x201792 (Form.call 0x43f9) :=
  ⟨Form.call_ok _, Form.call_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201797 : Site 0x201797 (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

theorem ip20179a : Site 0x20179a (Form.jcc32 4 0xe1) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.RoleLoader
