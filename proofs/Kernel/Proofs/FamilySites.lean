import Kernel.Proofs.GprFamilyRegs

namespace Kernel.Proofs.Direct.FamilySample
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem ip201f18 : Site 0x201f18 (Form.cmov32 5 0xd8) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip202f59 : Site 0x202f59 (Form.or8 0xc1) :=
  ⟨Form.or8_ok _ rfl (by decide) (by decide), Form.or8_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip202fe9 : Site 0x202fe9 (Form.or8X 0x45 0xef) :=
  ⟨Form.or8X_ok _ _ (by unfold RexPrefix; decide) rfl, Form.or8X_local _ _, by decide +kernel, by intro s t; rfl⟩

theorem ip203d96 : Site 0x203d96 (Form.cmov32X 0x44 5 0xc0) :=
  ⟨Form.cmov32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl, Form.cmov32X_local _ _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.FamilySample
