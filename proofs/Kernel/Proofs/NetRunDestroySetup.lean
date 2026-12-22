import Kernel.Proofs.NetRunLegacy

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {x : View} {a pc : Addr} {n : Nat} {Q : View → Prop}

theorem ip20a09b : Site 0x20a09b (Form.legacyStoreImm8 (.base 5 (.d8 0xc2)) 2) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a09f : Site 0x20a09f (Form.legacyStoreImm32 (.base 5 (.d8 0xc4)) 0x200000) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a101 : Site 0x20a101 (Form.legacyStoreImm16 (.base 5 (.d8 0xc0)) 0) :=
  ⟨Form.legacyStoreImm16_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm16_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a107 : Site 0x20a107 (Form.legacyStoreImm8 (.base 5 (.d8 0xc2)) 4) :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
