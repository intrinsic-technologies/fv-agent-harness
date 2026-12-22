import Kernel.Proofs.NetRunStores

namespace Kernel.Proofs.Direct.NetRun
open X86Proofs FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ip209547 : DmaSite 0x209547 (dmaImm32 (.base 0 (.d32 0x1604004)) 0) :=
  ⟨dmaImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209551 : DmaSite 0x209551 (dmaImm32 (.base 0 (.d32 0x1604008)) 0x1620000) :=
  ⟨dmaImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip20955b : DmaSite 0x20955b (dmaImm32 (.base 0 (.d32 0x160400c)) 0) :=
  ⟨dmaImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip20957d : DmaSite 0x20957d (dma32 1 (.base 0 (.d32 0x1604000))) :=
  ⟨dma32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209834 : DmaSite 0x209834 (dmaImm16X 0x41 (.sib 13 (some 2) 0 (.d32 0x1000)) 0x800) :=
  ⟨dmaImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip20983f : DmaSite 0x20983f (dma16X 0x45 6 (.sib 13 (some 2) 0 (.d32 0x1004))) :=
  ⟨dma16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209848 : DmaSite 0x209848 (dma32X 0x41 1 (.sib 13 (some 2) 0 (.d32 0x1008))) :=
  ⟨dma32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209850 : DmaSite 0x209850 (dmaImm16X 0x41 (.sib 13 (some 2) 0 (.d32 0x100c)) 0) :=
  ⟨dmaImm16X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

theorem ip209870 : DmaSite 0x209870 (dma8X 0x41 6 (.sib 13 (some 2) 0 (.d32 0x1003))) :=
  ⟨dma8X_ok _ _ _ (by unfold RexPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
   Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
   by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.NetRun
