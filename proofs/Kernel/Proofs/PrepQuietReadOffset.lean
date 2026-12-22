import Kernel.Proofs.DwordCompareWriteForms

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open DwordCompare.Write

theorem ip2026f6 : Site 0x2026f6 (addReg64 0x49 3 (.sib 12 none 0 (.d8 16))) :=
  ⟨addReg64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    addReg64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
