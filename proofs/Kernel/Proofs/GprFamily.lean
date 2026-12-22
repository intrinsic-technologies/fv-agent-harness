import Kernel.Proofs.GprFamilyDecode

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace CheckedGpr

theorem cmpReg8XSite : Site 0x206f29 (cmpReg8X 0x44 0xc0) :=
  ⟨cmpReg8X_ok _ _ (by unfold RexPrefix; decide) rfl,
    cmpReg8X_local _ _,by decide +kernel,by intro s t; rfl⟩

end CheckedGpr
end Kernel.Proofs.Direct.Form
