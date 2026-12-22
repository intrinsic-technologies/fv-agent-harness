import Kernel.Proofs.MemCmpFamilyRules

namespace Kernel.Proofs.Direct.Form
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

namespace CheckedMemCmp

theorem cmpMem16RegSite : Site 0x209f6e (cmpMem16Reg 0 (.base 3 (.d8 8))) :=
  ⟨cmpMem16Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    cmpMem16Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

end CheckedMemCmp
end Kernel.Proofs.Direct.Form
