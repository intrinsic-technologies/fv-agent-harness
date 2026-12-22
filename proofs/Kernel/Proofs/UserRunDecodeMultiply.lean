import Kernel.Proofs.UserRunMultiply

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 250000

def multiplyByte (esc : Bool) (v : BitVec 8) : Prop :=
  v ∈ (if esc then UserInstr.multiplyEscape else UserInstr.multiplyPrimary)

end Kernel.Proofs.Direct.Assembly.Slice
