import Kernel.Proofs.HighCopyRouteShadow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.Route.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.HighCert (Policy Protects)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Secure Trace highPause)
open Kernel.Proofs.Direct.SlotModel.HighCert (KernelResult)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b : PlatformState} {x : View} {B : Prop}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {A Q : View → Prop} {I : Resume.Post}

def Marked (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (a : PlatformState) (I : Resume.Post)
    (A : View → Prop) : Check :=
  fun i b c o => Secure D J w e sig i b c o ∧ RunControl b ∧
    (b.cpu.RIP = 0x205b90 → I i b ∧ KernelResult D w e a A b)

namespace Checked

end Checked
end Kernel.Proofs.Direct.SlotModel.StackOnly.Route.HighCert
