import Kernel.Proofs.SlotClockPhys
import Kernel.Proofs.NicAdminMacTrapRxCheck
import Kernel.Proofs.SlotPhysTrack

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx RxEdge)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b₀ b : PlatformState} {i : Nat} {J : Addr → UInt8 → Prop} {y : View} {C : Prop}

abbrev PhysTick (C : Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  WithRx (WithControl (HighCert.KernelCode.Checked (fun _ => False) J w e sig
    (HighCert.TameCheck C PhysKeep w e sig)))

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
