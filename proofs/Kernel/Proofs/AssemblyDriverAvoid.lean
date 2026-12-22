import Kernel.Proofs.AssemblyDriverRule
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.SysTransitionStoreTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Avoid
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.LoaderBoundary (Avoids AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

open Direct.SlotModel

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}
  {P : Addr → Prop}

open Direct.SlotModel.SysTransition (StoresAvoid)
open Direct.SlotModel.SysTransition.Driver (Miss)

theorem pauseDriver (p : KernelInterruption w e sig i a c o) :
    StoresAvoid Miss e sig i a := by
  intro q v mem bad
  cases p with
  | enter hit =>
    have fr := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) hit.trip.delivery.stores q v mem
    rw [InterruptFrame.inside] at fr
    have := bad.bounds
    omega
  | leave hit =>
    rw [hit.trip.restore.stores] at mem
    contradiction

end Kernel.Proofs.Registry.PC.Avoid
