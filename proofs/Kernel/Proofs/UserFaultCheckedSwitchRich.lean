import Kernel.Proofs.PrepCleanupSwitch
import Kernel.Proofs.ScheduleRunRetryDecision
import Kernel.Proofs.SysTransitionRetryReturnSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (root Installed TrapSwitchCheck TrapSwitchReturn)
open Kernel.Proofs.Direct.SlotModel.Schedule (scanTop retrySp RetryFrame RetryOutside)
open Kernel.Proofs.Direct.SlotModel.SysTransition (RestoreRoot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {base b : PlatformState} {idle flag : Bool} {first n : Nat} {ret : Addr} {u : Option (Fin 16)}

omit [Kernel.Proofs.NetworkConfig] in
theorem trapMatchesSelf (x : View) : Trap.Matches x x := ⟨rfl,rfl,rfl,Frame.refl _⟩

def RetryRich (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (u : Option (Fin 16)) : Check := fun j a c o =>
  PrepCleanup.RichStep w e sig j a c o ∨ PrepCleanup.RootRich w e sig u j a c o

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
