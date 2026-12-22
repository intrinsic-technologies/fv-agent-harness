import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.TrapLandingGuarded
import Kernel.Proofs.UserFaultPlan
import Kernel.Proofs.UserRunAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserRun (AtTrap Transition)
open Kernel.Proofs.Direct.UserFault (Hardware index)
open Kernel.Proofs.Direct.SlotModel.TrapLanding (ControlledUser Dispatched)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l n : Nat} {base b x y a : PlatformState} {i : Fin 16} {o : StepObs}
  {v : Int} {hv : Hardware v} {jj : Fin 32}

abbrev ProtectedControl (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun l x y obs => Trap.ProtectedStep w e sig l x y obs ∧ RunControl x

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
