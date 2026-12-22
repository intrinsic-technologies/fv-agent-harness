import Kernel.Proofs.UserFaultFileChecked
import Kernel.Proofs.UserFaultProtectedPlan
import Kernel.Proofs.PrepCleanupFollow

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {k n : Nat} {a b c : PlatformState} {o : StepObs} {x : View} {Q : View → Prop}

abbrev Files : Check := fun _ a f _ => Frame Registry.fileBytes a.cpu.external f.cpu.external

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection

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

abbrev Files : Check := TrapLanding.Protection.Files

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
