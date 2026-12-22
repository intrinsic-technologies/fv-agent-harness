import Kernel.Proofs.SysTransitionRetryControl
import Kernel.Proofs.SysTransitionRetryPlan

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (Retry RetryControl AtRetryHandler procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {base a : PlatformState} {i : Fin 16} {sp : Addr}

def RetryAway (sp : Addr) (p : Addr) : Prop := Inputs p ∧ ¬ Window (sp-8).toNat 16 p

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
