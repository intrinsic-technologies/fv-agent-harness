import Kernel.Proofs.FxStateStores

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open FxState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j : Nat}
  {a b c : PlatformState} {i : Fin 16} {o : StepObs} {x : View}

def OutsideSave (i : Fin 16) (p : Addr) : Prop := Inputs p ∧ ¬Save.region i p

end Kernel.Proofs.Direct.Schedule
