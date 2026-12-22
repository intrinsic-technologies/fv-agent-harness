import Kernel.Proofs.RunNmiUserReady
import Kernel.Proofs.UserRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {b c d start : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}
variable {I : Invariant}

theorem UserRoundTrip.atUser (p : UserRoundTrip i w e sig k b d c o r)
    (old : UserRun.AtUser w sig k i b) : UserRun.AtUser w sig (k+2) i c :=
  ⟨p.ready old.ready,p.conditions old.conditions⟩

theorem atUserTrip (old : UserRun.AtUser w sig k i b)
    (atK : RunSecurity.At I w e sig start k b)
    (take : UserRun.TakeNmi (input e (raiseSignal (sig k) b))) :
    ∃ d c o r, UserRoundTrip i w e sig k b d c o r :=
  userRoundTrip old.ready.toSource atK old.conditions.precise old.ready.nonCode
    old.ready.flatStack old.conditions.prior take

end Kernel.Proofs.Direct.RunNmi
