import Kernel.Proofs.RunNmiPlan
import Kernel.Proofs.UserRunIssue
import Kernel.Proofs.FxStateFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {a b c d start : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}
variable {I : Invariant} {t u : BusCpu} {info : X86.Helpers.Exception_Info}

theorem UserRoundTrip.support (h : UserRoundTrip i w e sig k b d c o r)
    (old : UserRun.Support w b) : UserRun.Support w c :=
  ⟨h.present old.present,h.leave.precise⟩

theorem UserRoundTrip.mxcsr (h : UserRoundTrip i w e sig k b d c o r) :
    c.cpu.MXCSR = b.cpu.MXCSR := h.trip.restore.resumes.2.2.2.2.1.2.2.1

end Kernel.Proofs.Direct.RunNmi
