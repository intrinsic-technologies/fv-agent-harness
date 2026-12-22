import Kernel.Proofs.NetRunReadyPlan
import Kernel.Proofs.RunServiceAcq
import Kernel.Proofs.RunServiceReturn
import Kernel.Proofs.UserCopyRunLowPolicy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions RunSecurity
open RunService (CpuDma DriverWord Marked)
open SlotModel.NetRun.Ready (PollEdge)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j h : Nat} {b c boot : PlatformState} {o : StepObs}

open SlotModel.UserCopy.Bulk (slotStores)

def PollCheck (u : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => PollEdge w e sig i b c o ∨
    TrapSecure (fun _ => False) (slotStores true u) w e sig i b c o

namespace PollCheck
variable {u : Fin 16}
section
variable (step : PollCheck u w e sig i b c o)
include step

theorem present : Backing b.cpu.external c.cpu.external :=
  step.elim PollEdge.present TrapSecure.present

end

end PollCheck
end Kernel.Proofs.Direct.SlotModel.HighCert
