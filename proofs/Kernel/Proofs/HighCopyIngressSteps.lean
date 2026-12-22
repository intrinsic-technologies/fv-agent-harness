import Kernel.Proofs.HighCopyIngressPrivate
import Kernel.Proofs.ScheduleRunResource
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.RoleLoaderResourceQueued
import Kernel.Proofs.ScheduleRunVisit
import Kernel.Proofs.UserFaultCleanupEvent
import Kernel.Proofs.AssemblySliceCostUnmap
import Kernel.Proofs.TrapLandingGuarded
import Kernel.Proofs.SlotModelTrapGuard
import Kernel.Proofs.NicBarSlotKernel
import Kernel.Proofs.RunNmiUser
import Kernel.Proofs.HighCopyQuietTick
import Kernel.Proofs.AssemblySliceLater

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y z : PlatformState}
  {k l : Nat} {i u : Fin 16} {f : Addr} {o r : StepObs} {model : PlatformState}

namespace PrivateStep

theorem change (env : EnvValid c6iMetalLayout e) (h : Schedule.ChangeDetail w e sig u k x y o) :
    PrivateStep w e sig b k x y o := Or.inr (h.check.replays env)

theorem fresh (h : SlotModel.Schedule.FreshStep w e sig k x y o) :
    PrivateStep w e sig b k x y o := Or.inr h.checked.replays

theorem visit (env : EnvValid c6iMetalLayout e) (h : SlotModel.Schedule.VisitStep w e sig u k x y o) :
    PrivateStep w e sig b k x y o :=
  h.elim (change env) fresh

theorem start (h : Schedule.StartDetail w e sig k x y o) : PrivateStep w e sig b k x y o :=
  Or.inr h.toStartCheck.log

end PrivateStep

end Kernel.Proofs.Direct.RunIngress
