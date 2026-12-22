import Kernel.Proofs.RunGuardRecurringRejectReturn
import Kernel.Proofs.AssemblySliceLayoutCursors
import Kernel.Proofs.ScheduleRunRetryPlan
import Kernel.Proofs.AssemblySliceFaultRound
import Kernel.Proofs.RunGuardRecurringOrphan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {k : Nat} {i : Fin 16}

theorem LaterUser.faultResources (src : LaterUser w e sig b k x i) :
    SlotModel.FaultDispatch.Resources i x.cpu.external :=
  RunGuardCold.exitResources src src.resources.io.data src.resources.root
    (src.resources.directory i src.user.runnable) src.resources.tables.boot.fs

end Kernel.Proofs.Direct.Assembly.Slice
