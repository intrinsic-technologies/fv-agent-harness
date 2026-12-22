import Kernel.Proofs.ProcessFileRegularLiveExclusion
import Kernel.Proofs.ProcessFileRegularLiveUsers
import Kernel.Proofs.ProcessFileRegularLiveWalkPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192

theorem parentsAtIssued {w e sig b j p n ip}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j p)
    (_call : IssuedCall w e sig b j p n ip) :
    Parents (traceWith e sig b j).cpu.external :=
  parentsAtUser ent.start.boot ent.start.covered ent.src.user.cpu.ready.slot.user.cpl

theorem occupied : AtUser Occupied :=
  occupiedOfLive livePlan parentsAtIssued

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
