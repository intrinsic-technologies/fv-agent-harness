import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.FamilyVmRenamePlan
import Kernel.Proofs.AssemblyVisitLseek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitRename
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem renameQueue : QueueRow (fun r _ _ _ => r = 15) AnswerStop :=
  VisitMkdir.pathVisitQueue (rr := 15) BodyTick
    (fun hb => by
      intro _ _ _ actual dbg entry pre
      exact NetRun.debugDeliveryProtected hb actual dbg entry pre)
    (Or.inr (Or.inr (Or.inr rfl))) (by decide)
    SlotModel.SysTransition.Driver.Framed.Safe.routeRename
    SlotModel.SysTransition.Driver.Framed.Safe.tail20842c
    (fun hit => BodyTick.check hit)
    (fun hb edge hit => BodyTick.effects hb edge hit)
    (fun src call pre ent hist fresh hd mt ae rd kc hm =>
      SlotModel.FsRun.Rename.renameBody src call pre ent hist fresh hd mt ae rd kc hm)

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths.VisitRename
