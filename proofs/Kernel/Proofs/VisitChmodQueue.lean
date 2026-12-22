import Kernel.Proofs.VisitChmodRoute
import Kernel.Proofs.VisitChmodFilter
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem chmodQueue :
    NetRun.DenialVisit.QueueRow
      (fun r _ _ _ => r = 10) Assembly.Slice.AnswerStop :=
  Assembly.Slice.FamilyPaths.VisitMkdir.capVisitQueue (rr := 10) (r := 0xfffffffffffffff3) RowStep
    (fun hb => by
      intro k a i actual atDb en pr
      exact NetRun.debugDeliveryProtected hb actual atDb en pr)
    (by decide) (by decide) (by decide) Framed.Safe.routeChmod Framed.Safe.tail20831a
    (fun o nr cap => chmodDenied o nr cap) (by decide)
    (fun hit => RowStep.check hit) (fun hb edge hit => RowStep.effects hb edge hit)
    (fun src call pre ent hist fresh hd mt entry rd kc hm =>
      chmodRowBodyF src call pre ent hist fresh hd mt entry rd kc hm)

end Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod
