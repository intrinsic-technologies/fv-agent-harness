import Kernel.Proofs.FamilyPathsRemoveHandlerFilter
import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.AssemblyVisitLseek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths
open Kernel.Proofs.Direct.NetRun.DenialVisit (QueueRow debugProtection)
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths (BodyTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem rmdirQueue : QueueRow (fun r _ _ _ => r = 13) AnswerStop := by
  refine VisitMkdir.pathVisitQueue (rr := 13) BodyTick (fun hb => debugProtection hb)
    (.inr (.inl rfl)) (by decide)
    SlotModel.SysTransition.Driver.Framed.Safe.routeRmdir
    SlotModel.SysTransition.Driver.Framed.Safe.tail208388
    (fun hit => BodyTick.check hit) (fun hb edge hit => BodyTick.effects hb edge hit) ?_
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt entry rd kc hm
  exact SlotModel.FsRun.Paths.Remove.bodyF .rmdir src call pre ent hist fresh hd mt entry rd kc hm

theorem unlinkQueue : QueueRow (fun r _ _ _ => r = 14) AnswerStop := by
  refine VisitMkdir.pathVisitQueue (rr := 14) BodyTick (fun hb => debugProtection hb)
    (.inr (.inr (.inl rfl))) (by decide)
    SlotModel.SysTransition.Driver.Framed.Safe.routeUnlink
    SlotModel.SysTransition.Driver.Framed.Safe.tail20846a
    (fun hit => BodyTick.check hit) (fun hb edge hit => BodyTick.effects hb edge hit) ?_
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt entry rd kc hm
  exact SlotModel.FsRun.Paths.Remove.bodyF .unlink src call pre ent hist fresh hd mt entry rd kc hm

end Kernel.Proofs.Direct.Assembly.Slice.FamilyPaths
