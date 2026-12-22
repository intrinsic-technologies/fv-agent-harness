import Kernel.Proofs.FsSyscallOpenQueueBody
import Kernel.Proofs.FsSyscallOpenQueueCap
import Kernel.Proofs.FsSyscallOpenQueueDispatch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem openQueue :
    Kernel.Proofs.Direct.NetRun.DenialVisit.QueueRow (fun r _ _ _ => r = 4) Assembly.Slice.AnswerStop :=
  Assembly.Slice.FamilyPaths.VisitMkdir.capVisitQueueW (rr := 4) (land := 0x208354) (depth := 10)
    (r := 0xfffffffffffffff3) (dcost := 162 + ((9 + 10) + (2 + (4 + 14))))
    (fun w e sig b => OpenPhys w e sig b)
    (fun hb => by
      intro _ _ _ actual dbg entry pre
      exact Direct.NetRun.debugDeliveryProtected hb actual dbg entry pre)
    (by decide) (by decide) (by decide) OpenQueue.Framed.Safe.routeOpen OpenQueue.Framed.Safe.tail208354
    (fun o nr cap => OpenQueue.openDenied o nr cap) (by decide)
    (fun hit => hit.check) (fun hb edge hit => OpenPhys.effects hb edge hit)
    (fun src call pre ent hist fresh hd mt ae rd kc hm nr =>
      openBodyQ src call pre ent hist fresh hd mt ae rd kc hm nr)

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
