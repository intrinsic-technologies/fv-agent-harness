import Kernel.Proofs.AssemblyQueueRow
import Kernel.Proofs.VisitMkdirQueue
import Kernel.Proofs.FamilyFilesDentsHandlerFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (QueueRow)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem getdentsQueue :
    QueueRow (fun r _ _ _ => r = 11) Assembly.Slice.AnswerStop := by
  refine Assembly.Slice.FamilyPaths.VisitMkdir.capVisitQueue
    (rr := 11) (land := 0x2083d2) (depth := 10) (r := 0xfffffffffffffff3)
    (dcost := 162 + ((9 + 10) + (2 + (4 + 14)))) DentsVisit
    (fun hb => by
      intro _ _ _ actual dbg entry pre
      exact Direct.NetRun.debugDeliveryProtected hb actual dbg entry pre)
    (by decide) (by decide) (by decide) Framed.Safe.routeGetdents64 Framed.Safe.tail2083d2
    (fun o nr cap => dentsDenied o nr cap) (by decide)
    (fun hit => ⟨hit.2.strong,hit.2.1.2.2.2.2.1⟩)
    (fun hb edge hit => dentsVisitEffects hb edge hit) ?_
  intro w e sig b j n i ip k a l h y x src call pre ent hist fresh hd mt ae rd kc hm
  exact dentsBodyF src call pre ent hist fresh hd mt ae rd kc hm

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
