import Kernel.Proofs.VisitStatPathRow
import Kernel.Proofs.VisitFstatOut
import Kernel.Proofs.SysTransitionSlotReplayPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalRow VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem outLift : SpecialLift := by
  intro w e sig b k i hb edge hit park
  have access := SysTransition.edgeAccess hit.1.1.1.1.priv.1
    (HighCert.SlotEdgeK.protected hb rfl edge hit.2.2 hit.2.1)
  exact (FstatVisit.outEffects hb edge hit.1 park access).update

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath
