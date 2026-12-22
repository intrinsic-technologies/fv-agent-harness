import Kernel.Proofs.VisitFstatOut
import Kernel.Proofs.FamilyPathsSlotGuard
import Kernel.Proofs.SysTransitionSlotReplayPath
import Kernel.Proofs.FamilyFilesDentsDirectoryVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}

instance : Direct.NetRun.DenialVisit.ProtectsRows DentsProtected :=
  ⟨fun _ row => .inl (.inr row)⟩

theorem dentsVisitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : DentsVisit w e sig b k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases hit with ⟨ordinary | update | ⟨i,copy⟩,park⟩
  · exact Direct.NetRun.DenialVisit.Leaf.visitEffects hb edge ordinary
  · exact Direct.NetRun.DenialVisit.Leaf.visitEffects hb edge update
  have access := SysTransition.edgeAccess copy.1.1.1.1.priv.1
    (HighCert.SlotEdgeK.protected hb rfl edge copy.2.2 copy.2.1)
  exact FstatVisit.outEffects hb edge copy.1 park access

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
