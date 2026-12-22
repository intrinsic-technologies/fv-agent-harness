import Kernel.Proofs.VisitFstatLift
import Kernel.Proofs.FamilyPathsSlotGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant AtCut)
open Kernel.Proofs.Direct.RunGuardCold (StrongParkTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h : PlatformState} {i : Fin 16} {j l m nr : Nat} {T : Check} {R : Resume.Post}

def OutStepK (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16) : Check :=
  fun k x y o => OutStep w e sig i k x y o ∧ (i ≠ 0 →
    HighCert.SlotEdgeK (i ≠ 0) (fun _ => False) (UserCopy.Bulk.slotStores true i) w e sig k x y o)

def BodyTickS (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (i : Fin 16)
    (b : PlatformState) : Check :=
  fun k x y o => Direct.NetRun.DenialVisit.RowLeaf w e sig k x y o ∨
    (OutStepK w e sig i k x y o ∧ StrongParkTick w e sig b k x y o)

theorem BodyTickS.base {k : Nat} {x y : PlatformState} {o : StepObs}
    (hit : BodyTickS w e sig i b k x y o) : BodyTick w e sig i b k x y o := by
  rcases hit with ⟨P,leaf,_⟩ | ⟨out,park⟩
  · exact .inl ⟨P,leaf⟩
  · exact .inr ⟨out.1,park⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.FstatVisit
