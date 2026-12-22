import Kernel.Proofs.FamilyExecSlotResetPlan
import Kernel.Proofs.FamilyExecSlotCopy
import Kernel.Proofs.FamilyExecQueueSegment

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveEffects VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b c d : PlatformState} {k : Nat} {o : StepObs}

def ExecRestoreTickS (i : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k c d o => ExecStackTickS i w e sig k c d o ∨ ExecSegmentTick w e sig k c d o

theorem ExecRestoreTickS.old (h : ExecRestoreTickS i w e sig k c d o) :
    ExecRestoreTick i w e sig k c d o :=
  h.elim (fun s => .inl s.old) .inr

theorem ExecRestoreTickS.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (hit : ExecRestoreTickS i w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) (other : i ≠ 0) :
    PassiveEffects VisitInvariant w e sig b k := by
  rcases hit with (leaf | copy) | seg
  · exact Direct.NetRun.DenialVisit.Leaf.visitEffects (P := Registry.PC.Journal.kept) hb edge leaf
  · exact ExecCopyTickS.visitEffects hb edge copy other
  · exact ExecSegmentTick.visitEffects hb edge seg

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
