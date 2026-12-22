import Kernel.Proofs.ProcessFileBytesVmEntry
import Kernel.Proofs.ProcessFileBytesVmPool
import Kernel.Proofs.ProcessOutsideVmEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (VisitInvariant)
open Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {s : Fin 16}

theorem brkEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PBrkTick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Effects VisitInvariant w e sig b k := by
  have old := PBrkTick.visitEffects hb edge h
  refine ⟨old.1,together old.2 ?_⟩
  rcases (PBrkTick.narrow h).1 with (leaf | reload) | hist
  · exact (SlotModel.ClockRow.checkedOutside leaf.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hb.1 hp
  · exact reload.1.frame.mono fun _ hp => SlotModel.ProcessRun.ExecPre.pool_stable hb.1 hp
  · exact (SlotModel.ClockRow.checkedOutside hist.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hb.1 hp

theorem growEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PGrowTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    Effects VisitInvariant w e sig b k := by
  have old := PGrowTick.visitEffects hb edge h zero
  refine ⟨old.1,together old.2 ?_⟩
  rcases (PGrowTick.narrow h).1 with leaf | hist | ⟨_,hit⟩
  · exact (SlotModel.ClockRow.checkedOutside leaf.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hb.1 hp
  · exact (SlotModel.ClockRow.checkedOutside hist.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hb.1 hp
  · exact mapPool hb.1 hit

theorem mmapEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PMmapTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    Effects VisitInvariant w e sig b k := by
  have old := PMmapTick.visitEffects hb edge h zero
  refine ⟨old.1,together old.2 ?_⟩
  rcases (PMmapTick.narrow h).1 with (leaf | reload) | hist | ⟨_,hit⟩ | ⟨_,_,hit⟩
  · exact (SlotModel.ClockRow.checkedOutside leaf.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hb.1 hp
  · exact reload.1.frame.mono fun _ hp => SlotModel.ProcessRun.ExecPre.pool_stable hb.1 hp
  · exact (SlotModel.ClockRow.checkedOutside hist.1.1.kernel).mono fun _ hp => ProcessFiles.poolOutside hb.1 hp
  · exact mapPool hb.1 hit
  · exact hugePool hb.1 hit

end Kernel.Proofs.Direct.ProcessFileBytes.Vm
