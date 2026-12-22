import Kernel.Proofs.ProcessFilePoolVmEntry
import Kernel.Proofs.ProcessOutsideVmEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.Vm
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
  exact ⟨old.1,Image.joinMetadata (PBrkTick.vm (model := b) h).files old.2⟩

theorem growEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PGrowTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    Effects VisitInvariant w e sig b k := by
  have old := PGrowTick.visitEffects hb edge h zero
  exact ⟨old.1,Image.joinMetadata (PGrowAll.edge (model := b) (s := s) hb.1 edge (.inr h)).files old.2⟩

theorem mmapEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PMmapTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    Effects VisitInvariant w e sig b k := by
  have old := PMmapTick.visitEffects hb edge h zero
  exact ⟨old.1,Image.joinMetadata (PMmapAll.edge (model := b) (s := s) hb.1 edge (.inr h)).files old.2⟩

end Kernel.Proofs.Direct.ProcessFilePool.Vm
