import Kernel.Proofs.ChildCreateSpec
import Kernel.Proofs.ChildRow
import Kernel.Proofs.ChildCreatePreserve
import Kernel.Proofs.BlockFrameHistory
import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option backward.isDefEq.lazyWhnfCore true
namespace Kernel.Proofs.Direct.ChildBirth
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Statement
open ProcessView (User Call nr)
open ChildCreate (Binding Cell SlotFrame)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {s : TraceStates} {d j : Nat} {p row : Fin 16}

theorem atUser (boot : Booted pin w e b) (cov : CoveredPrefix e sig b j)
    (cpl : (traceWith e sig b j).cpu.CPL = 3) :
    (∃ v, User (traceWith e sig b) j v) ∧ FsRun.Balanced (traceWith e sig b j).cpu.external := by
  have sim := ProcessBoundary.replay (sig := sig) boot
  rw [sim.state cov] at cpl
  rcases (ProcessBoundary.family.work.physical.user boot (sim.covered.mp cov) cpl).hit with
    ⟨_,v,src⟩ | ⟨priv,_,_⟩
  · refine ⟨⟨v,?_⟩,?_⟩
    · unfold User
      rw [sim.state cov]
      exact ⟨cpl,src.user.cpu.ready.slot.active⟩
    · rw [sim.state cov]
      exact src.resources.tables.balanced
  exact absurd (priv.symm.trans cpl) (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem sameSlots (same : BlockFrame.Same s p d j)
    (before : FsRun.Balanced (s d).cpu.external)
    (after : FsRun.Balanced (s j).cpu.external) : SlotFrame (s d) (s j) p := by
  refine ⟨same.index,same.fields,?_⟩
  intro fd row wr
  constructor
  · intro h
    obtain ⟨f,rfl,o,num,kind,obj⟩ := h.cell
    have idx := (same.index f).symm.trans num
    obtain ⟨tag,which⟩ := same.fields f o idx
    unfold FsRun.fileKind at tag
    unfold FsRun.object at which
    rw [Nat.add_sub_cancel] at tag which
    exact Cell.binding (f := f) before ⟨o,idx,tag.symm.trans kind,which.symm.trans obj⟩
  intro h
  obtain ⟨f,rfl,o,num,kind,obj⟩ := h.cell
  obtain ⟨tag,which⟩ := same.fields f o num
  unfold FsRun.fileKind at tag
  unfold FsRun.object at which
  rw [Nat.add_sub_cancel] at tag which
  exact Cell.binding (f := f) after
    ⟨o,(same.index f).trans num,tag.trans kind,which.trans obj⟩

end Kernel.Proofs.Direct.ChildBirth
