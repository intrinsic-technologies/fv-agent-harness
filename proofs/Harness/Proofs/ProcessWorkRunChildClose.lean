import Harness.Proofs.ProcessWorkRunChildSlots
import Kernel.Proofs.ChildBirthApplied
import Kernel.Proofs.ProcessDescriptorsCloseApplied
import Kernel.Proofs.ProcessDescriptorsResumeApplied

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (link Call User)
open ChildCreate (Binding Cell table_number)
open JobChannel.HTTPS.Agent Harness.Spec.Runtime

variable {r : KernelRun} {q : Fin 16} {j h : Nat} {d : BitVec 64}

theorem Closed.slots (closed : Closed r q j h d)
    (frame : ChildCreate.ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (stop : User r.state h q)
    (live : ∀ u, j ≤ u → u ≤ h → Transport.live link (r.state u) q)
    (f : Fin 32) :
    FsRun.number (r.state h).cpu.external q f =
      (if f.val = d.toNat then 0 else FsRun.number (r.state j).cpu.external q f) ∧
    (f.val ≠ d.toNat → ∀ row write,
      Binding (r.state j) q f.val row write → Binding (r.state h) q f.val row write) := by
  obtain ⟨close,l,next,gap⟩ := closed
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have call : Call pin r.state q j := by rw [pin_eq_pinned]; exact close.call
  have cut := cov.mono gap.le
  have sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay boot
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued boot (cut.mono next.order) call
  have pre := sim.state (cut.mono (Nat.le_of_lt next.order))
  have user := next.stop.1
  change (Kernel.Spec.Execution.traceWith r.env r.signals r.initial l).cpu.CPL = 3 at user
  rw [sim.state cut] at user
  have num : (Kernel.Proofs.Checked.Execution.traceWith r.env r.signals r.initial j).cpu.GPR[0].toNat = 5 := by
    rw [← pre]
    exact congrArg BitVec.toNat close.number
  obtain ⟨t,m,x,res,tm,ml,app,tables,answer⟩ :=
    ProcessDescriptors.ResumeCells.closeCells ent issued num next.order user
  have before := cut.mono (Nat.le_trans (Nat.le_of_lt tm) ml)
  have actual := ProcessFiles.physicalApplied sim before app
  have post := ProcessDescriptors.closeApplied boot before call
    (congrArg BitVec.toNat close.number) actual f
  have rest := answerSlots frame stable cov stop live next gap
    (Nat.lt_trans app.order tm) ml answer
  have slot : FsRun.number x.cpu.external q f =
      if f.val = d.toNat then 0 else FsRun.number (r.state j).cpu.external q f := by
    rw [table_number tables,← sim.state before]
    have arg := close.fd
    unfold Harness.Spec.Runtime.Run.state at arg
    rw [arg] at post
    change (ramReadU16 _ (Transport.fdAddr link q f)).toNat = _
    rw [post]
    split <;> rfl
  refine ⟨(rest.index f).trans slot,?_⟩
  intro miss row write old
  rw [ite_eq_right miss] at slot
  obtain ⟨u,_,pub,ans⟩ := ProcessFiles.closeResult ent issued num app.order (.inr app.pc)
  have same := ProcessFiles.unique pub app
  subst u
  have kept := (ChildBirth.closeKeeps ans).trans (.of_frame tables)
  rw [← pre] at kept
  obtain ⟨o,cell,kind,obj⟩ := ChildCreate.Binding.slot (f := f) old
  have idx := slot.trans cell
  have fields := kept.description answer.resources.tables (q := q) (f := f)
    (by rw [idx]; exact Nat.succ_ne_zero _)
  rw [idx] at fields
  exact (rest.binding f.val row write).mpr (Cell.binding (f := f)
    answer.resources.tables.balanced ⟨o,idx,fields.1.symm.trans kind,fields.2.symm.trans obj⟩)

end Harness.Proofs.ProcessWorkRun.Child
