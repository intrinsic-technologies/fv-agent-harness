import Harness.Proofs.ProcessWorkRunChildClose
import Harness.Proofs.ProcessWorkRunChildDup
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.ProcessDescriptorsResumeReap

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.ProcessWorkRun.Child
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (User Call link)
open ChildCreate (Binding)
open JobChannel.HTTPS.Agent Harness.Spec.Runtime

variable {r : KernelRun} {q row : Fin 16} {b j h : Nat} {d : BitVec 64}

theorem Closed.le (shut : Closed r q j h d) : j ≤ h := by
  obtain ⟨_,_,next,gap⟩ := shut
  exact Nat.le_trans (Nat.le_of_lt next.order) gap.le

theorem Duplicated.le (dup : Duplicated r q j h d) : j ≤ h := by
  obtain ⟨_,_,next,_,gap⟩ := dup
  exact Nat.le_trans (Nat.le_of_lt next.order) gap.le

theorem Stdout.le (out : Stdout r q b h) : b ≤ h := by
  obtain ⟨_,close,dup⟩ := out
  exact Nat.le_trans close.le dup.le

theorem Stderr.le (err : Stderr r q b h) : b ≤ h := by
  obtain ⟨_,out,dup⟩ := err
  exact Nat.le_trans out.le dup.le

theorem childApproach : ChildCreate.ApproachFrame :=
  ChildCreate.approachFrame (fun out => out.channels)
    ⟨fun pick ne => ProcessDescriptors.ResumeCells.rejectedCells pick ne,
      fun fail out ne => ProcessDescriptors.ResumeCells.trapCells fail out ne⟩

structure ChildSlots (r : KernelRun) (q row : Fin 16) (b h : Nat) : Prop where
  cov : r.Covered h
  stop : User r.state h q
  alive : ∀ u, b ≤ u → u ≤ h → Transport.live link (r.state u) q
  writer : Binding (r.state b) q 3 row true
  stdout : FsRun.number (r.state b).cpu.external q 1 = 0

theorem ChildSlots.untilCall (w : ChildSlots r q row b h) (le : j ≤ h) (call : Call large r.state q j) :
    ChildSlots r q row b j :=
  ⟨w.cov.mono le,⟨call.1,call.2.1⟩,fun u lo hi => w.alive u lo (Nat.le_trans hi le),
    w.writer,w.stdout⟩

theorem ChildSlots.afterReader (w : ChildSlots r q row b h) (shut : Closed r q b h 2) :
    Binding (r.state h) q 3 row true ∧ FsRun.number (r.state h).cpu.external q 1 = 0 ∧
      FsRun.number (r.state h).cpu.external q 2 = 0 := by
  have slots := shut.slots childApproach BlockFrame.atUser w.cov w.stop w.alive
  exact ⟨(slots 3).2 (by decide) row true w.writer,((slots 1).1).trans w.stdout,
    (slots 2).1⟩

theorem ChildSlots.afterStdout (w : ChildSlots r q row b h) (out : Stdout r q b h) :
    Binding (r.state h) q 3 row true ∧ Binding (r.state h) q 1 row true ∧
      FsRun.number (r.state h).cpu.external q 2 = 0 := by
  obtain ⟨j,shut,dup⟩ := out
  obtain ⟨writer,empty,other⟩ := (w.untilCall dup.le dup.1.call).afterReader shut
  have slots := dup.slots (dst := 1) childApproach BlockFrame.atUser w.cov w.stop
    (fun u lo => w.alive u (Nat.le_trans shut.le lo)) rfl writer empty
  exact ⟨(slots 3).2 writer,(slots 1).2 writer,((slots 2).1).trans other⟩

theorem ChildSlots.afterStderr (w : ChildSlots r q row b h) (err : Stderr r q b h) :
    Binding (r.state h) q 3 row true ∧ Binding (r.state h) q 1 row true ∧
      Binding (r.state h) q 2 row true := by
  obtain ⟨j,out,dup⟩ := err
  obtain ⟨writer,stdout,empty⟩ := (w.untilCall dup.le dup.1.call).afterStdout out
  have slots := dup.slots (dst := 2) childApproach BlockFrame.atUser w.cov w.stop
    (fun u lo => w.alive u (Nat.le_trans out.le lo)) rfl writer empty
  exact ⟨(slots 3).2 writer,(slots 1).2 stdout,(slots 2).2 writer⟩

theorem ChildSlots.atExec (w : ChildSlots r q row b h) (wired : Wired r q b h) :
    Binding (r.state h) q 1 row true ∧ Binding (r.state h) q 2 row true := by
  obtain ⟨j,err,shut⟩ := wired
  obtain ⟨_,stdout,stderr⟩ := (w.untilCall shut.le shut.1.call).afterStderr err
  have slots := shut.slots childApproach BlockFrame.atUser w.cov w.stop
    (fun u lo => w.alive u (Nat.le_trans err.le lo))
  exact ⟨(slots 1).2 (by decide) row true stdout,(slots 2).2 (by decide) row true stderr⟩

end Harness.Proofs.ProcessWorkRun.Child
