import Harness.Proofs.ChildBirthFirst
import Kernel.Proofs.ChildCreateApply
import Kernel.Proofs.ChildCreateReply
import Kernel.Proofs.ChildCreateWorker
import Kernel.Proofs.ProcessSwitchAnswerReturns
import Kernel.Proofs.BlockFrameCommons
import Kernel.Proofs.ProcessDescriptorsResumeReap

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ProcessDisclosure.Capture
open Harness.Spec.Headline Harness.Spec.Headline.ResultIO
open Kernel.Spec.Guarantees Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView (User link)
open Kernel.Proofs.Direct
open JobChannel.HTTPS.Agent

variable {r : KernelRun} {k n j i birth h : Nat} {q : Fin 16} {ev : Event} {row : Row}

private theorem workerSlots (boot : Booted pin r.world r.env r.initial)
    (tools : BlockFrame.ToolsFrame) (cov : r.Covered i)
    (start : User r.state j 1) (le : j ≤ i) (stop : User r.state i 1)
    (no : ∀ t, j ≤ t → t < i → ¬ ProcessView.Call pin r.state 1 t) :
    ChildCreate.WorkerFields (r.state j) (r.state i) := by
  suffices ∀ fuel : Nat, i - j < fuel → BlockFrame.Same r.state 1 j i by
    have same := this (i+1) (by omega)
    exact ⟨same.index,same.fields⟩
  intro fuel
  induction fuel generalizing i j with
  | zero => omega
  | succ fuel ih =>
    intro bound
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact BlockFrame.Same.refl _ _ _
    by_cases middle : ∃ t, j < t ∧ t < i ∧ User r.state t 1
    · obtain ⟨t,lo,hi,seen⟩ := middle
      have prior := ih (cov.mono (Nat.le_of_lt hi)) start (Nat.le_of_lt lo) seen
        (fun u a b => no u a (Nat.lt_trans b hi)) (by omega)
      exact prior.trans (ih cov seen (Nat.le_of_lt hi) stop
        (fun u a b => no u (by omega) b) (by omega))
    exact tools boot cov stop lt start.1 (fun t a b hit => middle ⟨t,a,b,hit⟩)
      (fun call => (no j (Nat.le_refl _) lt call).elim)

theorem ChildOrigin.firstEmpty (origin : ChildOrigin r k j q 1 i birth)
    (frame : ChildCreate.ApproachFrame) (stable : BlockFrame.AtUser)
    (cov : r.Covered h) (hi : h ≤ j) (first : InitialCall r birth q h)
    (mark : ramReadU32 (r.state i).cpu.external (Transport.fdAddr link 1 1) &&&
      0x20000 = 0x20000) :
    FsRun.number (r.state h).cpu.external q 1 = 0 := by
  have slots := origin.firstSlots frame stable cov hi first
  have cut := cov.mono (Nat.le_of_lt first.1)
  have run := origin.runnable cut
  obtain ⟨_,_,entry,nr,app,ok,result,_,_⟩ := origin
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have call : ProcessView.Call pin r.state 1 i := by
    rw [pin_eq_pinned]
    exact entry
  obtain ⟨v,_,pid,state,copy⟩ :=
    ChildCreate.forkEntries boot cut call (congrArg BitVec.toNat nr) app ok
  have slot := sameLiveSlot (p := q) (q := v) cut (Nat.le_of_lt app.order)
    entry.1 (.inl run) (.inl state) (result.symm.trans pid.symm)
  subst v
  exact (slots.index 1).trans (ChildCreate.markedEmpty (x := r.state i) (y := r.state birth) (copy 1) mark)

theorem ChildOrigin.firstPair (origin : ChildOrigin r k j q 1 i birth)
    (choice : ProcessSwitch.ChoiceVisits)
    (cov : r.Covered h) (hi : h ≤ j) (first : InitialCall r birth q h)
    (visit : Visit r k n ev) (pipe : PipeCall r ev) (free : FreePair r ev.issue)
    (made : Created r ev row) (le : ev.resume ≤ i)
    (no : ∀ t, ev.resume ≤ t → t < i → ¬ Transport.entered Harness.Spec.Runtime.large r.state t 1)
    (mark : ramReadU32 (r.state i).cpu.external (Transport.fdAddr link 1 1) &&&
      0x20000 = 0x20000) :
    PipeEnd r h q 2 row false ∧ PipeEnd r h q 3 row true ∧
      FsRun.number (r.state h).cpu.external q 1 = 0 := by
  have boot : Booted pin r.world r.env r.initial := by
    rw [pin_eq_pinned]
    exact r.boot
  have entry := origin.2.2.1
  have stop : User r.state i 1 := ⟨entry.1,entry.2.1⟩
  have cut := cov.mono (Nat.le_of_lt (Nat.lt_trans origin.2.2.2.2.1.order first.1))
  have quiet : ∀ t, ev.resume ≤ t → t < i → ¬ ProcessView.Call pin r.state 1 t := by
    rw [pin_eq_pinned]
    exact no
  have call : ProcessView.Call pin r.state 1 ev.issue := by
    rw [pin_eq_pinned]
    exact visit.2.1
  have channels : ChildCreate.ParkChannels := fun out => out.channels
  have cells : ChildCreate.RejectionCells :=
    ⟨fun pick ne => ProcessDescriptors.ResumeCells.rejectedCells pick ne,
      fun fail out ne => ProcessDescriptors.ResumeCells.trapCells fail out ne⟩
  obtain ⟨read,write⟩ := ChildCreate.inheritedAtIssue channels cells
    (ProcessSwitch.ChoiceVisits.answerReturns choice)
    boot cut BlockFrame.toolsFrame le stop quiet call visit.2.2.1 pipe.1 pipe.2.1 free pipe.2.2
  have slots := workerSlots (r := r) boot BlockFrame.toolsFrame cut visit.2.2.1.stop le stop quiet
  have bal := ChildCreate.userBalanced boot cut stop
  have frame : ChildCreate.ApproachFrame := ChildCreate.approachFrame channels cells
  have stable : BlockFrame.AtUser := BlockFrame.atUser
  exact ⟨(origin.firstBinding frame stable cov hi first 2 row false).mpr
      ⟨read,slots.binding bal made.2.2.2.2.1⟩,
    (origin.firstBinding frame stable cov hi first 3 row true).mpr
      ⟨write,slots.binding bal made.2.2.2.2.2⟩,
    origin.firstEmpty frame stable cov hi first mark⟩

end Harness.Proofs.ProcessDisclosure.Capture
