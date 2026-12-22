import Harness.Proofs.ProcessWorkRunBody
import Harness.Proofs.ProcessDisclosureOrigin
import Harness.Proofs.ProcessWorkOpenCalls
import Harness.Proofs.ChildBirthInherit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.ProcessWorkRun.Child
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open ProcessView (Call User Next link nr)
open JobChannel.HTTPS.Agent Harness.Spec.Runtime Harness.Spec.Headline
open Harness.Proofs.ProcessDisclosure
open Harness.Proofs.ProcessWorkspace (ScratchCalls AllocationVacancy)

variable {r : KernelRun} {k n i h birth b : Nat} {q : Fin 16}

private theorem marked (cov : r.Covered i) (user : User r.state i 1)
    (history : ∀ t, t < i → Call large r.state 1 t →
      ¬ ProcessDescriptors.Rebinds (r.state t) 1) :
    ramReadU32 (r.state i).cpu.external (Transport.fdAddr link 1 1) &&&
      0x20000 = 0x20000 := by
  have boot : Booted pin r.world r.env r.initial := by rw [pin_eq_pinned]; exact r.boot
  have sim : Kernel.Proofs.Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay boot
  have src := (ProcessBoundary.visit boot cov user).2.user
  have orig := (src.system.roles.boot 1 (.inl src.runnable) (by decide)).1
  have fixed := src.system.fixed.bound 1 1 orig (by decide)
  have bound := fixed (by
    intro t lt call
    have pre := sim.state (cov.mono (Nat.le_of_lt lt))
    rw [← pre]
    apply history t lt
    have issued : Call pin r.state 1 t := by
      unfold ProcessView.Call Transport.entered Harness.Spec.Runtime.Run.state
      rw [pre,sim.state (cov.mono lt)]
      exact call
    rw [pin_eq_pinned] at issued
    exact issued)
  obtain ⟨p,w,_,pipe,o,_,desc,kind,obj⟩ := bound
  obtain ⟨owner,channels⟩ := src.system.channels
  have ch := channels 1 1 (.inl src.runnable)
  dsimp only [FsRun.Descriptor] at ch
  rw [desc.1,Nat.add_sub_cancel,kind,obj] at ch
  have right := (ch (Nat.succ_ne_zero _)).2.2 (by cases w <;> decide)
  unfold Harness.Spec.Runtime.Run.state
  rw [sim.state cov]
  rcases right with old | fresh
  · exact old.2.2.2.1
  exact (fresh.1 pipe).elim

private theorem parentMark {ev : ResultIO.Event}
    (cov : r.Covered i) (user : User r.state i 1)
    (start : FirstUser r.state k) (calls : ScratchCalls r k n)
    (vacant : AllocationVacancy r k n)
    (visit : Capture.Visit r k n ev) (pipe : Capture.PipeCall r ev)
    (quiet : ∀ t, ev.resume ≤ t → t < i → ¬ Call large r.state 1 t) :
    ramReadU32 (r.state i).cpu.external (Transport.fdAddr link 1 1) &&&
      0x20000 = 0x20000 := by
  obtain ⟨low,issued,next,high⟩ := visit
  have bound := Nat.lt_of_lt_of_le next.order high
  have num : nr r.state ev.issue = 27 := pipe.1
  have cut : AllocationVacancy r k (ev.issue-k) :=
    fun j lo hi => vacant j lo (by omega)
  have before := calls ev.issue low bound issued (by rw [num]; decide) cut
  apply marked cov user
  intro t lt call
  have lo : k ≤ t := Nat.le_of_not_lt fun early => start.2 t early call.1
  rcases Nat.lt_trichotomy t ev.issue with prior | eq | later
  · obtain ⟨safe,closes,_⟩ := before t lo prior call
    simp only [List.mem_cons,List.not_mem_nil,or_false,nr] at safe closes
    unfold ProcessDescriptors.Rebinds
    intro bind
    split at bind <;> first | contradiction | omega
  · subst t
    unfold ProcessDescriptors.Rebinds
    unfold nr at num
    rw [num]
    exact id
  rcases Nat.lt_or_ge t ev.resume with interior | after
  · exact (next.away t later interior ⟨call.1,call.2.1⟩).elim
  exact (quiet t after lt call).elim

theorem inheritedPair (choice : ProcessSwitch.ChoiceVisits) (cov : r.Covered (k+n))
    (start : FirstUser r.state k) (calls : ScratchCalls r k n)
    (vacant : AllocationVacancy r k n) (proof : ProcessTools.RunProof Observed r k n)
    (origin : Capture.ChildOrigin r k h q 1 i birth) (high : h < k+n)
    (le : b ≤ h) (first : Capture.InitialCall r birth q b) :
    ∃ row : ResultIO.Row, ChildCreate.Binding (r.state b) q 2 row false ∧
      ChildCreate.Binding (r.state b) q 3 row true ∧ FsRun.number (r.state b).cpu.external q 1 = 0 := by
  have hi := Nat.lt_trans origin.2.2.2.2.1.order (Nat.lt_trans origin.2.1 high)
  have num : nr r.state i = 22 := by rw [nr,origin.2.2.2.1]; rfl
  obtain ⟨idx,f,a,s,es,t,record⟩ := proof i origin.1 hi origin.2.2.1
    (.inl (by rw [num]; decide))
  obtain ⟨ev,rfl,seen⟩ := record.facts.fork num
  obtain ⟨⟨low,_,_,issue⟩,next,earlier⟩ := record.past.calls.2.1 ev (.head _)
  have visit : Capture.Visit r k n ev := ⟨low,issue,next,Nat.le_trans earlier (Nat.le_of_lt hi)⟩
  have quiet : ∀ u, ev.resume ≤ u → u < i → ¬ Call large r.state 1 u := by
    intro u lo lt call
    obtain ⟨_,mem,_⟩ := pastSincePipe record.past lo lt call
    exact List.not_mem_nil mem
  have mark := parentMark (cov.mono (Nat.le_of_lt hi)) record.active.user start calls
    vacant visit seen.paired.pipe quiet
  obtain ⟨row,made⟩ := seen.paired.created
  exact ⟨row,origin.firstPair choice (cov.mono (Nat.le_trans le (Nat.le_of_lt high))) le first
    visit seen.paired.pipe seen.paired.free made earlier quiet mark⟩

end Harness.Proofs.ProcessWorkRun.Child
