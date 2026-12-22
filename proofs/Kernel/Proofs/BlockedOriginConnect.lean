import Kernel.Proofs.BlockedOriginScheduler
import Kernel.Proofs.RestartUserFrames
import Kernel.Proofs.ProcessPipeVisitOther
import Kernel.Proofs.PipeRetrySleeping
import Kernel.Proofs.ProcessPipeVectorKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold ProcessSwitch
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem choiceByUser (restarts : ProcessPipeVisit.RestartByUser) : ChoiceByUser := by
  intro w e sig b u ret k x v l facts choice run old le inside cov user
  rcases restarts facts choice run le inside cov user with
    ⟨d,y,kd,dl,wait,round,fr,quiet⟩ | ⟨quiet,fr⟩
  · have fresh := wait.parkFacts (fun _ h => nomatch h)
    refine .inr ⟨d,y,kd,Nat.le_of_lt dl,⟨none,0x2071d0,fresh,.inl (scanRound fresh round)⟩,?_⟩
    exact silentCarries old (Nat.le_of_lt kd)
      (fun r lo hi => inside r lo (by omega)) fr quiet
  left
  apply old.carry
  intro i blocked
  obtain ⟨words,reads⟩ := fr i blocked.1
  refine ⟨blocked.prior words,le,fun r lo hi hit => inside r lo hi hit.1,
    words,fun _ => reads,?_⟩
  intro j ip pending a p wr first issue r lo hi xs
  exact quiet r lo hi a p wr xs first

theorem callbackByUser (scalarPlan : ScalarSleeping)
    (vector : ProcessPipeVector.HistoryWithKernel Sleepers)
    (other : ProcessPipeVisit.OtherPlans) : CallbackByUser := by
  intro w e sig b u ret idle first n flag d x t a l h
  dsimp only
  intro old prev cut tl cov user
  have sim := ProcessBoundary.replay (sig := sig) h.facts.boot
  have cover := sim.covered.mpr cov
  obtain ⟨k,kt,start⟩ := RunIngress.firstUserUpTo _ t h.facts.seen
  have firstUser : FirstUser (Execution.traceWith e sig b) k := by
    refine ⟨?_,?_⟩
    · rw [sim.state (cover.mono (by omega : k ≤ l))]
      exact start.1
    intro r lt
    rw [sim.state (cover.mono (by omega : r ≤ l))]
    exact start.2 r lt
  let i := roundSlot first n
  let number := procWord i x.cpu.external 14
  let result := ∃ m r y, t < r ∧ r ≤ l ∧
    ParkReturn w e sig b u ret idle flag number t a m r y ∧
      BodyHistory e sig b i number t a r y
  have scalarCase (wr : Bool) (eq : number.toNat = scalar wr) : result := by
    obtain ⟨m,pos,plan⟩ := scalarPlan h old firstUser cover tl eq
    obtain ⟨r,y,lo,hi,_,_,out,frames,own⟩ := byUser plan (fun step => step.1.1.kernel)
      h.facts.actual h.facts.covered tl user
    refine ⟨m,r,y,by omega,hi,out,frames.peer,fun _ _ => frames.blocked,?_⟩
    intro k' p dir v xs first' low high hit
    have same := first'.unique firstUser
    subst k'
    obtain ⟨owner,answer⟩ := own hi p dir v xs low high hit
    exact ⟨owner,fun _ => answer⟩
  have vectorCase (wr : Bool) (eq : number = if wr then 3 else 2) : result := by
    obtain ⟨j,m,_,_,_,pos,plan⟩ := vector (write := wr) h old firstUser eq
    obtain ⟨r,y,lo,hi,_,_,out,frames⟩ := byUser plan (fun step => step.2)
      h.facts.actual h.facts.covered tl user
    unfold result
    rw [eq]
    exact ⟨m,r,y,by omega,hi,out,frames⟩
  have slow (eq : number = 24 ∨ number = 30) : result := by
    obtain ⟨m,pos,plan⟩ := other h eq
    obtain ⟨r,y,lo,hi,_,_,out,frames⟩ := byUser plan (fun step => step.1.1.1.kernel)
      h.facts.actual h.facts.covered tl user
    exact ⟨m,r,y,by omega,hi,out,frames⟩
  obtain ⟨_,saved⟩ := h.entry.saved
  have eligible := saved.number
  simp only [Assembly.Slice.RetryNumber,List.mem_cons,List.not_mem_nil,or_false] at eligible
  rcases eligible with eq | eq | eq | eq | eq | eq
  · exact scalarCase false (congrArg BitVec.toNat eq)
  · exact scalarCase true (congrArg BitVec.toNat eq)
  · exact vectorCase false eq
  · exact vectorCase true eq
  · exact slow (.inl eq)
  exact slow (.inr eq)

theorem userHistory
    (scalar : FreshBound (fun n => n < 2))
    (vector : FreshBound (fun n => n = 2 ∨ n = 3))
    (others : OtherBound)
    (scalarPlan : ScalarSleeping)
    (vectorPlan : ProcessPipeVector.HistoryWithKernel Sleepers)
    (otherPlans : ProcessPipeVisit.OtherPlans)
    (restarts : ProcessPipeVisit.RestartByUser) : UserHistory :=
  userHistoryOfGroups scalar vector others (callbackByUser scalarPlan vectorPlan otherPlans)
    (choiceByUser restarts)

end Kernel.Proofs.Direct.PipeRetry
