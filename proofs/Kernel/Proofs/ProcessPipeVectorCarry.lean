import Kernel.Proofs.ProcessPipeVectorKernel
import Kernel.Proofs.ProcessPipeCallBoundary
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open ProcessPipeCall (physicalOwner)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem issuedSpan {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
    {k j r l : Nat} {i : Slot} {write : Bool} {a c : PlatformState}
    (path : Span e sig (IssuedKernel s k j i write) r a l c) :
    ∀ t, r ≤ t → t < l → ∀ p wr xs, Commit s k t p wr xs → Issuer pin s k t p wr xs i j := by
  refine path.fold (fun u _ => ∀ t, r ≤ t → t < u → ∀ p wr xs, Commit s k t p wr xs →
      Issuer pin s k t p wr xs i j) ?_ ?_
  · intro t lo hi
    omega
  intro u _ _ _ prev _ hit t lo hi p wr xs commit
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact prev t lo lt p wr xs commit
  exact (hit.1 p wr xs commit).2

theorem historyWithKernel {H : EntryHistory} (full : FramedWithKernel H) : HistoryWithKernel H := by
  intro w e sig b k u ret idle start n flag d x r a write h hist
  dsimp only
  intro first number
  obtain ⟨j,m,lo,prior,nrEq,pos,path⟩ := full (write := write) h hist first number
  have sim : Refinement.Match e sig b := ProcessBoundary.replay h.facts.boot
  have covered : CoveredPrefix e sig b j :=
    (sim.covered.mpr h.facts.covered).mono (by have := h.elapsed; omega)
  refine ⟨j,m,lo,prior,nrEq,pos,path.history.weaken ?_⟩
  rintro l c ⟨edges,_,back,kept⟩
  refine ⟨back,fun v ne => kept v (.inl ne),?_,?_⟩
  · intro _ notRead _
    apply kept
    right
    cases write
    · exact (notRead rfl).elim
    rfl
  intro k' p wr t xs first' lower upper commit
  have same : k' = k := by
    rcases Nat.lt_trichotomy k' k with lt | eq | gt
    · exact (first.2 _ lt first'.1).elim
    · exact eq
    exact (first'.2 _ gt first.1).elim
  subst k'
  have issuer := issuedSpan edges t lower upper p wr xs commit
  refine ⟨(physicalOwner h.facts.boot covered ⟨issuer.call.1,issuer.call.2.1⟩ issuer.endpoint).symm,?_⟩
  intro small
  have large : ¬ ((if write then (3 : Addr) else 2).toNat < 2) := by cases write <;> decide
  exact (large small).elim

theorem historyWith {H : EntryHistory} (full : HistoryWithKernel H) : HistoryWith H := by
  intro w e sig b k u ret idle start n flag d x r a write h history
  dsimp only
  intro first number
  obtain ⟨j,m,lo,prior,nrEq,pos,path⟩ := full (write := write) h history first number
  exact ⟨j,m,lo,prior,nrEq,pos,path.map fun _ _ _ _ _ hit => hit.1⟩

end Kernel.Proofs.Direct.ProcessPipeVector
