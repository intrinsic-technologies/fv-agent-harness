import Kernel.Proofs.BootContinuationRecurring

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Assembly (Here)
open Assembly.Slice (LaterUser)
open RunGuardCold (adminPath)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k cut : Nat} {poll : Resume.Post}

theorem firstRegistered (hb : Booted pin w e b) (stop : Resume.Ceases sig cut) :
    let tr := traceWith e sig b
    ∃ i, CoveredPrefix e sig b i ∧ Resume.SlotZero i (tr i) ∧ Kernel.Proofs.Checked.FirstUser tr i ∧
      Here w e sig b i (tr i) ∧ LaterUser w e sig b i (tr i) 0 := by
  have start := Assembly.Slice.adminStartup hb (adminPath hb sig)
  obtain ⟨i,cov,slot,first,chosen⟩ := firstArrival start stop
  have here := (Assembly.Slice.fromStartup hb start.toPrefix first).1
  exact ⟨i,cov,slot,first,here,Assembly.Slice.afterFirst chosen hb⟩

theorem VisitCases.later (h : VisitCases w e sig b poll)
    (stop : Resume.Ceases sig cut) (all : ∀ t, CoveredPrefix e sig b t)
    (hit : VisitAt w e sig b poll k (traceWith e sig b k)) :
    ∃ j, k < j ∧ VisitAt w e sig b poll j (traceWith e sig b j) := by
  rcases hit with ⟨p,_,src⟩ | ⟨priv,pc,inv⟩
  · rcases (h.atUser p src).2 with gap | ⟨_,_,edge,plan⟩
    · exact (all (k+1) k (Nat.lt_succ_self _) gap).elim
    obtain ⟨cov,atY,_⟩ := edge.actual rfl (all k)
    obtain ⟨j,le,_,out,_⟩ := plan.traced stop atY cov
    exact ⟨j,le,out.2⟩
  · obtain ⟨j,_,_,out,_⟩ := (h.idle (all k) priv pc inv).traced (b₀ := b) stop rfl (all k)
    exact ⟨j,out⟩

theorem VisitCases.unbounded (h : VisitCases w e sig b poll) (hb : Booted pin w e b)
    (stop : Resume.Ceases sig cut) (all : ∀ t, CoveredPrefix e sig b t) (n : Nat) :
    ∃ j, n ≤ j ∧ VisitAt w e sig b poll j (traceWith e sig b j) := by
  induction n with
  | zero =>
    obtain ⟨i,_,_,_,p,src⟩ := firstRegistered hb stop
    exact ⟨i,Nat.zero_le _,.inl ⟨p,0,src⟩⟩
  | succ n ih =>
    obtain ⟨i,lo,hit⟩ := ih
    obtain ⟨j,hi,next⟩ := h.later stop all hit
    exact ⟨j,Nat.lt_of_le_of_lt lo hi,next⟩

theorem progressOfCases
    (rest : ∀ {w e sig b cut}, Booted pin w e b → Resume.Ceases sig cut →
      (∀ t, CoveredPrefix e sig b t) → ∃ poll, VisitCases w e sig b poll) :
    Kernel.Proofs.Checked.FiniteNmiProgress pin := by
  rintro w e sig b hb ⟨cut,stop⟩
  obtain ⟨i,cov,slot,_⟩ := firstRegistered (sig := sig) (cut := cut) hb stop
  refine ⟨⟨i,cov,slot⟩,?_⟩
  intro all
  obtain ⟨_,h⟩ := rest (cut := cut) hb stop all
  intro k
  by_cases user : ∃ t, k ≤ t ∧ (traceWith e sig b t).cpu.CPL = 3 ∧
      (c6iMetalLayout.activeSlotOfCR3 (traceWith e sig b t).cpu.CR3).isSome
  · exact .inl user
  right
  intro horizon
  obtain ⟨t,lo,out⟩ := h.unbounded hb (cut := cut) stop all (max k (horizon+1))
  rcases out.userOrIdlePost.1 with active | idle
  · exact (user ⟨t,Nat.le_trans (Nat.le_max_left _ _) lo,active⟩).elim
  exact ⟨t,Nat.le_trans (Nat.le_max_right _ _) lo,idle⟩

end Kernel.Proofs.Direct.BootPair
