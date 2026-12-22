import Kernel.Proofs.ProcessPipeCallWindow
import Kernel.Proofs.ProcessRingsWindow
import Kernel.Proofs.CheckedRefinement

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRings (HeadSite RingSite Advance Lower Quiet Open Completed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {j k n t u N m : Nat} {b : PlatformState} {r o : StepObs} {p : ProcessView.Rings.Pipe}

private theorem noSite (away : AwayFromRing (s t)) : ¬ RingSite s t := by
  rintro ⟨_,h | h | h⟩
  · exact away.1 h
  · exact away.2.1 h
  exact away.2.2 h

variable [Kernel.Proofs.NetworkConfig]

theorem headWindow (cov : CoveredPrefix e sig b (k+N+1))
    (eq : ∀ i ≤ k+N+1, s i = traceWith e sig b i) (le : n ≤ N)
    (head : HeadStep w e sig p m (k+n) (traceWith e sig b (k+n))
      (traceWith e sig b (k+n+1)) o)
    (plan : CountPlan w e sig p m (k+n+1) (traceWith e sig b (k+n+1))) :
    HeadSite s (k+n) p ∧ Completed s k p n N ∧ Advance s (k+n) p m := by
  have facts := HeadStep.advance (s := traceWith e sig b) head
  obtain ⟨t,lo,hi,path,ret⟩ := plan.through (k := k+N+1)
    (fun i h => cov i (by omega)) (by omega) facts.2.2.2.1 facts.2.2.2.2.1
  have keep := observedWindow cov eq hi facts.2.2.2.1 facts.2.2.2.2.1 path
  rw [← eq (k+n) (by omega),← eq (k+n+1) (by omega)] at head
  obtain ⟨priv,pc,reg,next,_,adv⟩ := HeadStep.advance (s := s) head
  refine ⟨⟨priv,pc,reg,next⟩,⟨t-k,by omega,?_,?_⟩,adv⟩
  · intro i h₁ h₂ _
    exact noSite (keep.1 (k+i) (by omega) (by omega))
  intro before
  have step := ret (by omega)
  rw [← eq t (by omega),← eq (t+1) (by omega)] at step
  rw [show k+(t-k) = t by omega]
  exact countChanged adv (by omega) (fun i l h => (keep.2 i (by omega) h).2 p)
    (CountStep.lower (s := s) step).2.2.2.2

theorem countWindow (first : FirstUser s k) (cov : CoveredPrefix e sig b (k+N+1))
    (eq : ∀ i ≤ k+N+1, s i = traceWith e sig b i) (le : n ≤ N)
    (head : HeadStep w e sig p m u (traceWith e sig b u) (traceWith e sig b (u+1)) r)
    (path : Span e sig (SlotModel.Trap.Interruption w e sig)
      (u+1) (traceWith e sig b (u+1)) (k+n) (traceWith e sig b (k+n)))
    (sub : CountStep w e sig p m (k+n) (traceWith e sig b (k+n))
      (traceWith e sig b (k+n+1)) o) :
    ¬ HeadSite s (k+n) p ∧
      (s (k+n)).cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat ∧
      Open s k p (u-k) n m ∧ Lower s (k+n) p m := by
  have lo := pauseLe path
  have facts := HeadStep.advance (s := traceWith e sig b) head
  have keep := observedWindow cov eq (by omega : k+n ≤ k+N+1)
    facts.2.2.2.1 facts.2.2.2.2.1 path
  rw [← eq u (by omega),← eq (u+1) (by omega)] at head
  rw [← eq (k+n) (by omega),← eq (k+n+1) (by omega)] at sub
  obtain ⟨priv,pc,reg,next,_,adv⟩ := HeadStep.advance (s := s) head
  obtain ⟨priv',pc',reg',_,lower⟩ := CountStep.lower (s := s) sub
  have start : k ≤ u := by
    rcases Nat.lt_or_ge u k with lt | ge
    · have hk : (s k).cpu.CPL = 0 := by
        rcases Nat.lt_or_eq_of_le (by omega : k ≤ k+n) with less | same
        · exact (keep.2 k lt less).1
        rw [same]
        exact priv'
      exact absurd (hk.symm.trans first.1) (by decide)
    exact ge
  refine ⟨?_,reg',?_,lower⟩
  · intro site
    have bad := pc'.symm.trans site.2.1
    contradiction
  unfold Open
  rw [show k+(u-k) = u by omega]
  exact ⟨by omega,⟨priv,pc,reg,next⟩,adv,fun i l h => (keep.2 (k+i) (by omega) (by omega)).2 p⟩

def ReadEffect (s : TraceStates) (k n N : Nat) (p : ProcessView.Rings.Pipe) : Prop :=
  (HeadSite s (k+n) p ∧ Completed s k p n N ∧ ∃ m, Advance s (k+n) p m) ∨
    (¬ HeadSite s (k+n) p ∧ (s (k+n)).cpu.GPR[12].toNat = (ProcessView.Rings.base p + 16).toNat ∧
      ∃ j m, Open s k p j n m ∧ Lower s (k+n) p m)

theorem Consume.effectOfMatch (h : Consume w e sig b (k+n) p) (sim : Refinement.Match e sig b)
    (first : FirstUser (Kernel.Spec.Execution.traceWith e sig b) k)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b (k+N+1)) (le : n ≤ N) :
    ReadEffect (Kernel.Spec.Execution.traceWith e sig b) k n N p := by
  have eq : ∀ i ≤ k+N+1, Kernel.Spec.Execution.traceWith e sig b i = traceWith e sig b i :=
    fun _ hi => sim.state (cov.mono hi)
  cases h with
  | head hd plan =>
    obtain ⟨site,done,adv⟩ := headWindow (sim.covered.mp cov) eq le hd plan
    exact .inl ⟨site,done,_,adv⟩
  | lower hd path sub =>
    obtain ⟨no,reg,started,dec⟩ := countWindow first (sim.covered.mp cov) eq le hd path sub
    exact .inr ⟨no,reg,_,_,started,dec⟩

end Kernel.Proofs.Direct.ProcessPipeCall
