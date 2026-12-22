import Harness.Proofs.IrqCoreFlow
import Harness.Proofs.IrqCorePlatform

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
variable {r : KernelRun} {k start : Nat}

private theorem pending_without_signal (h : r.signals k ≠ some .nmi)
    (p : (before r k).cpu.Current_Event = .NMI_Event) :
    (r.state k).cpu.Current_Event = .NMI_Event := by
  rw [before_eq] at p
  rcases he : r.signals k with _ | (_ | v) <;> rw [he] at p
  · exact p
  · exact False.elim (h he)
  · change X86.Helpers.Asynchronous_Event_Type.Interrupt_Event = .NMI_Event at p
    contradiction

theorem NmiPair.noRepeat (p : NmiPair r k) (o : ScheduledKernel r)
    (h1 : r.signals (k+1) ≠ some .nmi) (h2 : r.signals (k+2) ≠ some .nmi)
    (cov : r.Covered (k+2+1)) : ¬ Delivered r (k+2) := by
  intro d
  have cleared := ((o.journal p.first.covered).taken p.delivered).2
  exact cleared (pending_without_signal h1 ((o.journal (k := k+1) p.covered).event
    (pending_without_signal h2 (((o.journal cov).taken d).1))))

theorem ScheduledKernel.skip (o : ScheduledKernel r) (finite : FiniteNmiBursts r) (k : Nat) :
    ∃ l, NmiBurst r k l ∧ (r.Covered (l+1) → ¬ Delivered r l) := by
  obtain ⟨N,h⟩ := finite
  suffices ∀ budget j : Nat, N ≤ j+budget →
      ∃ l, NmiBurst r j l ∧ (r.Covered (l+1) → ¬ Delivered r l) from this N k (by omega)
  intro budget
  induction budget with
  | zero =>
    intro j hj
    by_cases hdel : r.Covered (j+1) ∧ Delivered r j
    · have p := o.nmiPair hdel.1 hdel.2
      exact ⟨j+2, .cons p (.nil _), p.noRepeat o (h _ (by omega)) (h _ (by omega))⟩
    · exact ⟨j, .nil _, fun cov d => hdel ⟨cov,d⟩⟩
  | succ n ih =>
    intro j hj
    by_cases hdel : r.Covered (j+1) ∧ Delivered r j
    · obtain ⟨l,burst,finish⟩ := ih (j+2) (by omega)
      exact ⟨l,.cons (o.nmiPair hdel.1 hdel.2) burst,finish⟩
    · exact ⟨j,.nil _,fun cov d => hdel ⟨cov,d⟩⟩

structure IrqClock (r : KernelRun) (start : Nat) where
  cut : Nat → Nat
  hit : Nat → Nat
  first : cut 0 = start
  burst : ∀ i, NmiBurst r (cut i) (hit i)
  succ : ∀ i, cut (i+1) = hit i + 1
  normal : ∀ i, r.Covered (hit i+1) → ¬ Delivered r (hit i)

noncomputable def IrqClock.ofFinite (o : ScheduledKernel r) (finite : FiniteNmiBursts r)
    (start : Nat) : IrqClock r start := by
  let next := fun j => Classical.choose (o.skip finite j)
  let cuts : Nat → Nat := Nat.rec start (fun _ prev => next prev + 1)
  exact ⟨cuts,fun i => next (cuts i),rfl,fun i => (Classical.choose_spec (o.skip finite (cuts i))).1,
    fun _ => rfl,fun i => (Classical.choose_spec (o.skip finite (cuts i))).2⟩

theorem IrqClock.increases (c : IrqClock r start) (i : Nat) : c.cut i < c.cut (i+1) := by
  rw [c.succ]
  exact Nat.lt_succ_of_le (c.burst i).order

theorem IrqClock.cofinal (c : IrqClock r start) (i : Nat) : start + i ≤ c.cut i := by
  induction i with
  | zero => exact Nat.le_of_eq c.first.symm
  | succ i ih => exact Nat.lt_of_le_of_lt ih (c.increases i)

theorem IrqClock.padding (c : IrqClock r start) (o : ScheduledKernel r)
    (i j : Nat) (lo : c.cut i ≤ j) (hi : j < c.hit i) : NoIssue r j :=
  (c.burst i).quiet o j lo hi

end JobChannel.HTTPS.Agent.Low
