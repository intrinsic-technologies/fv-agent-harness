import Harness.Proofs.IrqCoreDeferred
import Harness.Proofs.IrqCoreRF
import Harness.Spec.Agent.Confinement

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86Proofs X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device
open scoped X86.Machine.Hardware
variable {r : KernelRun} {k h j start : Nat} {v : Irq.View} {t : Cpu}

def NmiPauses (r : KernelRun) : Prop :=
  ∀ k, ∃ b, k ≤ b ∧ ∀ t, b < t → t ≤ b + 3 → r.signals t ≠ some .nmi

theorem FiniteNmiBursts.pauses (finite : FiniteNmiBursts r) : NmiPauses r := by
  obtain ⟨n,stop⟩ := finite
  intro k
  exact ⟨k+n,by omega,fun t lo _ => stop t (by omega)⟩

theorem ScheduledKernel.pause (o : ScheduledKernel r) (pauses : NmiPauses r) (k : Nat) :
    ∃ l, NmiBurst r k l ∧ (r.Covered (l+1) → ¬ Delivered r l) := by
  obtain ⟨b,lo,off⟩ := pauses k
  suffices ∀ budget j : Nat, j ≤ b+1 → b ≤ j+budget →
      ∃ l, NmiBurst r j l ∧ (r.Covered (l+1) → ¬ Delivered r l) from this b k (by omega) (by omega)
  intro budget
  induction budget with
  | zero =>
    intro j hi hj
    by_cases take : r.Covered (j+1) ∧ Delivered r j
    · have p := o.nmiPair take.1 take.2
      exact ⟨j+2,.cons p (.nil _),p.noRepeat o (off _ (by omega) (by omega))
        (off _ (by omega) (by omega))⟩
    · exact ⟨j,.nil _,fun cov d => take ⟨cov,d⟩⟩
  | succ n ih =>
    intro j hi hj
    by_cases take : r.Covered (j+1) ∧ Delivered r j
    · have p := o.nmiPair take.1 take.2
      by_cases endGap : b ≤ j
      · exact ⟨j+2,.cons p (.nil _),p.noRepeat o (off _ (by omega) (by omega))
          (off _ (by omega) (by omega))⟩
      obtain ⟨l,rest,finish⟩ := ih (j+2) (by omega) (by omega)
      exact ⟨l,.cons p rest,finish⟩
    · exact ⟨j,.nil _,fun cov d => take ⟨cov,d⟩⟩

noncomputable def IrqClock.ofPauses (o : ScheduledKernel r) (pauses : NmiPauses r)
    (start : Nat) : IrqClock r start := by
  let next := fun j => Classical.choose (o.pause pauses j)
  let cuts : Nat → Nat := Nat.rec start (fun _ prev => next prev + 1)
  exact ⟨cuts,fun i => next (cuts i),rfl,fun i => (Classical.choose_spec (o.pause pauses (cuts i))).1,
    fun _ => rfl,fun i => (Classical.choose_spec (o.pause pauses (cuts i))).2⟩

end JobChannel.HTTPS.Agent.Low
