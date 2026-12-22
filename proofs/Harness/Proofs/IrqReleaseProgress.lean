import Harness.Proofs.IrqReleaseErased
import Harness.Proofs.IrqCoreStep
import Harness.Proofs.IrqCoreFlow
import Harness.Proofs.IrqReleaseWalk
import Harness.Proofs.IrqReleaseSafety
import Harness.Spec.Agent.PipesTape

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime Kernel.Spec.Execution
open Low Low.Channel
open Low.Sched (M)

variable {r : KernelRun} {k l n : Nat}

namespace Low

def PermanentNmis (r : KernelRun) (k : Nat) : Prop :=
  ∀ n, r.Covered (k+2*n+1) ∧ Delivered r (k+2*n)

def NoNmiFlood (r : KernelRun) : Prop := ∀ k, ¬ PermanentNmis r k

theorem PermanentNmis.after (h : PermanentNmis r k) (burst : NmiBurst r k l) :
    PermanentNmis r l := by
  induction burst with
  | nil => exact h
  | @cons j _ _ _ ih =>
    apply ih
    intro i
    rw [show j+2+2*i = j+2*(i+1) by omega]
    exact h (i+1)

theorem ScheduledKernel.firstNormal (o : ScheduledKernel r) (h : ¬ PermanentNmis r k) :
    ∃ t, NmiBurst r k t ∧ (r.Covered (t+1) → ¬ Delivered r t) := by
  have miss : ∃ i, ¬ (r.Covered (k+2*i+1) ∧ Delivered r (k+2*i)) := by
    apply Classical.byContradiction
    intro no
    exact h (fun i => Classical.byContradiction (fun bad => no ⟨i,bad⟩))
  obtain ⟨i,stop⟩ := miss
  clear h
  induction i generalizing k with
  | zero => exact ⟨k,.nil _,fun cov d => stop ⟨cov,d⟩⟩
  | succ i ih =>
    by_cases pair : r.Covered (k+1) ∧ Delivered r k
    · rw [show k+2*(i+1) = k+2+2*i by omega] at stop
      obtain ⟨j,b,normal⟩ := ih stop
      exact ⟨j,.cons (o.nmiPair pair.1 pair.2) b,normal⟩
    · exact ⟨k,.nil _,fun cov d => pair ⟨cov,d⟩⟩

noncomputable def IrqClock.ofNoFlood (o : ScheduledKernel r) (live : NoNmiFlood r)
    (start : Nat) : IrqClock r start := by
  let endOf := fun j => Classical.choose (o.firstNormal (live j))
  let times : Nat → Nat := Nat.rec start (fun _ j => endOf j + 1)
  exact ⟨times,fun i => endOf (times i),rfl,
    fun i => (Classical.choose_spec (o.firstNormal (live (times i)))).1,
    fun _ => rfl,fun i => (Classical.choose_spec (o.firstNormal (live (times i)))).2⟩

theorem IrqClock.notFlood (c : IrqClock r k) : ¬ PermanentNmis r k := by
  intro h
  have burst := c.burst 0
  rw [c.first] at burst
  obtain ⟨cov,take⟩ := h.after burst 0
  exact c.normal 0 cov take

theorem NmiPauses.noFlood (h : NmiPauses r) (o : ScheduledKernel r) : NoNmiFlood r :=
  fun k => (IrqClock.ofPauses o h k).notFlood

theorem FiniteNmiBursts.noFlood (h : FiniteNmiBursts r) (o : ScheduledKernel r) : NoNmiFlood r :=
  h.pauses.noFlood o

end Low

end JobChannel.HTTPS.Agent
