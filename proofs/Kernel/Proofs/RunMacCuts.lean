import Kernel.Proofs.IngressRunBefore
import Kernel.Proofs.IngressRunAbsent
import Kernel.Proofs.RunMacAdmin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunMac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions MacLog

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k n : Nat}

theorem Fresh.unusedAt (h : Fresh w e sig b n) (le : k ≤ n) (i : Fin 6) :
    ¬ Seen w (stores e sig b) k i := by
  intro seen
  apply h.unused i
  suffices ∀ m, k ≤ m → m ≤ n → Seen w (stores e sig b) m i from
    this n le (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro lo _
    obtain rfl := Nat.eq_zero_of_le_zero lo
    exact seen
  | succ m ih =>
    intro lo hi
    rcases Nat.lt_or_eq_of_le lo with earlier | rfl
    · exact (h.checked m hi).write.keep (ih (Nat.le_of_lt_succ earlier) (Nat.le_of_succ_le hi))
    · exact seen

theorem Fresh.historyAt (h : Fresh w e sig b n) (hb : Booted pin w e b)
    (le : k ≤ n) : MacLog.At w e sig b k := by
  induction k with
  | zero => exact History.init hb
  | succ k ih => exact (h.checked k le).advance hb.1 (ih (Nat.le_of_succ_le le))

theorem Fresh.inactiveAt (h : Fresh w e sig b n) (hb : Booted pin w e b)
    (le : k ≤ n) : ¬ nicActive (traceWith e sig b k) {} :=
  fun active => h.unusedAt le 0 ((h.historyAt hb le).active active 0)

theorem Fresh.cut (h : Fresh w e sig b n) (hb : Booted pin w e b) (le : k ≤ n) :
    Fresh w e sig b k :=
  ⟨h.historyAt hb le,h.unusedAt le,Classical.byContradiction fun on =>
    h.inactiveAt hb le (.inl on),fun j hj => h.pre j (Nat.le_trans hj le),
    fun j hj => h.checked j (Nat.lt_of_lt_of_le hj le)⟩

theorem Fresh.beforePosts (h : Fresh w e sig b n) (hb : Booted pin w e b) (le : k ≤ n) :
    RunIngress.BeforePosts e sig b k (traceWith e sig b k) := by
  induction k with
  | zero => exact ⟨.zero 0 b⟩
  | succ k ih =>
    have edge := (h.checked k le).success
    refine ⟨(ih (Nat.le_of_succ_le le)).path.snoc edge (RunIngress.absent edge ?_)⟩
    cases eq : (traceWith e sig b (k+1)).nic.dev.rx with
    | none => rfl
    | some queue =>
      exfalso
      apply h.inactiveAt hb le
      exact .inr (.inr (.inr (.inr (.inr (by rw [eq]; rfl)))))

theorem Cursor.beforePosts (h : Cursor w e sig b n a) (hb : Booted pin w e b) :
    RunIngress.BeforePosts e sig b n a := by
  rw [← h.state]
  exact h.fresh.beforePosts hb (Nat.le_refl _)

end Kernel.Proofs.Direct.RunMac
