import Kernel.Proofs.PrefixPlan
import Kernel.Proofs.ResumeRoundTrip

namespace Kernel.Proofs.Direct.RunNmi
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {start a b c : PlatformState} {i k n : Nat} {o : StepObs}
variable {P : Check} {Z : Resume.Post} {I : Invariant}

structure During (e : PlatformEnv) (sig : SignalSchedule) (start : PlatformState)
    (i : Nat) (a : PlatformState) (n : Nat) (Z : Resume.Post) (k : Nat) : Prop where
  entry : traceWith e sig start i = a
  le : i ≤ k
  unfinished : ∀ j, i+n ≤ j → j ≤ k → ¬ Z j (traceWith e sig start j)

theorem During.initial (atA : traceWith e sig start i = a) (pos : 0 < n) :
    During e sig start i a n Z i :=
  ⟨atA,Nat.le_refl _,fun _ lo hi => by omega⟩

theorem During.next (cur : During e sig start i a n Z k) :
    During e sig start i a n Z (k+1) ∨
      (i+n ≤ k+1 ∧ Z (k+1) (traceWith e sig start (k+1))) := by
  by_cases out : i+n ≤ k+1 ∧ Z (k+1) (traceWith e sig start (k+1))
  · exact .inr out
  refine .inl ⟨cur.entry,Nat.le_succ_of_le cur.le,?_⟩
  intro j lo hi done
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact cur.unfinished j lo (Nat.le_of_lt_succ lt) done
  · exact out ⟨lo,done⟩

variable [Kernel.Proofs.NetworkConfig]

theorem During.checked (cur : During e sig start i a n Z k)
    (plan : Resume.PlanCost e sig P n i a Z)
    (here : Resume.Boundary I w e sig start k b) (edge : Edge e sig k b c o) :
    P k b c o := by
  have path := plan.history.toPrefix.traceThrough cur.entry (here.covered.mono cur.le)
    (Nat.le_succ_of_le cur.le)
    (fun j _ hi _ post => cur.unfinished j post.2.1 (Nat.le_of_lt_succ hi) post.2.2)
  have check := (path.2.2 k cur.le (Nat.lt_succ_self _)).2
  obtain ⟨_,atC,obs⟩ := edge.actual here.atIndex here.covered
  rw [here.atIndex,atC,obs] at check
  exact check

end Kernel.Proofs.Direct.RunNmi
