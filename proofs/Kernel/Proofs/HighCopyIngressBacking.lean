import Kernel.Proofs.Checked.FirstUser

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}

theorem firstUserUpTo (s : TraceStates) :
    ∀ n, (∃ t, t ≤ n ∧ (s t).cpu.CPL = 3) → ∃ d, d ≤ n ∧ Kernel.Proofs.Checked.FirstUser s d := by
  intro n
  induction n with
  | zero =>
    rintro ⟨t,le,user⟩
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨0,Nat.le_refl _,user,fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rintro ⟨t,le,user⟩
    by_cases earlier : ∃ t, t ≤ n ∧ (s t).cpu.CPL = 3
    · obtain ⟨d,hd,first⟩ := ih earlier
      exact ⟨d,Nat.le_succ_of_le hd,first⟩
    · have eq : t = n+1 := by
        apply Nat.le_antisymm le
        apply Nat.not_lt.mp
        intro lt
        exact earlier ⟨t,Nat.le_of_lt_succ lt,user⟩
      subst t
      refine ⟨n+1,Nat.le_refl _,user,fun j lt ring => earlier ⟨j,Nat.le_of_lt_succ lt,ring⟩⟩

end Kernel.Proofs.Direct.RunIngress
