import Kernel.Proofs.ChildRowFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p : Fin 16} {start stop t j u : Nat}
  {a c x y : PlatformState} {o : StepObs} {src : Prop}

theorem RowsAt.frame (fr : ∀ p, Frame (Body p) (traceWith e sig b t).cpu.external
    (traceWith e sig b (t+1)).cpu.external) : RowsAt src e sig b t :=
  fun _ _ _ _ p _ => .inl (quietOfFrame (fr p))

theorem RowsAt.atUsed {l : Nat} (le : l ≤ t)
    (no : ∀ u, l ≤ u → u < t → (traceWith e sig b u).cpu.CPL ≠ 3)
    (rows : ∀ p, word (traceWith e sig b) p l 0 = 1 →
      Frame (Body p) (traceWith e sig b t).cpu.external
        (traceWith e sig b (t+1)).cpu.external) : RowsAt src e sig b t := by
  intro k before user kernel p live
  have bound : k ≤ l := by
    rcases Nat.lt_or_eq_of_le before with lt | rfl
    · exact Nat.le_of_not_lt fun bad => no k (Nat.le_of_lt bad) lt user
    · exact (kernel user).elim
  exact .inl (quietOfFrame (rows p (live l bound (by omega))))

theorem LocalRowEdge.prior {P : Check} (h : LocalRowEdge w e sig j x t a c o)
    (pre : Span e sig P u y j x) : LocalRowEdge w e sig u y t a c o := by
  intro b actual cov
  obtain ⟨covered,here,_⟩ := pre.traced actual cov
  exact h b here covered

theorem LocalRowEdge.frame (fr : ∀ p, Frame (Body p) a.cpu.external c.cpu.external) :
    LocalRowEdge w e sig j x t a c o := by
  rintro b _ _ rfl rfl p
  exact .inl (quietOfFrame (fr p))

end Kernel.Proofs.Direct.ChildRow
