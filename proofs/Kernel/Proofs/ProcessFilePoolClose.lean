import Kernel.Proofs.ProcessFilePoolCloseSpec
import Kernel.Proofs.ProcessFilePoolRelease

namespace Kernel.Proofs.Direct.ProcessFilePool

open Kernel.Spec.Guarantees
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {s : TraceStates} {i j k : Nat}

theorem Descriptions.extend (pre : Descriptions s i j) (post : Keeps s j k)
    (ij : i ≤ j) : Descriptions s i k := by
  intro fd o u held l lo hi
  rcases Nat.le_total l j with early | late
  · exact pre held l lo early
  exact (post (pre held j ij (Nat.le_refl j)) l late hi).1

theorem Generations.finish (gen : Generations s i j) (post : Keeps s j k)
    (ij : i ≤ j) (jk : j ≤ k) (desc : Descriptions s i k)
    (occ : Occupied (s k)) : Keeps s i k := by
  intro fd o u held
  have endFile := desc held k (Nat.le_trans ij jk) (Nat.le_refl k)
  have tail := post (desc held j ij jk)
  have active := (occ endFile).prior (tail k jk (Nat.le_refl k)).2
  have start : Holds s i j fd o u :=
    fun l lo hi => ⟨desc held l lo (Nat.le_trans hi jk),gen u active l lo hi⟩
  exact start.trans tail ij

variable [Kernel.Proofs.NetworkConfig]

theorem releaseRow (desc : DescriptorRow Releases) (gen : GenerationRow)
    (occupancy : OccupiedAtUser) (schedule : AnswerSchedule) : Row Releases := by
  unfold Row
  dsimp only
  intro w e sig b j v n ip t ent call num cov part keep fd o u held
  have peer : v ≠ 1 := by
    intro own
    apply keep own
    rcases num with close | dup
    · rw [close]
      decide
    · rw [dup]
      decide
  obtain ⟨l,d,jl,lt,atL,stopL,files⟩ := desc ent call num peer part.order part.user
  have restL : Keeps (traceWith e sig b) l t := schedule ent stopL atL cov jl lt
    (fun r lo hi => part.quiet r (Nat.lt_of_lt_of_le jl lo) hi) part.user
    (fun r lo hi => part.live r (Nat.le_trans (Nat.le_of_lt jl) lo) hi)
  have kept : Descriptions (traceWith e sig b) (j+1) t := files.extend restL jl
  obtain ⟨m,x,jm,mt,atM,stopM,nodes⟩ := gen ent call num part.order part.user
  have restM : Keeps (traceWith e sig b) m t := schedule ent stopM atM cov jm mt
    (fun r lo hi => part.quiet r (Nat.lt_of_lt_of_le jm lo) hi) part.user
    (fun r lo hi => part.live r (Nat.le_trans (Nat.le_of_lt jm) lo) hi)
  exact nodes.finish restM jm mt kept (occupancy ent.here.boot cov part.user) held

end Kernel.Proofs.Direct.ProcessFilePool
