import Kernel.Proofs.ProcessPipeCallEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Spec Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
set_option autoImplicit false
set_option maxRecDepth 8192

variable {s : TraceStates} {i : Slot} {k j t u r l stop : Nat} {p : Rings.Pipe}
  {wr : Bool} {xs : List UInt8}

theorem AttemptResult.ofCommit (out : AttemptResult s k i j u r l p wr)
    (lo : u ≤ t) (hi : t < r) (hit : Commit s k t p wr xs) :
    PipeResult (who s k) pin s k i j l p wr := by
  rcases out with result | ⟨_,_,none⟩
  · exact result
  exact (none t lo hi xs hit).elim

theorem AttemptResult.ofHistory (out : AttemptResult s k i j u r l p wr)
    (receipt : ∀ t < l, ∀ ys, Commit s k t p wr ys → who s k t = (i,j) →
      PipeResult (who s k) pin s k i j l p wr) :
    PipeResult (who s k) pin s k i j l p wr := by
  by_cases result : PipeResult (who s k) pin s k i j l p wr
  · exact result
  exact AttemptResult.finish out fun t lt ys hit owned => (result (receipt t lt ys hit owned)).elim

theorem pipesOfAttempts (hist : PipeHistory (who s k) pin s k stop)
    (returned : ∀ i j l p wr, k ≤ j → l ≤ stop → Call pin s i j → Next s i j l →
      nr s j = scalar wr → Endpoint s i j p wr → ∃ u r, AttemptResult s k i j u r l p wr)
    (receipt : ∀ t l p wr xs, t < l → l ≤ stop → Commit s k t p wr xs →
      let issue := who s k t
      nr s issue.2 = scalar wr → Next s issue.1 issue.2 l →
      PipeResult (who s k) pin s k issue.1 issue.2 l p wr) :
    ∃ f, PipeHistory f pin s k stop ∧
      ∀ i j l p wr, k ≤ j → l ≤ stop → Call pin s i j → Next s i j l →
      nr s j = scalar wr → Endpoint s i j p wr → PipeResult f pin s k i j l p wr := by
  refine ⟨who s k,hist,?_⟩
  intro i j l p wr lo hi call next number endpoint
  obtain ⟨u,r,res⟩ := returned i j l p wr lo hi call next number endpoint
  apply AttemptResult.ofHistory res
  intro t lt ys hit owned
  have result := receipt t l p wr ys lt hi hit
  rw [owned] at result
  exact result number next

end Kernel.Proofs.Direct.ProcessPipeCall
