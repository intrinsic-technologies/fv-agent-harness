import Harness.Proofs.ProcessResultsWrite
import Harness.Proofs.ProcessResultsSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ProcessResults
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Attribution BytesAt Call PipeHistory nr)
open _root_.JobChannel.Harness Harness.Spec.Headline Harness.Spec.Runtime
open ResultIO (Observation reply Grounded AtHeader AfterHeader)

variable {r : KernelRun} {k n j i : Nat} {who : Attribution}
  {f : Frame} {o : ResultIO.Observation}

theorem header_grounded (atHeader : AtHeader r k j i f o)
    (after : AfterHeader r k n j i f) (written : Published r k n j)
    (buffer : BytesAt (r.state j) 1 (r.state j).cpu.GPR[6].toNat (reply f o).header) :
    Grounded r k n i f o := by
  obtain ⟨t,bound,xs,cm,src⟩ := written
  have op := atHeader.2.2.2.1
  have len := atHeader.2.2.2.2.2.1
  have one : nr r.state j = 1 := by rw [nr,op]; rfl
  have copy := (src.operation.resolve_right (by change nr r.state j ≠ 3; omega)).2
  have eq := copied_eq copy (xs := (reply f o).header) (by rw [len]; rfl) buffer
  exact ⟨j,t,src.order.2,bound,atHeader,src.waiting,(Pipes.written_transfer.mp cm.2).2.trans eq,after⟩

theorem results_of_writes (kernel : Kernel) (cov : r.Covered (k+n))
    (history : PipeHistory who large r.state k (k+n))
    (writes : ∀ j, k ≤ j → j < k+n → Call large r.state 1 j →
      ProcessView.Endpoint r.state 1 j resultPipe true → nr r.state j = 1 ∨ nr r.state j = 3 →
      Published r k n j → nr r.state j = 1 ∧
        ∃ rows f o before xs, Offer r k j reply (Grounded r k n) rows f o before xs) :
    ToolResults r k n :=
  series kernel cov history writes

theorem before_user (r : KernelRun) (k : Nat) : ToolResults r k 0 := by
  refine ⟨[],by simp,?_,?_,by simp⟩
  · intro i f o hit
    cases i <;> cases hit
  · exact ⟨[],rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults
