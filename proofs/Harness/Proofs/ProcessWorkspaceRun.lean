import Harness.Proofs.ProcessWorkspaceRanks
import Harness.Proofs.ProcessWorkspacePrefixSpec
import Harness.Proofs.ProcessWorkRunClosed
import Harness.Proofs.ProcessWorkRunStream
import Harness.Proofs.ProcessWorkRunRows

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent Harness.Spec.Headline Harness.Spec.Runtime
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PartialPump PartialWait)
open ProcessTools (RunProof)
open ProcessWorkRun (Observed)

theorem openNotRun {r : KernelRun} {k n : Nat}
    (proof : RunProof Observed r k n) : OpenNotRun r k n := by
  intro h lo hi call code i f a ranked seen parsed tool
  have file : ToolIO.FileNumber (r.state h) 1 := by
    left
    change 4 ≤ nr r.state h ∧ nr r.state h ≤ 17 ∧ nr r.state h ≠ 5
    rw [code]
    decide
  obtain ⟨_,_,_,record⟩ := ProcessTools.RunProof.atRank
    proof lo hi call file ranked seen parsed tool
  exact (by decide : (4 : Nat) ≠ 22) (code.symm.trans (record.facts.file file))

theorem runInputs {forms : ProcessTools.Forms} (kernel : Kernel)
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (history : AfterStart fun r k n => Files.History large r.state k (k+n))
    (parent : ForPrefix ProcessTools.ParentClasses)
    (recorded : ForPrefix (RunProof Observed))
    (allocate : Capture.AtCuts Capture.Allocate)
    (retained : Capture.AtCuts Capture.PendingRetention)
    (drain : Capture.AtCuts PartialPump) (wait : Capture.AtCuts PartialWait)
    (order : Kernel.Proofs.Direct.ChildStatus.WaitOrder)
    (origins : Capture.AtCuts Capture.ToolOrigins) :
    ForPrefix OpenNotRun ∧ ForPrefix ProcessWorkRun.ChildCalls ∧ ForPrefix PipeClosed ∧
    (AfterStart fun r k n => AllocationVacancy r k n → OpenTwo r k n →
      ProcessWorkRun.Children r k n → ProcessWorkRun.Run r k n) := by
  refine ⟨?_, ProcessWorkRun.childCallsForPrefix kernel view sim sites history
    retained drain wait order recorded origins,
    ProcessWorkRun.closedForPrefix kernel view sim sites history allocate retained drain recorded,
    ?_⟩
  · intro r ed pin k n first cov prior two
    exact openNotRun (recorded r ed pin k n first cov prior two)
  · intro r ed pin k n first cov vacant two child
    have prior : AllocationVacancy r k (n-1) := by
      intro j lo hi
      exact vacant j lo (by omega)
    have main := ProcessWorkRun.parentCalls
      (parent r ed pin k n first cov prior two) (recorded r ed pin k n first cov prior two)
    exact ProcessWorkRun.run (history r ed pin k n first cov) main child

end Harness.Proofs.ProcessWorkspace
