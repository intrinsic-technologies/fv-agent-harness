import Harness.Proofs.Guarantees.ClosureResults
import Harness.Proofs.Guarantees.ProcessResultsCommands
import Harness.Proofs.ProcessResultsInvalid
import Harness.Proofs.Guarantees.FileHistorySpec
import Harness.Proofs.ProcessFilePoolSpec
import Harness.Proofs.ProcessResultsPhysical
import Harness.Proofs.ProcessWorkspacePrefix
import Harness.Proofs.ProcessWorkOpenInduction
import Harness.Proofs.ProcessWorkPaths
import Harness.Proofs.ProcessWorkVisitsPrefix
import Harness.Proofs.ProcessWorkVisitsResume

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.Headline
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles
open Harness.Proofs.ProcessDisclosure
open JobChannel.HTTPS.Agent
open Kernel.Spec.Guarantees
open Harness.Spec.Runtime

theorem closeResultsFromVisits {forms : ProcessTools.Forms}
    (pipes : Kernel.Proofs.Direct.ProcessPipeCall.Pipes)
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (fresh : Kernel.Proofs.Direct.ProcessLaunch.FreshVisits)
    (setupReady : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (mkdirHandler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (file : FileEvidenceAtCuts) (kept : OpenHistoryAtCuts)
    (steps : AfterStart ScratchSteps)
    (capture : Capture.PhysicalCapture) (prefixReads : Capture.AtCuts Capture.PrefixReads)
    (priorCalls : ForPrefix fun r k n =>
      ScratchIsolated r k n → ProcessTools.Main.Channels r k (k+n))
    (ordinary : ForPrefix OpenNotRun) (direct : ForPrefix Direct)
    (released : ForPrefix PipeClosed)
    (workspace : ProcessWorkspace.AtCuts) : ProcessDisclosure.Results := by
  have create : Capture.AtCuts Capture.Allocate :=
    fun r ed run t cov => (capture r ed run t cov).create
  have commands := resultCommands file workspace capture prefixReads
  have history : AfterStart fun r k n => ProcessView.Files.History large r.state k (k+n) :=
    fun r ed run k n first cov => (file r ed run _ cov).history k n first rfl
  have parent : ForPrefix fun r k n =>
      ScratchIsolated r k n → ProcessTools.ParentClasses r k n := by
    intro r ed run k n first cov prev two safe j lo hi call
    exact (priorCalls r ed run k n first cov prev two safe j lo hi call).1
  have closed : ForPrefix fun r k n => ScratchIsolated r k n → ScratchClose r k n := by
    intro r ed run k n first cov prev two safe j _ hi _ _ _ h lo lt call
    exact (priorCalls r ed run k n first cov prev two safe h lo (Nat.lt_trans lt hi) call).2
  have isolated := scratchForPrefix pinned history (fun r _ _ k n => kept r k n)
    steps create parent closed
  have vacancy : AfterStart AllocationVacancy := by
    refine allocations history ordinary ?_ direct released ?_
    · intro r ed run k n first cov prev two j lo hi call num
      have safe := isolated r ed run k n first cov prev two
      exact (parent r ed run k n first cov prev two safe j lo hi call).running (by rw [num]; decide)
    · intro r ed run k n first cov prev two opens freed
      have safe := isolated r ed run k n first cov prev two
      have calls := scratchCalls pinned cov first (parent r ed run k n first cov prev two safe)
        (closed r ed run k n first cov prev two safe)
      exact allocationVacancy pinned cov first (steps r ed run k n first cov) calls opens freed
  have paths : AfterStart Paths := by
    intro r ed run k n first cov
    exact pathsAtCalls cov first (fun m le =>
      (file r ed run _ cov).updates k m first (Nat.add_le_add_left le k))
  refine closeResults pipes ?_
  intro r ed run k n first cov target lo hi call endpoint op pub
  have prev := vacancy r ed run k (n-1) first (cov.mono (by omega))
  have two := openTwo_of_earlier cov prev
  have safe := isolated r ed run k n first cov prev two
  have inputs := commandInputs file kept paths r ed run k n first cov prev two
  have pv := view r ed run k n first cov
  obtain ⟨who,hist,_⟩ := pv.pipes
  have visits : ProcessResults.Visits r k n target who :=
    ⟨pinned,cov,⟨lo,hi,call,endpoint,op⟩,hist,pv,ProcessTools.follows_pinned pinned cov pv sim sites,
      parentReturns pinned cov pv,safe⟩
  exact ProcessResults.physicalOffer run first visits pub fresh setupReady mkdirHandler
    inputs.history two inputs.kept (priorCalls r ed run k n first cov prev two safe)
    ProcessResults.invalidText
    (commands r ed run k n first cov inputs (vacancy r ed run k n first cov))

end Harness.Proofs.Headline
