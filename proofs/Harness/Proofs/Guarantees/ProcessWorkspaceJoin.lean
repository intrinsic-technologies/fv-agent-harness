import Harness.Proofs.Guarantees.ClosureToolsPrefixes
import Harness.Proofs.Guarantees.ProcessWorkspaceLeaves
import Harness.Proofs.ProcessWorkOpenProof
import Harness.Proofs.ProcessWorkVisits
import Harness.Proofs.ProcessWorkPaths

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent
open Harness.Spec.Headline Harness.Spec.Runtime Harness.Proofs.ProcessToolFiles
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Harness.Proofs.ProcessSlotTransport (SlotTransportFor)

theorem workspaceAtCuts {forms : ProcessTools.Forms}
    (view : AfterStart ToolsView)
    (sim : SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (file : Headline.FileEvidenceAtCuts) (kept : OpenHistoryAtCuts) (bytes : ByteHistoryAtCuts)
    (excluded : Kernel.Proofs.Direct.ServiceNoFile.AtUser)
    (resume : OpenSupport.DescriptorResume)
    (frame : OpenSupport.ToolsFrame)
    (close : OpenSupport.CloseApplied)
    (failed : OpenSupport.FailedPipe)
    (parent : ForPrefix ProcessTools.ParentClasses) (closed : ForPrefix ScratchClose)
    (ordinary : ForPrefix OpenNotRun) (entries : ForPrefix Entries)
    (startup : ForPrefix Startup) (rejected : ForPrefix Rejected)
    (str : ProcessResults.Overflow.GuardedAppendString)
    (ch : ProcessResults.Overflow.GuardedAppendChar)
    (tail : ProcessResults.Overflow.GuardedTailString)
    (signed : ProcessResults.Decimal.GuardedSigned)
    (unsigned : ProcessResults.Decimal.GuardedUnsigned)
    (children : ForPrefix ProcessWorkRun.ChildCalls)
    (released : ForPrefix PipeClosed)
    (run : AfterStart fun r k n =>
      CompilerPath r k n → AllocationVacancy r k n → OpenTwo r k n → ProcessWorkRun.Run r k n)
    (plan : ForPrefix fun r k n => ∃ P : Nat → Prop, ProcessTools.VisitPlan r k n P) :
    ProcessTools.CommandCuts ∧ AtCuts := by
  have paths : AfterStart Paths := by
    intro r ed pin k n first cov
    exact pathsAtCalls cov first (fun m le =>
      (file r ed pin _ cov).updates k m first (Nat.add_le_add_left le k))
  have visits := directForPrefix Headline.pinned view sim sites children entries
  have commands := directLeaves (commandInputs file kept paths) visits startup rejected
    str ch tail signed unsigned
  have physical := physicalPrefix Headline.pinned
    (fun r ed pin k n first cov => (file r ed pin _ cov).history k n first rfl)
    resume frame close failed parent closed
  refine Headline.closeCommandsAndWorkspaceFromPrefixes file kept bytes (@excluded) ordinary parent
    commands released physical ?_ plan
  intro r ed pin k n first cov
  exact run r ed pin k n first cov (compilerPathAtCalls cov first (fun m le =>
    (file r ed pin _ cov).updates k m first (Nat.add_le_add_left le k)))

end Harness.Proofs.ProcessWorkspace
