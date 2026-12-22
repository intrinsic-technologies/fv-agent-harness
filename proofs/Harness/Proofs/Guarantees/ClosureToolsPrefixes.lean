import Harness.Proofs.Guarantees.ClosureTools
import Harness.Proofs.Guarantees.ClosureWorkspace
import Harness.Proofs.ProcessToolsParent
import Harness.Proofs.ProcessWorkspacePrefix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent
open Harness.Proofs.ProcessToolFiles Harness.Proofs.ProcessWorkspace

theorem commandPlansOfPrefixes
    (file : FileEvidenceAtCuts)
    (ordinary : ForPrefix OpenNotRun) (pipes : ForPrefix PipeRun)
    (direct : ForPrefix ProcessWorkspace.Direct) (released : ForPrefix PipeClosed)
    (physical : ForPrefix fun r k n =>
      OpenClosed r k n → PipeClosed r k n → AllocationVacancy r k n)
    (plan : ForPrefix fun r k n => ∃ P : Nat → Prop, ProcessTools.VisitPlan r k n P) :
    ProcessTools.CommandPlans := by
  have vacant := ProcessWorkspace.allocations
    (fun r ed pin k n first cov => (file r ed pin _ cov).history k n first rfl)
    ordinary pipes direct released physical
  exact ProcessWorkspace.prefix_complete vacant plan

theorem closeCommandsAndWorkspaceFromPrefixes
    (file : FileEvidenceAtCuts) (kept : OpenHistoryAtCuts) (bytes : ByteHistoryAtCuts)
    (excluded : Kernel.Proofs.Direct.ServiceNoFile.AtUser)
    (ordinary : ForPrefix OpenNotRun) (parent : ForPrefix ProcessTools.ParentClasses)
    (direct : ForPrefix ProcessWorkspace.Direct) (released : ForPrefix PipeClosed)
    (physical : ForPrefix fun r k n =>
      OpenClosed r k n → PipeClosed r k n → AllocationVacancy r k n)
    (run : AfterStart fun r k n =>
      AllocationVacancy r k n → OpenTwo r k n → ProcessWorkRun.Run r k n)
    (plan : ForPrefix fun r k n => ∃ P : Nat → Prop, ProcessTools.VisitPlan r k n P) :
    ProcessTools.CommandCuts ∧ ProcessWorkspace.AtCuts := by
  have pipes : ForPrefix PipeRun := by
    intro r ed pin k n first cov prior two j lo hi call number
    have kind := parent r ed pin k n first cov prior two j lo hi call
    exact kind.running (by rw [number]; decide)
  have net : ForPrefix ParentNetwork := by
    intro r ed pin k n first cov prior two j lo hi call
    exact (parent r ed pin k n first cov prior two j lo hi call).noNetwork
  exact ⟨closeCommandAcceptance (commandPlansOfPrefixes file ordinary pipes direct released physical plan),
    closeWorkspaceEffects file kept bytes (@excluded) ordinary pipes net direct released physical run⟩

end Harness.Proofs.Headline
