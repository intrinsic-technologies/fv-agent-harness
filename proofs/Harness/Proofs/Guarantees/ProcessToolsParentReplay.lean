import Harness.Proofs.Guarantees.FileHistorySpec
import Harness.Proofs.ProcessFilePoolSpec
import Harness.Proofs.ProcessToolsMainLoop
import Harness.Proofs.ProcessWorkspacePrefixSpec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open Kernel.Spec.Guarantees
open Harness.Spec.Runtime
open Harness.Proofs.ProcessWorkspace (ForPrefix AfterStart ScratchClose Startup Rejected Entries)
open Harness.Proofs.ProcessWorkRun (ChildCalls)
open Harness.Proofs.ProcessToolFiles (OpenHistoryAtCuts outside_prefix)
open Harness.Proofs.Headline (FileEvidenceAtCuts)
open Harness.Proofs.ProcessSlotTransport (SlotTransportFor)

variable {P : RunCondition}

theorem replayForPrefix {forms : Forms} (kernel : Kernel)
    (view : AfterStart ToolsView)
    (sim : SlotTransportFor forms) (sites : SiteForms forms)
    (launch : ToolsLaunch)
    (start : Kernel.Proofs.Direct.ProcessSetup.ReadyAtFirstCall)
    (handler : Kernel.Proofs.Direct.ProcessSetup.FirstMkdir)
    (file : FileEvidenceAtCuts) (kept : OpenHistoryAtCuts)
    (prologue : ProcessResults.Prologue) (header : ProcessResults.GuardedHeader)
    (direct : ForPrefix fun r k n => ∀ tool, tool ≠ .run → GuardedBody r k n tool)
    (run : ForPrefix (RunBody P)) : ForPrefix (Replay P) := by
  intro r ed pinned k n first cov prior two
  have pv := view r ed pinned k n first cov
  have ev := file r ed pinned (k+n) cov
  have updates := fun m (le : m ≤ n) => ev.updates k m first (Nat.add_le_add_left le k)
  have facts : InstallFacts r k n :=
    ⟨kernel,first,cov,ev.history k n first rfl,
      outside_prefix Kernel.Proofs.Direct.pin_eq_pinned cov first updates,
      kept r k n first cov,updates,two⟩
  exact replay launch pinned.2.1 start handler facts pv (follows_pinned kernel cov pv sim sites)
    prologue header (direct r ed pinned k n first cov prior two)
    (run r ed pinned k n first cov prior two)

theorem parentForPrefix (walk : ForPrefix (Replay P)) :
    (ForPrefix fun r k n => ∃ Q, VisitPlan r k n Q) ∧
    ForPrefix ParentClasses ∧ ForPrefix ScratchClose ∧ ForPrefix (RunProof P) ∧
    (ForPrefix fun r k n => Channels r k (k+n)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro r ed pin k n first cov prior two
    exact (walk r ed pin k n first cov prior two).plan
  · intro r ed pin k n first cov prior two
    exact (walk r ed pin k n first cov prior two).history.projections.1
  · intro r ed pin k n first cov prior two
    exact (walk r ed pin k n first cov prior two).history.projections.2.1
  · intro r ed pin k n first cov prior two
    exact (walk r ed pin k n first cov prior two).history.projections.2.2
  intro r ed pin k n first cov prior two
  exact (walk r ed pin k n first cov prior two).history.channels

theorem workspaceForPrefix (kernel : Kernel)
    (view : AfterStart ToolsView)
    (walk : ForPrefix (Replay P)) (children : ForPrefix ChildCalls) :
    ForPrefix Startup ∧ ForPrefix Rejected ∧ ForPrefix Entries := by
  have all : ForPrefix fun r k n => Startup r k n ∧ Rejected r k n ∧ Entries r k n := by
    intro r ed pin k n first cov prior two
    obtain ⟨_,hist,_⟩ := (view r ed pin k n first cov).pipes
    exact (walk r ed pin k n first cov prior two).workspace first (command_issues kernel cov hist)
      (children r ed pin k n first cov prior two)
  exact ⟨fun r ed pin k n f c p t => (all r ed pin k n f c p t).1,
    fun r ed pin k n f c p t => (all r ed pin k n f c p t).2.1,
    fun r ed pin k n f c p t => (all r ed pin k n f c p t).2.2⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
