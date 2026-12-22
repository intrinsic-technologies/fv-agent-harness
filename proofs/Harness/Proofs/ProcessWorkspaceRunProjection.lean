import Harness.Proofs.ProcessWorkspaceRun
import Harness.Proofs.ProcessWorkOpenParent
import Harness.Proofs.ProcessWorkPathsCompilerSpec
import Harness.Proofs.ProcessWorkRunFinish

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent
open Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Harness.Proofs.ProcessDisclosure
open ProcessResults.Run (PartialPump PartialWait)
open ProcessWorkRun (Observed)

theorem runProjection {forms : ProcessTools.Forms}
    (resolve : ProcessPath.Plan) (validate : ProcessFiles.Exec.Validate)
    (commit : ProcessFiles.Exec.Commit) (safe : ProcessFilePool.SafeReply)
    (choice : ProcessSwitch.ChoiceVisits) (kernel : Kernel)
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (history : AfterStart fun r k n => ProcessView.Files.History large r.state k (k+n))
    (parent : ForPrefix ProcessTools.ParentClasses) (closed : ForPrefix ScratchClose)
    (recorded : ForPrefix (ProcessTools.RunProof Observed))
    (allocate : Capture.AtCuts Capture.Allocate)
    (retained : Capture.AtCuts Capture.PendingRetention)
    (drain : Capture.AtCuts PartialPump) (wait : Capture.AtCuts PartialWait)
    (order : ChildStatus.WaitOrder) (origins : Capture.AtCuts Capture.ToolOrigins) :
    ForPrefix OpenNotRun ∧ ForPrefix ProcessWorkRun.ChildCalls ∧ ForPrefix PipeClosed ∧
    (AfterStart fun r k n => CompilerPath r k n → AllocationVacancy r k n →
      OpenTwo r k n → ProcessWorkRun.Run r k n) := by
  obtain ⟨ordinary,children,released,finish⟩ := runInputs kernel view sim sites history
    parent recorded allocate retained drain wait order origins
  refine ⟨ordinary,children,released,?_⟩
  intro r ed pin k n first cov paths vacant two
  have prior : AllocationVacancy r k (n-1) := by
    intro j lo hi
    exact vacant j lo (by omega)
  have calls := scratchCalls kernel cov first (parent r ed pin k n first cov prior two)
    (closed r ed pin k n first cov prior two)
  apply finish r ed pin k n first cov vacant two
  exact ProcessWorkRun.children resolve validate commit safe choice kernel cov
    (view r ed pin k n first cov) sim sites first (history r ed pin k n first cov)
    (ProcessWorkRun.fromCuts retained r ed pin k n first cov)
    (ProcessWorkRun.fromCuts drain r ed pin k n first cov)
    (ProcessWorkRun.fromCuts wait r ed pin k n first cov) order
    (recorded r ed pin k n first cov prior two)
    (ProcessWorkRun.fromCuts origins r ed pin k n first cov) calls vacant paths

end Harness.Proofs.ProcessWorkspace
