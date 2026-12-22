import Harness.Proofs.Guarantees.ClosureToolsReplay
import Harness.Proofs.Guarantees.FileHistory
import Harness.Proofs.Guarantees.ClosureFilesComplete
import Harness.Proofs.ProcessDisclosurePeers
import Harness.Proofs.ProcessFilePoolBridge
import Harness.Proofs.ProcessFileBytesComplete
import Kernel.Proofs.ProcessFilesAtCuts
import Kernel.Proofs.ProcessFilePoolComplete
import Kernel.Proofs.ProcessFileRegularUsers

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.Headline
open JobChannel.HTTPS.Agent
open Harness.Spec.Runtime Harness.Spec.Headline
open Kernel.Spec.Guarantees Kernel.Proofs.Direct
open Harness.Proofs.ProcessWorkspace Harness.Proofs.ProcessToolFiles

theorem toolFilesFromOccupancy (occ : ProcessFiles.Regular.AtUser ProcessFiles.Regular.Occupied) :
    FileEvidenceAtCuts ∧ OpenHistoryAtCuts ∧ ByteHistoryAtCuts := by
  have images : ProcessSwitch.ImageCuts := closeLaunchAtBoot.1
  have tables : ProcessFiles.Regular.UserTables := ProcessFiles.Regular.tablesOfOccupied occ
  exact ⟨fileEvidenceAtCuts (FileHistory.atCutsOfTables images tables) ProcessFiles.outsideUpdates,
    openHistoryAtCuts (ProcessFilePool.openWithOccupied occ),
    byteHistoryOfTables images tables⟩

theorem toolsFromView {forms : ProcessTools.Forms}
    (view : AfterStart ToolsView)
    (sim : ProcessSlotTransport.SlotTransportFor forms) (sites : ProcessTools.SiteForms forms)
    (occ : ProcessFiles.Regular.AtUser ProcessFiles.Regular.Occupied) :
    ProcessTools.CommandCuts ∧ ProcessWorkspace.AtCuts := by
  obtain ⟨file,kept,bytes⟩ := toolFilesFromOccupancy occ
  exact (closeCommandsAndWorkspaceFromReplay view sim sites file kept bytes
    ProcessDisclosure.Capture.firstWorkerAtBoot ProcessDisclosure.Capture.peersAtBoot).1

end Harness.Proofs.Headline
