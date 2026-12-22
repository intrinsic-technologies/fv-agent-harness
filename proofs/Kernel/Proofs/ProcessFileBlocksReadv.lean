import Kernel.Proofs.ProcessFileBlocksRows
import Kernel.Proofs.ProcessFileRegularReadvTop
import Kernel.Proofs.ProcessFileRegularReadvRow
import Kernel.Proofs.ProcessFilesListRow
import Kernel.Proofs.ProcessFilesRenameBlocks
import Kernel.Proofs.ProcessFilesRenameRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem CheckedBlocks.retryReadv : Regular.RetryRow CheckedBlocks 2 :=
  Regular.readvRetry (P := CheckedBlocks) Regular.readvMotion
    (fun _ change old => old.frame change.keep)

theorem CheckedBlocks.readv (answer : Regular.AfterAnswer CheckedBlocks)
    (park : Regular.AfterPark CheckedBlocks) : Regular.CallRow CheckedBlocks (fun n => n = 2) :=
  Regular.readvRow (P := CheckedBlocks) Regular.readvMotion
    (fun _ change old => old.frame change.keep)
    CheckedBlocks.replyFrame (Regular.scalar CheckedBlocks.replyFrame answer)
    (Regular.blocked CheckedBlocks.wakeFrame park)

theorem CheckedBlocks.files (plan : ProcessPath.Plan) (answer : Regular.AfterAnswer CheckedBlocks)
    (park : Regular.AfterPark CheckedBlocks)
    (listRow : Regular.DenialRow CheckedBlocks → Regular.ScalarRow CheckedBlocks →
      Regular.AtResult CheckedBlocks ListAt → Regular.CallRow CheckedBlocks (fun n => n = 11)) :
    FileRows :=
  fileRows plan answer park listRow (fun deny scalar => renameRow plan deny scalar renameBlocks)

theorem CheckedBlocks.fileHandlers (plan : ProcessPath.Plan) (answer : Regular.AfterAnswer CheckedBlocks)
    (park : Regular.AfterPark CheckedBlocks) : FileRows :=
  CheckedBlocks.files plan answer park (Regular.listRow (P := CheckedBlocks))

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
