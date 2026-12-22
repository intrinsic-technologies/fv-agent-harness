import Kernel.Proofs.ProcessFileBlocksCalls
import Kernel.Proofs.ProcessFileBlocksReplies
import Kernel.Proofs.ProcessFileRegularScan
import Kernel.Proofs.FileExecRows

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem CheckedBlocks.scanFrame : Regular.ScanFrame CheckedBlocks := by
  intro m n fr old
  exact old.ofAgree (Regular.scanAgreement fr)

variable [Kernel.Proofs.NetworkConfig]

theorem CheckedBlocks.execUnmodified : Regular.AtResult CheckedBlocks Exec.Unmodified := by
  intro w e sig b j i n ip t c _ _ ans old
  exact old.read ans.1

theorem CheckedBlocks.execCommit : Regular.AtResult CheckedBlocks Exec.CommitStop := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,_,_,kept⟩ := ans
  exact old.read kept.1

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
