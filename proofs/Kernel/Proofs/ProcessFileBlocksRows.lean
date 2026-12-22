import Kernel.Proofs.ProcessFileBlocksDescriptor
import Kernel.Proofs.ProcessFileBlocksOpen
import Kernel.Proofs.ProcessFileRegularReadRetry
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessFileRegularPark
import Kernel.Proofs.ProcessFileRegularClose
import Kernel.Proofs.ProcessFileRegularSeek
import Kernel.Proofs.ProcessFileRegularDup
import Kernel.Proofs.ProcessFilesOpenEffectRow
import Kernel.Proofs.ProcessFileStatPreserved
import Kernel.Proofs.ProcessFilesChmodRow
import Kernel.Proofs.ProcessFilesChmodBlocks
import Kernel.Proofs.ProcessFilesListAt
import Kernel.Proofs.ProcessFilesMkdirPreserve
import Kernel.Proofs.ProcessFilesRemoveBlocks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem CheckedBlocks.retryRead : Regular.RetryRow CheckedBlocks 0 :=
  Regular.readRetry (P := CheckedBlocks) (fun _ change old => old.frame change.keep)
    (fun fr old => old.read fr)

theorem CheckedBlocks.listAt : Regular.AtResult CheckedBlocks ListAt := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.frame (stop.2.2.2.1.tables.mono fun _ hp => .inl hp)

def FileRows : Prop :=
  Regular.CallRow CheckedBlocks (fun n => n ∈ [0,4,5,6,8,10,11,12,14,15,28])

theorem fileRows (plan : ProcessPath.Plan) (answer : Regular.AfterAnswer CheckedBlocks)
    (park : Regular.AfterPark CheckedBlocks)
    (listRow : Regular.DenialRow CheckedBlocks → Regular.ScalarRow CheckedBlocks →
      Regular.AtResult CheckedBlocks ListAt → Regular.CallRow CheckedBlocks (fun n => n = 11))
    (rename : Regular.DenialRow CheckedBlocks → Regular.ScalarRow CheckedBlocks →
      Regular.CallRow CheckedBlocks (fun n => n = 15)) : FileRows := by
  have frame : Regular.ReplyFrame CheckedBlocks := CheckedBlocks.replyFrame
  have deny : Regular.DenialRow CheckedBlocks := Regular.denied frame answer
  have scalar : Regular.ScalarRow CheckedBlocks := Regular.scalar frame answer
  have block : Regular.BlockedRow CheckedBlocks := Regular.blocked CheckedBlocks.wakeFrame park
  intro w e sig b j i n ip l ent call num cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  rcases num with nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr
  · exact Regular.readRow scalar block
      (Regular.readMetadata (P := CheckedBlocks) (fun fr before => before.frame fr))
      ent call nr cov next old
  · exact Regular.openRow plan deny frame answer CheckedBlocks.openAt ent call nr cov next old
  · exact Regular.closeRow frame answer CheckedBlocks.closeAt ent call nr cov next old
  · exact Regular.seekRow frame answer CheckedBlocks.seek ent call nr cov next old
  · exact Regular.statRow deny scalar Regular.statBlocks ent call nr cov next old
  · exact Regular.chmodRowOf deny scalar Regular.chmodBlocks ent call nr cov next old
  · exact listRow deny scalar CheckedBlocks.listAt ent call nr cov next old
  · exact Regular.mkdirRow deny scalar (CheckedBlocks.mkdir Regular.mkdirPreserved)
      ent call nr cov next old
  · exact Regular.removeRow plan deny scalar removeBlocks ent call nr cov next old
  · exact rename deny scalar ent call nr cov next old
  · exact Regular.dupRow frame answer CheckedBlocks.dupAt ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
