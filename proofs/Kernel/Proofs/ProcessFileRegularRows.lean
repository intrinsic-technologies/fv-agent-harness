import Kernel.Proofs.ProcessFileRegularRescan
import Kernel.Proofs.ProcessFileRegularLiveRow
import Kernel.Proofs.ProcessFileRegularSeek
import Kernel.Proofs.ProcessFileRegularDenial
import Kernel.Proofs.ProcessFileSparseTables
import Kernel.Proofs.ProcessOutVectorMoves
import Kernel.Proofs.ProcessFilesReadTables
import Kernel.Proofs.ProcessFilesReadRow
import Kernel.Proofs.ProcessFilesOpenEffectRow
import Kernel.Proofs.ProcessFilesOpenEffectTables
import Kernel.Proofs.ProcessRegularObjectOpen
import Kernel.Proofs.ProcessFilesSeekEffectTables
import Kernel.Proofs.ProcessFileStatDispatch
import Kernel.Proofs.ProcessFilesChmodTables
import Kernel.Proofs.ProcessFilesChmodRow
import Kernel.Proofs.ProcessFilesListRow
import Kernel.Proofs.ProcessFilesMkdirRow
import Kernel.Proofs.ProcessFilesMkdirTables
import Kernel.Proofs.ProcessFilesRemoveTables
import Kernel.Proofs.ProcessFilesRenameTables
import Kernel.Proofs.ProcessFilesRenameRow
import Kernel.Proofs.ProcessPathSemanticsPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem tableFileCalls (occ : AtUser Occupied) (run : Continuations LiveTables) :
    Handler (fun nr => nr ∈ [0,1,2,3,4,5,6,8,10,11,12,14,15,28]) := by
  have answer : AfterAnswer Tables := answerOfLive occ run.answer
  have park : AfterPark Tables := parkOfLive occ run.park
  have deny : DenialRow Tables := denied Tables.replyFrame answer
  have save : ScalarRow Tables := scalar Tables.replyFrame answer
  have block : BlockedRow Tables := blocked Tables.wakeFrame park
  have liveNo : DenialRow LiveTables := denied LiveTables.replyFrame run.answer
  have liveSave : ScalarRow LiveTables := scalar LiveTables.replyFrame run.answer
  have liveBlock : BlockedRow LiveTables := blocked LiveTables.wakeFrame run.park
  intro w e sig b j i n ip l ent call which cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr | nr
  · exact readRow save block readTables ent call nr cov next old
  · exact WriteLeaf.writeTables answer park ent call nr cov next old
  · exact handlerOfLive (select := fun nr => nr = 2) occ
      (readvRow (P := LiveTables) readvMotion LiveTables.read LiveTables.replyFrame
        liveSave liveBlock) ent call nr cov next old
  · exact WriteLeaf.writevTables ProcessOutside.liftRecords answer park ent call nr cov next old
  · exact handlerOfLive (select := fun nr => nr = 4) occ
      (openRow (P := LiveTables) ProcessPath.plan liveNo LiveTables.replyFrame run.answer
        (openLiveTables occ installSuccess)) ent call nr cov next old
  · exact closeHandler occ run.answer ent call nr cov next old
  · exact seekHandler answer seekTables ent call nr cov next old
  · exact statTableRow answer ent call nr cov next old
  · exact chmodRowOf deny save chmodTables ent call nr cov next old
  · exact listRow deny save listTables ent call nr cov next old
  · exact mkdirRow deny save (mkdirTables occ) ent call nr cov next old
  · exact handlerOfLive (select := fun nr => nr = 14) occ
      (removeLiveRow ProcessPath.plan liveNo liveSave) ent call nr cov next old
  · exact handlerOfLive (select := fun nr => nr = 15) occ
      (renameRow (P := LiveTables) ProcessPath.plan liveNo liveSave renameLiveTables)
      ent call nr cov next old
  · exact dupHandler occ run.answer ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular
