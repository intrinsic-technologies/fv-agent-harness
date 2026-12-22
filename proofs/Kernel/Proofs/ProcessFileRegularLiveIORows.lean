import Kernel.Proofs.ProcessFileRegularLiveIO
import Kernel.Proofs.ProcessFileRegularScheduler
import Kernel.Proofs.ProcessFileRegularPark
import Kernel.Proofs.ProcessFilesReadRow
import Kernel.Proofs.ProcessFilesWriteLeafDispatch
import Kernel.Proofs.ProcessFileRegularReadvRow
import Kernel.Proofs.ProcessFileRegularReadvTop
import Kernel.Proofs.ProcessFileSparseVector
import Kernel.Proofs.ProcessFileStatPreserved
import Kernel.Proofs.ProcessFilesChmodTables
import Kernel.Proofs.ProcessFilesChmodRow
import Kernel.Proofs.ProcessFilesListRow

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine
open SlotModel.FsRun.FamilyFiles (chmodUpdate)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem chmodUpdateParents {m : Ram} {i : Nat} (hi : i < 256) (arg : Addr) (old : Parents m) :
    Parents (chmodUpdate m i arg) := by
  have data := ChmodData.update (m := m) (arg := arg) hi
  refine old.same ?_ (fun u _ => data.id u) ?_ ?_
  · intro u
    unfold DirTag
    rw [chmodType m hi arg u]
  · exact fun u _ => chmodField m hi arg u 24 32 (by decide) (.inr (by decide))
  exact fun u _ => chmodField m hi arg u 28 32 (by decide) (.inr (by decide))

variable [Kernel.Proofs.NetworkConfig]

theorem chmodParents : AtResult Parents ChmodStop :=
  chmodPreserved (P := Parents) readParents chmodUpdateParents

private theorem listParents : AtResult Parents ListAt := by
  intro w e sig b j i n ip t c _ _ stop old
  exact old.metadata (stop.2.2.2.1.tables.mono fun _ hp => .inl hp)

theorem ioParents (run : Continuations Parents) :
    CallRow Parents (fun nr => nr ∈ [0,1,2,3,8,10,11]) := by
  have deny : DenialRow Parents := denied Parents.replyFrame run.answer
  have reply : ScalarRow Parents := scalar Parents.replyFrame run.answer
  have park : BlockedRow Parents := blocked Parents.wakeFrame run.park
  intro w e sig b j i n ip l ent call which cov next old
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with nr | nr | nr | nr | nr | nr | nr
  · exact readRow reply park (readMetadata (P := Parents) (fun fr h => h.metadata fr))
      ent call nr cov next old
  · exact WriteLeaf.callRow reply park (WriteLeaf.atResultOfMoved (P := Parents) Parents.moved)
      ent call nr cov next old
  · exact readvRow (P := Parents) readvMotion (fun _ change h => h.metadata change.keep)
      Parents.replyFrame reply park ent call nr cov next old
  · exact WriteLeaf.vectorCallRow Parents.replyFrame vectorMovesParents reply park
      ent call nr cov next old
  · exact statRow deny reply (statPreserved (P := Parents) Parents.metadata)
      ent call nr cov next old
  · exact chmodRowOf deny reply chmodParents ent call nr cov next old
  · exact listRow deny reply listParents ent call nr cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
