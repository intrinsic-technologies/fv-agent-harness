import Harness.Proofs.ProcessFileBytesRows
import Kernel.Proofs.ProcessFileBytesNonWrite
import Kernel.Proofs.ProcessFileBytesBindings
import Kernel.Proofs.ProcessFileBytesVectorRow
import Kernel.Proofs.ProcessFileBlocksFinish
import Kernel.Proofs.ProcessFileRegularFrame

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.ProcessFileBytes
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

theorem byteHistoryOfTables (cuts : ProcessSwitch.ImageCuts)
    (tables : ProcessFiles.Regular.UserTables) : ByteHistoryAtCuts := by
  have files : ∀ w e sig b, ProcessFiles.FileAtCall w e sig b := by
    intro w e sig b i j o u boot cov call held
    exact tables.files boot cov call held
  have blocks : ∀ w e sig b, ProcessFiles.WriteLeaf.BlockAtCall w e sig b := by
    intro w e sig b i j boot cov call
    exact ProcessFiles.WriteLeaf.blocksAtCalls boot cov call
  have history : UserScans := by
    intro w e sig b d boot cov user i blocked
    exact scans cuts boot cov user i blocked
  exact byteHistoryOfRows files blocks history schedule
    (otherRows history schedule) (vectorRow blocks history schedule) (faults history schedule)

end Harness.Proofs.ProcessToolFiles
