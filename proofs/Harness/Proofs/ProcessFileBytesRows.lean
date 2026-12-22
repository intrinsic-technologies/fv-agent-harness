import Harness.Proofs.ProcessFileBytesHistory
import Harness.Proofs.ProcessFileBytesLoop
import Kernel.Proofs.ProcessFileBytesPhysical
import Kernel.Proofs.ProcessFileBytesScalarCases
import Kernel.Proofs.ProcessFileSparseBridge
import Kernel.Proofs.ProcessPipeVectorFileResult
import Kernel.Proofs.ProcessFilesWriteLeafEffect

namespace Harness.Proofs.ProcessToolFiles
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Proofs.Direct.ProcessFiles (FileAtCall)
open Kernel.Proofs.Direct.ProcessFiles.WriteLeaf (BlockAtCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem vectorBytesOfBlocks (blocks : ∀ w e sig b, BlockAtCall w e sig b) : VectorBytesAtCuts :=
  vectorBytesAtCuts pin_eq_pinned
    (vectorPayload ProcessPipeVector.fileBridge ProcessPipeVector.payloadPlans
      ProcessFiles.WriteLeaf.spliceBody blocks)

theorem byteHistoryOfRows (files : ∀ w e sig b, FileAtCall w e sig b)
    (blocks : ∀ w e sig b, BlockAtCall w e sig b) (history : UserScans) (schedule : ScanBound)
    (other : NonWriteRow (fun n => n ∉ [1,3])) (vector : WriteRow 3) (faults : TrapRow) :
    ByteHistoryAtCuts :=
  byteHistoryAtCuts (framesAtCuts other (scalarRow blocks history schedule) vector faults)
    (fun w e sig b => ProcessFiles.WriteLeaf.effect (files w e sig b) (blocks w e sig b))
    (vectorBytesOfBlocks blocks)

end Harness.Proofs.ProcessToolFiles
