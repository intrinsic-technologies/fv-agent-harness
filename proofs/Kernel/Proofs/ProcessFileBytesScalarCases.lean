import Kernel.Proofs.ProcessFileBytesScalarRow
import Kernel.Proofs.ProcessFileBytesOtherWrite
import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessOutWriteNoFilePhysical
import Kernel.Proofs.ProcessOutVectorNoFileProof

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView.Files (File)
open ProcessFiles.WriteLeaf (BlockAtCall)
open ProcessOutside (noFilePlan vectorNoFilePlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

theorem scalarRow (blocks : ∀ w e sig b, BlockAtCall w e sig b)
    (history : UserScans) (schedule : ScanBound) : WriteRow 1 := by
  intro w e sig b j i n ip l ent call num cov adj
  by_cases selected : ∃ o u, File (traceWith e sig b j) i
      (traceWith e sig b j).cpu.GPR[7].toNat o u
  · obtain ⟨o,u,held⟩ := selected
    exact scalarFile (blocks w e sig b) ProcessFilePool.wideAnswer
      (resumeAnswer history schedule) ent call held num cov adj
  exact otherWrite ProcessFilePool.wideAnswer history schedule noFilePlan
    (vectorNoFilePlan noFilePlan) ent call (.inl num) selected cov adj

end Kernel.Proofs.Direct.ProcessFileBytes
