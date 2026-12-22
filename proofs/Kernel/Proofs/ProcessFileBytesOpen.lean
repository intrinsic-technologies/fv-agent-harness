import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessOutOpenBytesSpec

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true

theorem openRow (dispatch : Dispatch) (deny : DenyWithPeers) (answer : ProcessFilePool.WideAnswer)
    (schedule : ResumeAnswer) (body : ProcessOutside.OpenVisit.Permitted) :
    NonWriteRow (fun n => n = 4) := by
  intro w e sig b i v n ip j ent call eq cov adj
  by_cases cap : ProcessRun.field (traceWith e sig b i) v ProcessRun.lm.procFsCapOff = 0
  · exact filePlan schedule ent cov adj (deny ent call (by rw [eq]; unfold ProcessFiles.CheckedNumber; decide) cap)
  apply fromArrival ent cov adj (dispatch ent call eq (by decide)) (fun hit => hit.1)
    (fun hit => tickRegion hit)
  intro l h _ arrived lo hi atL kept
  obtain ⟨cost,pos,one⟩ := body ent call eq arrived cap
  apply fromBody answer schedule ent call cov adj lo hi atL kept one pos (fun step => step)
  rintro t c ⟨rp,nb,frames⟩ _
  refine ⟨rp,nb,?_⟩
  intro state u live
  rw [state] at live
  exact ((frames u live).traced atL (cov.mono hi)).2.2

end Kernel.Proofs.Direct.ProcessFileBytes
