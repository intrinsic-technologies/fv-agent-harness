import Kernel.Proofs.ProcessFilePoolLow
import Kernel.Proofs.ProcessFilePoolPaths
import Kernel.Proofs.ProcessFilePoolProcesses
import Kernel.Proofs.ProcessFilePoolHigh
import Kernel.Proofs.ProcessFilePoolRows
import Kernel.Proofs.ProcessFilePoolIntervals
import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessFilePoolOccupied

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem callCases (n : Nat) :
    n ≤ 11 ∨ (12 ≤ n ∧ n ≤ 21) ∨ (22 ≤ n ∧ n ≤ 29) ∨ 30 ≤ n := by omega

variable [Kernel.Proofs.NetworkConfig]

theorem allCalls (occ : OccupiedAtUser) : Row (fun _ => True) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call _ cov part keep fd o inode held
  rcases callCases (Kernel.Spec.Guarantees.ProcessView.nr
      (Kernel.Proofs.Checked.Execution.traceWith e sig b) j) with h | h | h | h
  · exact lowRows occ ent call h cov part keep held
  · exact pathRows occ ent call h cov part keep held
  · exact processRows occ ent call h cov part keep held
  exact highRows occ ent call h cov part keep held

theorem openWithOccupied (account : ProcessFiles.Regular.AtUser ProcessFiles.Regular.Occupied) :
    OpenAtCuts := by
  have occ : OccupiedAtUser := occupiedAtUser account
  intro w e sig b h t j boot covered
  exact openAtCuts (openReply wideAnswer (afterAnswer occ)) (visits (allCalls occ) (allFaults occ))
    (h := h) (t := t) boot covered

end Kernel.Proofs.Direct.ProcessFilePool
