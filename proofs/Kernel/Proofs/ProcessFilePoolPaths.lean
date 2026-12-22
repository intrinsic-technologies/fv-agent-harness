import Kernel.Proofs.ProcessFilePoolAllRetries
import Kernel.Proofs.ProcessFilePoolMkdir
import Kernel.Proofs.ProcessFilePoolRemove
import Kernel.Proofs.ProcessFilePoolRename
import Kernel.Proofs.ProcessFilePoolChdir
import Kernel.Proofs.ProcessFilePoolGetcwd
import Kernel.Proofs.ProcessFilePoolVm
import Kernel.Proofs.ProcessFilePoolFramed

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem pathCases (n : Nat) (h : 12 ≤ n ∧ n ≤ 21) :
    n = 12 ∨ (n = 13 ∨ n = 14) ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      (18 ≤ n ∧ n ≤ 20) ∨ n = 21 := by omega

theorem pathRows [Kernel.Proofs.NetworkConfig] (occ : OccupiedAtUser) : Row (fun n => 12 ≤ n ∧ n ≤ 21) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part keep fd o inode held
  have schedule : AnswerSchedule := afterAnswer occ
  rcases pathCases _ nr with h | h | h | h | h | h | h
  · exact mkdirRow occ schedule ent call h cov part keep held
  · exact removeRow occ schedule ent call h cov part keep held
  · exact renameRow occ schedule ent call h cov part keep held
  · exact chdirRow occ schedule ent call h cov part keep held
  · exact getcwdRow schedule ent call h cov part keep held
  · exact vmRow schedule ent call h cov part keep held
  exact framedRows schedule ent call (.inr (.inl h)) cov part keep held

end Kernel.Proofs.Direct.ProcessFilePool
