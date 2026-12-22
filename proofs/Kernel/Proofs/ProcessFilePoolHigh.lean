import Kernel.Proofs.ProcessFilePoolAllRetries
import Kernel.Proofs.ProcessFilePoolWaiting
import Kernel.Proofs.ProcessFilePoolFramed
import Kernel.Proofs.ProcessFilePoolClock
import Kernel.Proofs.ProcessFilePoolRandom
import Kernel.Proofs.ProcessFilePoolNetwork
import Kernel.Proofs.ProcessFilesTokenPeers

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem highCases (n : Nat) (h : 30 ≤ n) :
    n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ (n = 34 ∨ n = 35) ∨ n = 36 ∨ 37 ≤ n := by omega

theorem highRows [Kernel.Proofs.NetworkConfig] (occ : OccupiedAtUser) : Row (fun n => 30 ≤ n) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part keep fd o inode held
  have schedule : AnswerSchedule := afterAnswer occ
  rcases highCases _ nr with h | h | h | h | h | h | h
  · exact pollRow occ allRetries ent call h cov part keep held
  · exact framedRows schedule ent call (.inr (.inr (.inl h))) cov part keep held
  · exact clockRow schedule ent call h cov part keep held
  · exact randomRow schedule ent call h cov part keep held
  · exact networkRow schedule ent call h cov part keep held
  · exact peersRow (num := 36) schedule ProcessFiles.Token.withPeers ent call h cov part keep held
  exact framedRows schedule ent call (.inr (.inr (.inr h))) cov part keep held

end Kernel.Proofs.Direct.ProcessFilePool
