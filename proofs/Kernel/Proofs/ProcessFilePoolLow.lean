import Kernel.Proofs.ProcessFilePoolAllRetries
import Kernel.Proofs.ProcessFilePoolRead
import Kernel.Proofs.ProcessFilePoolFresh
import Kernel.Proofs.ProcessFilePoolOpenRow
import Kernel.Proofs.ProcessFilePoolDupPlan
import Kernel.Proofs.ProcessFilePoolFramed
import Kernel.Proofs.ProcessFilePoolStat
import Kernel.Proofs.ProcessFilePoolChmod
import Kernel.Proofs.ProcessFilePoolDents
import Kernel.Proofs.ProcessOutReleaseComplete

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem releases (occ : OccupiedAtUser) : Row Releases :=
  releaseVisits ProcessOutside.route ProcessOutside.Release.surviving occ (afterAnswer occ)

omit [Kernel.Proofs.NetworkConfig] in
private theorem lowCases (n : Nat) (h : n ≤ 11) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
      (n = 7 ∨ n = 8 ∨ n = 9) ∨ n = 10 ∨ n = 11 := by omega

theorem lowRows (occ : OccupiedAtUser) : Row (fun n => n ≤ 11) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part keep fd o inode held
  have schedule : AnswerSchedule := afterAnswer occ
  rcases lowCases _ nr with h | h | h | h | h | h | h | h | h | h
  · exact readRow occ allRetries ent call h cov part keep held
  · exact writeRow occ allRetries ent call h cov part keep held
  · exact readvRow occ allRetries ent call h cov part keep held
  · exact writevRow occ allRetries ent call h cov part keep held
  · exact openRow occ schedule ent call h cov part keep held
  · exact releases occ ent call (Or.inl h) cov part keep held
  · exact framedRows schedule ent call (.inl h) cov part keep held
  · exact statRow schedule ent call h cov part keep held
  · exact chmodRow schedule ent call h cov part keep held
  exact dentsRow schedule ent call h cov part keep held

end Kernel.Proofs.Direct.ProcessFilePool
