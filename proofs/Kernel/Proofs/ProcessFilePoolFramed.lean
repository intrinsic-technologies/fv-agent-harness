import Kernel.Proofs.ProcessFilePoolDenied
import Kernel.Proofs.ProcessOutsideArch
import Kernel.Proofs.ProcessOutsideSeek
import Kernel.Proofs.ProcessOutsideDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
set_option autoImplicit false
set_option maxRecDepth 8192

theorem peersRow {num : Nat} (schedule : AnswerSchedule)
    (plan : ProcessOutside.NumberWithPeers num) : Row (fun n => n = num) := by
  apply numberRow schedule
  intro w e sig b j i n ip ent call nr
  exact (plan ent call nr).weaken fun stop => stop.1

theorem framedRows (schedule : AnswerSchedule) :
    Row (fun n => n = 6 ∨ n = 21 ∨ n = 31 ∨ 37 ≤ n) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call nr cov part keep fd o inode held
  rcases nr with seek | arch | pid | unknown
  · exact seekRow schedule ProcessOutside.seekFilePlan ent call seek cov part keep held
  · exact peersRow (num := 21) schedule ProcessOutside.archWithPeers ent call arch cov part keep held
  · exact pidRow schedule ProcessOutside.pidPlan ent call pid cov part keep held
  exact refusedRow schedule ProcessOutside.refusedPlan ent call unknown cov part keep held

end Kernel.Proofs.Direct.ProcessFilePool
