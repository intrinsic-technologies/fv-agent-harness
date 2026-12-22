import Kernel.Proofs.UserCopyFsFileRows
import Kernel.Proofs.UserCopyFsPathRows
import Kernel.Proofs.UserCopyFsStatQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Assembly.Slice
set_option autoImplicit false

theorem queueFilesOfOpen (op : QueueRow (fun r _ _ _ => r = 4) AnswerStop) :
    QueueRow (fun r _ _ _ => r = 4 ∨ 7 ≤ r ∧ r ≤ 11) AnswerStop := by
  intro w e sig b k i n ip ent call h
  rcases h with nr | range
  · exact op ent call nr
  have cases : ∀ r : Nat, 7 ≤ r ∧ r ≤ 11 → r = 7 ∨ (r = 8 ∨ r = 9) ∨ r = 10 ∨ r = 11 := by
    intro r hr
    omega
  rcases cases _ range with nr | nr | nr | nr
  · exact fstatQueue ent call nr
  · exact statQueue ent call nr
  · exact chmodQueue ent call nr
  · exact getdentsQueue ent call nr

end Kernel.Proofs.Direct.CopyGuard
