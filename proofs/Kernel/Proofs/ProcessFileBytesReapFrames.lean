import Kernel.Proofs.ProcessFileBytesReleaseLaw
import Kernel.Proofs.ProcessFileBytesSchedule
import Kernel.Proofs.ProcessOutExecOrphan
import Kernel.Proofs.ProcessOutExecFiles

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
set_option autoImplicit false
set_option maxRecDepth 8192

theorem Protected.trans {s : TraceStates} {i j k : Nat}
    (left : Protected s i j) (right : Protected s j k) (jk : j ≤ k) : Protected s i k := by
  intro u live t lo hi
  rcases Nat.lt_or_ge t j with old | new
  · have same := Region.length (right.interval live jk (Nat.le_refl k))
    exact left u (by rw [← same]; exact live) t lo old
  exact right u live t new hi

theorem Region.ofInodes {m n : Ram}
    (fr : Frame (Window 0x222ae0 0x206800) m n)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m n) (u : Files.Inode) :
    Frame (Region u) m n := by
  intro p hp
  rcases hp with head | page | data
  · apply fr
    unfold Window at head ⊢
    omega
  · apply fr
    unfold Window at page ⊢
    omega
  exact pool p data

end Kernel.Proofs.Direct.ProcessFileBytes
