import Kernel.Proofs.PrepCopyPipeTables
import Kernel.Proofs.PrepCopyPipe

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {p : Fin 16} {x y : View} {n : Nat}

theorem WritePost.head_eq (h : WritePost p n x y) : head y.ram p = head x.ram p := by
  have a : Inside (outsideWrite p) (headAddr p) 4 := by
    unfold Inside outsideWrite Window
    rw [head_nat,count_nat,data_nat]
    exact ⟨by omega,by omega,by intro q lo hi; omega⟩
  exact h.frame.load (n := 32) a

theorem header_bounds (t : FdTables x.ram) (used : (pipeHeader x.ram p).used ≠ 0) :
    (head x.ram p).toNat < 4096 ∧ (Pipe.count x.ram p).toNat ≤ 4096 := by
  have b := t.pipes p used
  rw [header_read] at b
  exact ⟨b.1,b.2.1⟩

theorem WritePost.progress (h : WritePost p n x y)
    (room : (Pipe.count x.ram p).toNat + n ≤ 4096) :
    (Pipe.count y.ram p).toNat = (Pipe.count x.ram p).toNat + n := by
  rw [h.count,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Kernel.Proofs.Direct.PrepCopy.Pipe
