import Kernel.Proofs.ServiceNoFileFrame
import Kernel.Proofs.FsSyscallPipe2Made
import Kernel.Proofs.FsRecoverySysCloseRetains

namespace Kernel.Proofs.Direct.ServiceNoFile
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open SlotModel.FsRun.Pipe2 (Made cell_nat cell_val)
open SlotModel.FsRecovery.Close (file_fields)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem Safe.pipe2 {m n : Ram} {i : Fin 16} (h : Safe m) (made : Made i m n) :
    Safe n := by
  obtain ⟨_,f0,f1,j1,j2,inst,ends,_⟩ := made.out
  intro p small other d o idx kind
  rw [← (file_fields n o (idx := o.val + 1) rfl).1] at kind
  have a : o ≠ j1 := by
    intro eq
    rw [eq,ends.row1.2.1] at kind
    omega
  have b : o ≠ j2 := by
    intro eq
    rw [eq,ends.row2.2.1] at kind
    omega
  have outside : ¬ (p = i ∧ (d = f0 ∨ d = f1)) := by
    rintro ⟨rfl,rfl|rfl⟩
    · have cell := cell_nat _ _ _ (v := j1.val+1) (by omega) inst.cell0
      unfold FsRun.number at idx
      exact a (Fin.ext (Nat.succ.inj (idx.symm.trans cell)))
    · have cell := cell_nat _ _ _ (v := j2.val+1) (by omega) inst.cell1
      unfold FsRun.number at idx
      exact b (Fin.ext (Nat.succ.inj (idx.symm.trans cell)))
  have old : FsRun.number m p d = o.val + 1 := by
    unfold FsRun.number at idx ⊢
    rw [cell_val,inst.cells p d outside,← cell_val] at idx
    exact idx
  rw [ends.rows o a b,(file_fields m o (idx := o.val + 1) rfl).1] at kind
  exact h p small other d o old kind

end Kernel.Proofs.Direct.ServiceNoFile
