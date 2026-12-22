import Kernel.Proofs.ProcessChildrenFrame
import Kernel.Proofs.FsSyscallPipe2Chan

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open ProcessView
open FsRecovery (entry_number)
open SlotModel.FsRun.Pipe2 (Made cell_nat)
open SlotModel.FsRecovery.Close (file_fields)
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {m n : Ram} {i : Fin 16}

theorem Copyable.pipe2 (h : Copyable m) (made : Made i m n) : Copyable n := by
  obtain ⟨_,f0,f1,j1,j2,inst,ends,word,_⟩ := made.out
  intro p d o slot kind
  have kn := (file_fields n o (idx := o.val + 1) rfl).1
  unfold FsRun.fileKind at kn
  rw [Nat.add_sub_cancel] at kn
  have regular : (openFile n o).kind = 1 ∨ (openFile n o).kind = 2 := by
    rw [kn]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with e|e <;> rw [e] <;> decide
  have a : o ≠ j1 := by
    rintro rfl
    rw [ends.row1.2.1] at regular
    omega
  have b : o ≠ j2 := by
    rintro rfl
    rw [ends.row2.2.1] at regular
    omega
  have outside : ¬ (p = i ∧ (d = f0 ∨ d = f1)) := by
    rintro ⟨rfl,rfl|rfl⟩
    · have idx := cell_nat _ _ _ (v := j1.val+1) (by omega) inst.cell0
      rw [entry_number,idx] at slot
      exact a (Fin.ext (by omega))
    · have idx := cell_nat _ _ _ (v := j2.val+1) (by omega) inst.cell1
      rw [entry_number,idx] at slot
      exact b (Fin.ext (by omega))
  have km := (file_fields m o (idx := o.val + 1) rfl).1
  unfold FsRun.fileKind at km
  rw [Nat.add_sub_cancel] at km
  rw [ends.rows o a b,km] at kn
  rw [← UInt32.toNat_inj.mp kn] at kind
  have eq : FsRecovery.entry n p d = FsRecovery.entry m p d := word p d outside
  rw [eq] at slot ⊢
  exact h p d o slot kind

end Kernel.Proofs.Direct.ProcessFiles
