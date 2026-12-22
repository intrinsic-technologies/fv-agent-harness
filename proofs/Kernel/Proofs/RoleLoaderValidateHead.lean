import Kernel.Proofs.RoleLoaderValidateStack
import Kernel.Proofs.RoleLoaderExecInodePhys
import Kernel.Proofs.FamilyForkSuccessTables

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcRecovery.Load (ITrackP refView)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure HeadRead (x : View) (n : Nat) (y : View) : Prop where
  pc : y.pc = 0x205f7e
  sp : y.regs[4] = 0x123fe20
  bp : y.regs[5] = 0x123fe90
  error : y.regs[3] = negEnoexec
  r13 : y.regs[13] = 0x123fea8
  r15 : y.regs[15] = 0x123fec0
  header : ∀ j, j < 64 → peek y.ram (0x629580 + bump j) = some (SlotModel.FsRun.Read.fileByte x.ram n j)
  frame : Frame (fun p => ¬ Window 0x123fd80 0x118 p ∧ ¬ Window 0x629580 64 p) x.ram y.ram
  words : UserCopy.Words (0x123fe00+104) 0x201c12 x y.ram
  pframe : Frame (preserved 0x123fe00) (initial 0x123fe00 x) y.ram
  present : Direct.Present y.ram

theorem fileByte_frame {m t : Ram} {n j : Nat} (blk : inoBlk t n (j/4096) = inoBlk m n (j/4096))
    (fr : ∀ p : Addr, 0x100000000 ≤ p.toNat → peek t p = peek m p) :
    SlotModel.FsRun.Read.fileByte t n j = SlotModel.FsRun.Read.fileByte m n j := by
  unfold SlotModel.FsRun.Read.fileByte
  simp only [blk]
  split
  · rfl
  · rename_i nz
    have hb : 0 < (inoBlk m n (j/4096)).toNat := by
      rcases Nat.eq_zero_or_pos (inoBlk m n (j/4096)).toNat with z | z
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using z)) nz
      · exact z
    have e := FsRun.blockPa_nat _ hb
    have lt := (inoBlk m n (j/4096)).isLt
    have mod : j % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [fr _ (by rw [show bump (j % 4096) = BitVec.ofNat 64 (j % 4096) from rfl,
      addr_sum _ _ (by omega),e]; omega)]

def headCost (x : View) (n : Nat) : Nat :=
  14 + (6 + (SlotModel.FsRun.Read.cost (refView x 0 64) n + 2))

variable {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {x : View} {n : Nat}

end Kernel.Proofs.Direct.ProcRecovery.Validate
