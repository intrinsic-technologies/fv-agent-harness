import Kernel.Proofs.RoleLoaderExecInodeStep
import Kernel.Proofs.ProcRecoveryLoadRange
import Kernel.Proofs.ProcRecoveryLoadTransfer

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem cost_congr' {x x' : View} {n : Nat} (r6 : x'.regs[6] = x.regs[6])
    (r1 : x'.regs[1] = x.regs[1]) (size : inoSize x'.ram n = inoSize x.ram n)
    (big : (inoSize x.ram n).toNat ≤ 0x800000)
    (blk : ∀ j, j < 2048 → inoBlk x'.ram n j = inoBlk x.ram n j) : cost x' n = cost x n := by
  have len : length x' n = length x n := by simp only [length,r6,r1,size]
  have ef : eof x' n ↔ eof x n := by simp only [eof,r6,size]
  have pt : ∀ k, part x' n k = part x n k := by
    intro k
    simp only [part,pos,r6,len]
  have mv : ∀ k, k < length x n → moveCost x' n k = moveCost x n k := by
    intro k hk
    have lt : (pos x k)/4096 < 2048 := by
      unfold length at hk
      unfold pos
      omega
    have bl : block x' n k = block x n k := by
      unfold block
      rw [show pos x' k = pos x k by simp only [pos,r6]]
      exact blk _ lt
    simp only [moveCost,bl,pt]
  have wk : ∀ fuel k, walkCost x' n fuel k = walkCost x n fuel k := by
    intro fuel
    induction fuel with
    | zero => intro k; rfl
    | succ f ih =>
      intro k
      simp only [walkCost,len]
      split
      · rename_i hk
        rw [mv k hk,pt,ih]
      · rfl
  unfold cost
  simp only [ef,len,wk]

end Kernel.Proofs.Direct.SlotModel.FsRun.Read

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def refView (y : View) (start count : Addr) : View :=
  {y with regs := ({y with regs := y.put 6 start} : View).put 1 count}

def inodeRoundReadCost (y : View) (n : Nat) (start count : Addr) : Nat :=
  4 + (SlotModel.FsRun.Read.cost (refView y start count) n + 6)

variable {i : Fin 16} {src info done start d count : Addr} {n : Nat}
  {x y z : View} {w : InitialWorld} {D : Addr → Prop}

theorem inodeCost_eq (h : Caller i 0x123fe40 src info x)
    (a : Fragment i 0x123fe40 done d start count 0x20643c y z)
    (rs : SlotModel.FsRun.Read.Source w y n) :
    inodeCost z n 0x123fe40 count = inodeRoundReadCost y n start count := by
  have nb := rs.bound
  have ft : Frame (offLookup 0x123fe40) y.ram (pushed 0x123fe40 0x20644b z.ram) :=
    a.frame.trans (h.scratchFrame _ _)
  have low : ∀ p : Addr, p.toNat < 0x629300 → offLookup 0x123fe40 p := by
    intro p hp
    unfold offLookup Window
    simp only [BitVec.reduceToNat]
    omega
  suffices hc : SlotModel.FsRun.Read.cost (readView z 0x123fe40 count) n =
      SlotModel.FsRun.Read.cost (refView y start count) n by
    unfold inodeCost inodeRoundReadCost
    rw [hc]
  apply SlotModel.FsRun.Read.cost_congr'
  · simp [readView,refView,View.put,a.offset]
  · simp [readView,refView,View.put]
  · have ia := inodeAddr_toNat nb
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply ft.load
    refine ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => low p (by omega)⟩
  · exact rs.fs.size n nb
  · intro j hj
    have ba := blkAddr_toNat nb hj
    unfold inoBlk
    apply ft.load
    refine ⟨by rw [ba]; omega,by rw [ba]; omega,fun p lo hi => low p (by omega)⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
