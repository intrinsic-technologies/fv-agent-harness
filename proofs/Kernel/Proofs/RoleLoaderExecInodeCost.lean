import Kernel.Proofs.FsRunReadLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem cost_congr {x x' : View} {n : Nat} (r6 : x'.regs[6] = x.regs[6])
    (r1 : x'.regs[1] = x.regs[1]) (size : inoSize x'.ram n = inoSize x.ram n)
    (blk : ∀ j, inoBlk x'.ram n j = inoBlk x.ram n j) : cost x' n = cost x n := by
  have len : length x' n = length x n := by simp only [length,r6,r1,size]
  have ef : eof x' n ↔ eof x n := by simp only [eof,r6,size]
  have pt : ∀ k, part x' n k = part x n k := by
    intro k
    simp only [part,pos,r6,len]
  have bl : ∀ k, block x' n k = block x n k := by
    intro k
    simp only [block,pos,r6,blk]
  have mv : ∀ k, moveCost x' n k = moveCost x n k := by
    intro k
    simp only [moveCost,bl,pt]
  have wk : ∀ fuel k, walkCost x' n fuel k = walkCost x n fuel k := by
    intro fuel
    induction fuel with
    | zero => intro k; rfl
    | succ f ih =>
      intro k
      simp only [walkCost,len,mv,pt,ih]
  unfold cost
  simp only [ef,len,wk]

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
