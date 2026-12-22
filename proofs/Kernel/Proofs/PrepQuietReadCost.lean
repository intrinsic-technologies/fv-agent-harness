import Kernel.Proofs.FsRunReadLoop

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.World

namespace Transfer
open FsRun.Read (length eof block part pos moveCost walkCost cost)

structure Same (x y : View) (i : Nat) : Prop where
  off : x.regs[6] = y.regs[6]
  size : x.regs[1] = y.regs[1]
  metaEq : MetaAgree x.ram y.ram
  bound : i < 256

variable {x y : View} {i : Nat} {w : InitialWorld}

theorem Same.len (a : Same x y i) : length x i = length y i := by
  rw [length,length,a.off,a.size,a.metaEq.size a.bound]

theorem Same.part_eq (a : Same x y i) (k : Nat) : part x i k = part y i k := by
  rw [part,part,a.len,pos,pos,a.off]

theorem Same.move (a : Same x y i) (src : FsRun.Read.Source w x i)
    (k : Nat) (more : k < length x i) : moveCost x i k = moveCost y i k := by
  have idx := FsRun.Read.file_index more a.bound src.fs
  have b : block x i k = block y i k := by
    rw [block,block,a.metaEq.blk i _ a.bound idx,pos,pos,a.off]
  rw [moveCost,moveCost,b,a.part_eq]

theorem Same.walk (a : Same x y i) (src : FsRun.Read.Source w x i)
    (fuel k : Nat) : walkCost x i fuel k = walkCost y i fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [walkCost,walkCost,← a.len]
    by_cases more : k < length x i
    · rw [ite_eq_left more,ite_eq_left more,a.move src k more,a.part_eq,ih]
    · rw [ite_eq_right more,ite_eq_right more]

theorem Same.cost_eq (a : Same x y i) (src : FsRun.Read.Source w x i) : cost x i = cost y i := by
  have eq : eof x i ↔ eof y i := by unfold eof; rw [a.off,a.metaEq.size a.bound]
  unfold cost
  rw [a.len,a.walk src]
  by_cases last : eof x i
  · rw [ite_eq_left last,ite_eq_left (eq.mp last)]
  · rw [ite_eq_right last,ite_eq_right (mt eq.mpr last)]

end Transfer
end Kernel.Proofs.Direct.SlotModel.SysRead
