import Kernel.Proofs.UserCopyRunInvert
import Kernel.Proofs.UserCopyRunLeafSites
import Kernel.Proofs.UserCopyRunMask
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.UserCopy.Leaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

def probePC (huge : Bool) : Addr := if huge then 0x207e60 else 0x207d80
def advancePC (huge : Bool) : Addr := if huge then 0x207e74 else 0x207d98
def deniedPC (huge : Bool) : Addr := if huge then 0x207e84 else 0x207e86
def passedPC (huge : Bool) : Addr := if huge then 0x207e80 else 0x207da4
def delta (huge : Bool) : Addr := if huge then 0xfffffffe00000000 else 0xffffffff00000000
def stride (huge : Bool) : Nat := if huge then 0x200000 else 0x1000
def offset (huge : Bool) (va : Addr) : Addr :=
  (va + delta huge) >>> (if huge then 18 else 9 : Nat)
def denied (huge wr : Bool) (m : Ram) (atCell : Addr) :=
  ((mask huge wr).setWidth 32 &&& ~~~(memLoad m atCell 32)) != 0

structure Probed (huge wr : Bool) (atCell : Addr) (x y : View) : Prop where
  pc : y.pc = if denied huge wr x.ram atCell then deniedPC huge else advancePC huge
  regs : KeepsRegs [9] x.regs y.regs
  mem : y.ram = x.ram

variable {huge wr : Bool} {x y : View} {base va stop : Addr}

theorem not_zero (af : Bool) (a b : BitVec 32) :
    condHolds 5#4 (testSpec af a b) = ((a &&& b) != 0) := rfl

theorem probe (pc : x.pc = probePC huge)
    (p : x.regs[6] = va) (b : x.regs[7] = base) (d : x.regs[8] = delta huge)
    (m : x.regs[1] = mask huge wr)
    (safe : Inside Inputs (base + offset huge va) 4) :
    Cert 6 x (Probed huge wr (base + offset huge va) x) := by
  apply Cert.atPc pc
  cases huge
  case' false =>
    leaf_small_address [p,d,delta]
    reg_step (load9 0x207d88 (.inl rfl)) with [RandomRun.load32X,b]
    · exact safe
    reg_step (invert9 0x207d8c (.inl rfl)) with [not32X,notSpec]
    reg_step (test9 0x207d8f (.inl rfl)) with [PrepMap.test32X,m]
    leaf_small_jump []
  case' true =>
    leaf_large_address [p,d,delta]
    reg_step (load9 0x207e68 (.inr rfl)) with [RandomRun.load32X,b]
    · exact safe
    reg_step (invert9 0x207e6c (.inr rfl)) with [not32X,notSpec]
    reg_step (test9 0x207e6f (.inr rfl)) with [PrepMap.test32X,m]
    leaf_large_jump []
  all_goals
    apply Cert.done
    refine ⟨?_,?_,rfl⟩
    · simp [not_zero,denied,offset,delta,advancePC,deniedPC]
    intro j hj keep
    simp at keep
    simp [Ne.symm keep]

structure Advanced (huge : Bool) (va stop : Addr) (x y : View) : Prop where
  pc : y.pc = if (va + bump (stride huge)).toNat < stop.toNat then probePC huge else passedPC huge
  vaReg : y.regs[6] = va + bump (stride huge)
  regs : KeepsRegs [6] x.regs y.regs
  mem : y.ram = x.ram

theorem advance (pc : x.pc = advancePC huge) (p : x.regs[6] = va) (t : x.regs[2] = stop) :
    Cert 3 x (Advanced huge va stop x) := by
  have below (a b : Addr) : condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) :=
    PrepParams.cmp_jb _ _
  apply Cert.atPc pc
  cases huge
  case' false => leaf_small_next [p,t]
  case' true => leaf_large_next [p,t]
  all_goals
    apply Cert.done
    refine ⟨?_,?_,?_,rfl⟩
    · simp [below,stride,bump,probePC,passedPC,-BitVec.toNat_add]
    · simp [stride,bump]
    intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem passed (pc : x.pc = 0x207da4) :
    Cert 1 x (fun y => y.pc = 0x207e84 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  leaf_small_out []
  exact Cert.done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.UserCopy.Leaf
