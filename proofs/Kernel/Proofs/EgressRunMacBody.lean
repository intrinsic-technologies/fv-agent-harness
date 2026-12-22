import Kernel.Proofs.EgressRunMacControl
import Kernel.Proofs.EgressRunMacFirst

namespace Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
open X86 X86.Helpers X86.Machine X86Proofs
open Direct.IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Side.disp : Side → BitVec 8 | .hop => 2 | .nic => 7

theorem Side.address (s : Side) (a : Addr) (n : Nat) :
    a + (s.index n <<< (0 : Nat)) + s.disp.signExtend 64 = a + bump (s.offset n) := by
  rw [BitVec.add_assoc]
  apply congrArg (a + ·)
  simp only [BitVec.shiftLeft_zero]
  cases s
  · change bump n - 1 + (1 + 1) = bump (0 + (n+1))
    rw [← BitVec.add_assoc,BitVec.sub_add_cancel,Nat.zero_add,Side.plusOne]
  · change bump n + bump 7 = bump (6 + (n+1))
    rw [bump_add,show n+7 = 6+(n+1) by omega]

structure Iteration (s : Side) (f : ByteArray) (n : Nat) (x y : View) : Prop where
  moved : Moved x (if same x.ram f (s.offset n) then s.head else s.miss) y
  ax : y.regs[0] = s.index (n+1)
  cx : y.regs[1] = s.index (n+1)

variable {s : Side} {n : Nat} {x y : View} {f : ByteArray} {pc pc' : Addr}

def loaded (x : View) (pc : Addr) (b : BitVec 8) : View :=
  ⟨pc,x.put 8 (b.setWidth 64),x.flags,x.ram⟩

def advanced (x : View) (pc : Addr) (b : BitVec 8) (count : Addr) : View :=
  ⟨pc,(x.put 8 (b.setWidth 64)).set (gprIndex 1) count,x.flags,x.ram⟩

end Kernel.Proofs.Direct.SlotModel.EgressRun.Filter
