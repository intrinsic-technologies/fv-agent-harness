import Kernel.Proofs.IngressRunEndpoints

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc : Addr} {bad total : Word}

theorem shr_value (old : StatusFlags) (of af : Bool) (c : Nat) (v : Word) :
    (shrSpec old of af c v).1 = v >>> c := rfl

theorem narrow31 (v : Word) : ((v.setWidth 64) >>> 31).setWidth 32 = v >>> 31 := by
  bv_kernel

theorem narrow4 (v : BitVec 8) : ((v.setWidth 64) >>> 4).setWidth 32 = v.setWidth 32 >>> 4 := by
  bv_kernel

structure Lengths (x : View) (pc : Addr) (bad total : Word) (y : View) : Prop where
  ip : y.pc = pc
  mask : low32 y.regs[8] = bad
  field : low32 y.regs[9] = total
  keep : KeepsRegs [0,1,8,9] x.regs y.regs
  ram : y.ram = x.ram

def clamped (n : Word) : Word := (n - 20) &&& (((n - 20) >>> 31) - 1)

structure Count (x : View) (pc : Addr) (bad count : Word) (y : View) : Prop where
  ip : y.pc = pc
  mask : low32 y.regs[8] = bad
  tcp : low32 y.regs[11] = count
  keep : KeepsRegs [0,1,8,9,11] x.regs y.regs
  ram : y.ram = x.ram

macro "length_regs " "[" facts:term,* "]" : tactic => `(tactic|
  direct_regs [low32,PrepCert.Form.move32X,PrepMap.lea32X,leaSpec,FsRecovery.Inode.shr32,
    shr_value,PrepPci.or32X,PrepMap.sub32,Form.sub_value,Borrow.sub32Imm8,Borrow.and32X,
    and_value,narrow31,narrow4,BitVec.sub_eq_add_neg,BitVec.setWidth_setWidth_of_le,BitVec.setWidth_add,$facts,*])

theorem minLength (D : Addr → Prop) (ip : x.pc = 0x207650) :
    Leaf D [0x207650,0x207653,0x207657,0x20765a] x
      (Lengths x 0x20765d (low32 x.regs[8] ||| ((low32 x.regs[0] - 40) >>> 31))
        (low32 x.regs[0])) := by
  apply Leaf.atPc ip
  refine .issue ip207650 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207653 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207657 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20765a rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩
  · length_regs []
  · length_regs []
  · intro j hj ne
    simp at ne
    length_regs [Ne.symm ne.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

theorem maxLength (D : Addr → Prop) (ip : x.pc = 0x20765d) :
    Leaf D [0x20765d,0x207661,0x207663,0x207665,0x207668] x
      (Lengths x 0x20766b (low32 x.regs[8] |||
        ((low32 x.regs[2] - (low32 x.regs[9] + 14)) >>> 31)) (low32 x.regs[9])) := by
  apply Leaf.atPc ip
  refine .issue ip20765d rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207661 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207663 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207665 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207668 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩
  · length_regs []
  · length_regs []
  · intro j hj ne
    simp at ne
    length_regs [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1]

theorem clampLength (D : Addr → Prop) (ip : x.pc = 0x20766b) :
    Leaf D [0x20766b,0x20766f,0x207672,0x207675,0x207678] x
      (Count x 0x20767b (low32 x.regs[8]) (clamped (low32 x.regs[9]))) := by
  apply Leaf.atPc ip
  refine .issue ip20766b rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20766f rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207672 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207675 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207678 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩
  · length_regs []
  · length_regs [clamped]
  · intro j hj ne
    simp at ne
    length_regs [Ne.symm ne.1,Ne.symm ne.2.2.2.2]

end Kernel.Proofs.Direct.IngressFilter
