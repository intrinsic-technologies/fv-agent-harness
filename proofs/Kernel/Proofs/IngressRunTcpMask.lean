import Kernel.Proofs.IngressRunSeed

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y : View} {pc : Addr} {n i : Nat}

def byteMask (finish index : Word) (k : Nat) : Word :=
  ((finish - BitVec.ofNat 32 k - index) >>> 31) - 1

structure Masked (x : View) (pc : Addr) (k : Nat) (y : View) : Prop where
  ip : y.pc = pc
  val : low32 y.regs[0] = byteMask (low32 x.regs[9]) (low32 x.regs[11]) k
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem maskHigh (D : Addr → Prop) (ip : x.pc = pc)
    (addr : SlotModel.Site pc (PrepMap.lea32X 0x41 0 (.base 9 .none)))
    (sub : SlotModel.Site (pc+3) (PrepMap.sub32X 0x44 0xd8))
    (shift : SlotModel.Site (pc+3+3) (FsRecovery.Inode.shr32 0xe8 31))
    (dec : SlotModel.Site (pc+3+3+3) (Borrow.sub32Imm8 0xe8 1)) :
    Leaf D [pc,pc+3,pc+3+3,pc+3+3+3] x (Masked x (pc+3+3+3+3) 0) := by
  apply Leaf.atPc ip
  refine .issue addr rfl trivial (fun _ => rfl) fun _ =>
    .issue sub rfl trivial (fun _ => rfl) fun _ =>
    .issue shift rfl trivial (fun _ => rfl) fun _ =>
    .issue dec rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · length_regs [PrepMap.sub32X,byteMask]
  · intro j hj ne
    simp at ne
    length_regs [PrepMap.sub32X,Ne.symm ne]

theorem maskLow (D : Addr → Prop) (ip : x.pc = 0x207755) :
    Leaf D [0x207755,0x207759,0x20775c,0x20775f] x (Masked x 0x207762 1) := by
  apply Leaf.atPc ip
  refine .issue ip207755 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207759 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20775c rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20775f rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · length_regs [PrepMap.sub32X,byteMask]
  · intro j hj ne
    simp at ne
    length_regs [PrepMap.sub32X,Ne.symm ne]

structure Added (x : View) (pc : Addr) (sum : Word) (y : View) : Prop where
  ip : y.pc = pc
  acc : low32 y.regs[10] = sum
  keep : KeepsRegs [0,1,10] x.regs y.regs
  ram : y.ram = x.ram

theorem addByte {p : Addr} {d : Disp} {code : List UInt8} {len : Nat} {s : UInt8}
    (ip : x.pc = pc) (src : Source D x.ram p 1)
    (ea : x.ea (.sib 6 (some 11) 0 d) len = p)
    (read : LoadAt pc code len 8 1 (.sib 6 (some 11) 0 d))
    (mask : SlotModel.Site (pc+bump len) (and32 0xc8))
    (shift : SlotModel.Site (pc+bump len+2) (PrepPci.shl32 0xe0 s))
    (add : SlotModel.Site (pc+bump len+2+3) (PrepMap.add32X 0x41 0xc2)) :
    Leaf D [pc,pc+bump len,pc+bump len+2,pc+bump len+2+3] x
      (Added x (pc+bump len+2+3+3)
        (low32 x.regs[10] + ((low32 x.regs[0] &&& (memLoad x.ram p 8).setWidth 32)
          <<< shiftCount 32 s.toBitVec))) := by
  refine .read read ip src ea
    (.issue mask rfl trivial (fun _ => rfl) fun _ =>
     .issue shift rfl trivial (fun _ => rfl) fun _ =>
     .issue add rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩)
  · direct_regs [low32,and32,and_value,PrepPci.shl32,shl_value,PrepMap.add32X,
      BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [and32,PrepPci.shl32,PrepMap.add32X,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

end Kernel.Proofs.Direct.IngressFilter
