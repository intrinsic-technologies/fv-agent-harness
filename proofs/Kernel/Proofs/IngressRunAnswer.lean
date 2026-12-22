import Kernel.Proofs.IngressRunSitesTcp
import Kernel.Proofs.IngressRunMac

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y : View} {D : Addr → Prop}

theorem zeroTest (af : Bool) (v : Word) :
    condHolds 4#4 (testSpec af v v) = (v == 0#32) := by
  change (v &&& v == 0#32) = _
  rw [BitVec.and_self]

theorem zeroByte (b : Bool) : mergeGPR 8 (setccSpec b) 0#64 = if b then 1#64 else 0#64 := by
  cases b <;> rfl

structure Answer (x y : View) : Prop where
  ip : y.pc = 0x2077c7
  result : y.regs[0] = if low32 x.regs[8] = 0 then 1 else 0
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem answer (D : Addr → Prop) (ip : x.pc = 0x2077bf) :
    Leaf D [0x2077bf,0x2077c1,0x2077c4] x (Answer x) := by
  apply Leaf.atPc ip
  refine .issue ip2077bf rfl trivial (fun _ => rfl) fun _ =>
    .issue ip2077c1 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip2077c4 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · direct_regs [Form.xor32,PrepMap.test32X,PrepCert.Form.setByte,PrepParams.byteWrite,
      StatusFlags.ofRFLAGS_store,zeroTest,zeroByte,low32]
  · intro j hj ne
    simp at ne
    direct_regs [Form.xor32,PrepMap.test32X,PrepCert.Form.setByte,PrepParams.byteWrite,Ne.symm ne]

structure Clean (x y : View) : Prop where
  ip : y.pc = 0x2077d2
  one : y.regs[1] = 0
  eight : y.regs[8] = 0
  nine : y.regs[9] = 0
  ten : y.regs[10] = 0
  keep : KeepsRegs [1,8,9,10] x.regs y.regs
  ram : y.ram = x.ram

theorem clearScratch (D : Addr → Prop) (ip : x.pc = 0x2077c7) :
    Leaf D [0x2077c7,0x2077c9,0x2077cc,0x2077cf] x (Clean x) := by
  apply Leaf.atPc ip
  refine .issue ip2077c7 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip2077c9 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip2077cc rfl trivial (fun _ => rfl) fun _ =>
    .issue ip2077cf rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · direct_regs [Form.xor32,PrepCert.Form.xor32X]
  · direct_regs [Form.xor32,PrepCert.Form.xor32X]
  · direct_regs [Form.xor32,PrepCert.Form.xor32X]
  · direct_regs [Form.xor32,PrepCert.Form.xor32X]
  · intro j hj ne
    simp at ne
    direct_regs [Form.xor32,PrepCert.Form.xor32X,Ne.symm ne.1,Ne.symm ne.2.1,
      Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

structure Back (x y : View) : Prop where
  ip : y.pc = 0x2097bd
  sp : y.sp = x.sp + 8
  keep : KeepsRegs [4] x.regs y.regs
  ram : y.ram = x.ram

theorem returnStep (D : Addr → Prop) (ip : x.pc = 0x2077d2)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Leaf D [0x2077d2] x (Back x) := by
  refine .issue ip2077d2 ip ⟨stack,?_⟩ (fun _ => rfl) fun _ => .done ⟨ret,?_,?_,rfl⟩
  · rw [ret]; decide
  · change (x.put 4 (x.sp+8))[4] = _
    simp [View.put]
  · intro j hj ne
    simp at ne
    direct_regs [Form.ret,Ne.symm ne]

end Kernel.Proofs.Direct.IngressFilter
