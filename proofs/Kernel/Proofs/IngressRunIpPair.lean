import Kernel.Proofs.IngressRunChecks
import Kernel.Proofs.IngressRunSitesChecksum

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc : Addr} {i id off : Nat}
  {u : UInt32} {f : ByteArray}

structure IpSum (x : View) (pc : Addr) (i : Nat) (sum : Word) (y : View) : Prop where
  ip : y.pc = pc
  cursor : y.regs[1] = bump i
  acc : low32 y.regs[10] = sum
  keep : KeepsRegs [0,1,10] x.regs y.regs
  ram : y.ram = x.ram

theorem ipStart (D : Addr → Prop) (ip : x.pc = 0x207699) :
    Leaf D [0x207699,0x20769c] x (IpSum x 0x2076a1 14 0) := by
  apply Leaf.atPc ip
  refine .issue ip207699 rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20769c rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩
  · direct_regs [PrepCert.Form.xor32X,Form.imm32,shortReg,bump]
  · direct_regs [PrepCert.Form.xor32X,Form.imm32,shortReg,low32]
  · intro j hj ne
    simp at ne
    direct_regs [PrepCert.Form.xor32X,Form.imm32,shortReg,Ne.symm ne.2.1,Ne.symm ne.2.2]

theorem ipPair (src : Source D x.ram p 54) (data : x.regs[6] = p)
    (ip : x.pc = 0x2076a1) (cursor : x.regs[1] = bump i) (hi : i+2 ≤ 34) :
    Leaf D [0x2076a1,0x2076a5,0x2076a8,0x2076ab,0x2076b0] x
      (IpSum x 0x2076b3 i (low32 x.regs[10] + (octet x.ram p i <<< 8) + octet x.ram p (i+1))) := by
  refine .read ip2076a1 ip (src.sub i 1 (by omega)) ?_
    (.issue ip2076a5 rfl trivial (fun _ => rfl) fun _ =>
     .issue ip2076a8 rfl trivial (fun _ => rfl) fun _ =>
     .read ip2076ab rfl (src.sub (i+1) 1 (by omega)) ?_
      (.issue ip2076b0 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩))
  · change x.regs[6] + (x.regs[1] <<< 0) + 0 = _
    rw [cursor,data,BitVec.shiftLeft_zero]
    exact BitVec.add_zero _
  · direct_regs [PrepPci.shl32,PrepMap.add32X,data,cursor,BitVec.add_assoc,bump]
    exact bump_add i 1
  · direct_regs [PrepPci.shl32,PrepMap.add32X,cursor]
  · direct_regs [PrepPci.shl32,PrepMap.add32X,shl_value,octet,low32,
      BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [PrepPci.shl32,PrepMap.add32X,Ne.symm ne.1,Ne.symm ne.2.2]

theorem indexPlus (hi : i+2 ≤ 1514) :
    (((bump i).setWidth 32 + 2 : Word).setWidth 64) = bump (i+2) := by
  rw [bump,bump,BitVec.setWidth_ofNat_of_le (by decide)]
  change (BitVec.ofNat 32 i + BitVec.ofNat 32 2).setWidth 64 = _
  rw [← BitVec.ofNat_add,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem ipBranch (hi : i ≤ 34) :
    condHolds 2 (cmpSpec (low32 (bump i)) 34) = decide (i < 34) := by
  change decide (((bump i).setWidth 32).toNat < 34) = _
  rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]

end Kernel.Proofs.Direct.IngressFilter
