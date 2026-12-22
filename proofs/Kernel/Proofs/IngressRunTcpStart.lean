import Kernel.Proofs.IngressRunTcpByte
import Kernel.Proofs.IngressRunTcpBranch

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {pc next : Addr}
  {id off n i len : Nat} {f : ByteArray} {acc : Word}

structure Walk (D : Addr → Prop) (x : View) (id off : Nat) (f : ByteArray) (n : Nat)
    (pc : Addr) (i : Nat) (acc : Word) (y : View) : Prop where
  ip : y.pc = pc
  input : ByteInput D id off f n i y
  limit : y.regs[7] = bump (f.size-1)
  length : y.regs[2] = bump f.size
  sum : low32 y.regs[10] = acc
  keep : KeepsRegs [0,1,7,9,10,11] x.regs y.regs
  ram : y.ram = x.ram

theorem Walk.jump (s : Walk D x id off f n pc i acc y) (j : Jumped y next z) :
    Walk D x id off f n next i acc z := by
  refine ⟨j.ip,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,j.ram.trans s.ram⟩
  · rw [j.ram]; exact s.input.src
  · rw [j.ram]; exact s.input.pay
  · rw [j.regs,s.input.data]
  · rw [j.regs,s.input.cursor]
  · rw [j.regs,s.input.finish]
  · rw [j.regs,s.limit]
  · rw [j.regs,s.length]
  · rw [j.regs,s.sum]
  · rw [j.regs]; exact s.keep

theorem limitEq (lo : 1 ≤ len) (hi : len ≤ 1514) :
    ((bump len + 0xffffffffffffffff#64).setWidth 32).setWidth 64 = bump (len-1) := by
  have back : bump len + 0xffffffffffffffff#64 = bump (len-1) := by
    rw [show 0xffffffffffffffff#64 = -(1 : Addr) by decide +kernel,← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    rw [bump,bump,BitVec.toNat_sub,addr_nat (by omega),addr_nat (by omega)]
    change (2^64-1+len) % 2^64 = len-1
    omega
  rw [back,bump,BitVec.setWidth_ofNat_of_le (by decide),
    BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]

theorem tcpStart (src : Source D x.ram (ptr id off) f.size) (pay : RunService.Payload x.ram id off f)
    (ip : x.pc = 0x20772a) (data : x.regs[6] = ptr id off) (length : x.regs[2] = bump f.size)
    (lo : 54 ≤ f.size) (hi : f.size ≤ 1514) (count : low32 x.regs[11] = BitVec.ofNat 32 n) :
    Leaf D [0x20772a,0x20772e,0x207734] x
      (Walk D x id off f n 0x207737 34 (low32 x.regs[10])) := by
  apply Leaf.atPc ip
  refine .issue ip20772a rfl trivial (fun _ => rfl) fun _ =>
    .issue ip20772e rfl trivial (fun _ => rfl) fun _ =>
    .issue ip207734 rfl trivial (fun _ => rfl) fun _ =>
      .done ⟨rfl,⟨src,pay,?_,?_,?_⟩,?_,?_,?_,?_,rfl⟩
  · length_regs [PrepMap.lea32,Form.imm32X,data]
  · length_regs [PrepMap.lea32,Form.imm32X,bump]
  · have eq : BitVec.ofNat 32 (33+n) = low32 x.regs[11] + 33 := by
      rw [count,Nat.add_comm,BitVec.ofNat_add]; rfl
    rw [eq]
    length_regs [PrepMap.lea32,Form.imm32X]
  · direct_regs [PrepMap.lea32,PrepMap.lea32X,Form.imm32X,leaSpec,length]
    exact limitEq (by omega) hi
  · length_regs [PrepMap.lea32,Form.imm32X,length]
  · length_regs [PrepMap.lea32,Form.imm32X]
  · intro j hj ne
    simp at ne
    length_regs [PrepMap.lea32,Form.imm32X,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2.1,
      Ne.symm ne.2.2.2.2.2]

end Kernel.Proofs.Direct.IngressFilter
