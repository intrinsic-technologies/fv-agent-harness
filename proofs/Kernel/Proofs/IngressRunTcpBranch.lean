import Kernel.Proofs.IngressRunTcpMask

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {D : Addr → Prop} {x y : View} {pc : Addr} {i len : Nat}

structure Jumped (x : View) (pc : Addr) (y : View) : Prop where
  ip : y.pc = pc
  regs : y.regs = x.regs
  ram : y.ram = x.ram

theorem atEnd (hi : i ≤ 1514) (bound : len ≤ 1514) :
    condHolds 3 (cmpSpec (low32 (bump i)) (low32 (bump len))) = decide (len ≤ i) := by
  change (!decide (((bump i).setWidth 32).toNat < ((bump len).setWidth 32).toNat)) = _
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,bump,bump,addr_nat (by omega),
    addr_nat (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  by_cases small : i < len
  · simp [small,Nat.not_le_of_gt small]
  · simp [small,Nat.le_of_not_lt small]

theorem pairTest (D : Addr → Prop) (ip : x.pc = 0x207737)
    (cursor : x.regs[11] = bump i) (limit : x.regs[7] = bump (len-1))
    (hi : i ≤ len) (bound : len ≤ 1514) :
    Leaf D [0x207737,0x20773a] x (Jumped x (if len-1 ≤ i then 0x207776 else 0x20773c)) := by
  apply Leaf.atPc ip
  refine .issue ip207737 rfl trivial (fun _ => rfl) fun _ => ?_
  change Leaf D [0x20773a] ⟨0x20773a,x.regs,
    (cmpSpec (low32 x.regs[11]) (low32 x.regs[7])).store x.flags,x.ram⟩ _
  refine Leaf.jcc ip20773a 0x207776 0x20773c (by decide +kernel) rfl (by decide)
    rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,cursor,limit,atEnd (i := i) (len := len-1)
    (by omega) (by omega),decide_eq_true_eq]

theorem oddTest (D : Addr → Prop) (ip : x.pc = 0x207776)
    (cursor : x.regs[11] = bump i) (length : x.regs[2] = bump len)
    (hi : i ≤ len) (bound : len ≤ 1514) :
    Leaf D [0x207776,0x207779] x (Jumped x (if len ≤ i then 0x207794 else 0x20777b)) := by
  apply Leaf.atPc ip
  refine .issue ip207776 rfl trivial (fun _ => rfl) fun _ => ?_
  change Leaf D [0x207779] ⟨0x207779,x.regs,
    (cmpSpec (low32 x.regs[11]) (low32 x.regs[2])).store x.flags,x.ram⟩ _
  refine Leaf.jcc ip207779 0x207794 0x20777b (by decide +kernel) rfl (by decide)
    rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,cursor,length,atEnd (i := i) (by omega) bound,
    decide_eq_true_eq]

structure Advanced (x : View) (i : Nat) (y : View) : Prop where
  ip : y.pc = 0x207737
  cursor : y.regs[11] = bump (i+2)
  keep : KeepsRegs [11] x.regs y.regs
  ram : y.ram = x.ram

theorem Leaf.back {Q : View → Prop} (ip : x.pc = 0x207774)
    (done : Q {x with pc := 0x207737}) : Leaf D [0x207774] x Q := by
  have back : (0x207774 : Addr) + 2 + (0xc1 : BitVec 8).signExtend 64 = 0x207737 := by
    decide +kernel
  refine .issue ip207774 ip ?_ (fun _ => rfl) fun _ => .done ?_
  · change (x.pc + 2 + (0xc1 : BitVec 8).signExtend 64).toNat < 2^30
    rw [ip,back]
    decide
  · change Q {x with pc := x.pc + 2 + (0xc1 : BitVec 8).signExtend 64}
    rw [ip,back]
    exact done

theorem advancePair (D : Addr → Prop) (ip : x.pc = 0x207770)
    (cursor : x.regs[11] = bump i) (hi : i+2 ≤ 1514) :
    Leaf D [0x207770,0x207774] x (Advanced x i) := by
  apply Leaf.atPc ip
  refine .issue ip207770 rfl trivial (fun _ => rfl) fun _ => ?_
  refine Leaf.back rfl ⟨rfl,?_,?_,?_⟩
  · change (x.put 11 ((low32 x.regs[11] + 2).setWidth 64))[11] = _
    simp [View.put,cursor,low32]
    exact indexPlus hi
  · intro j hj ne
    simp at ne
    direct_regs [PrepCert.Form.add32Imm8X,Ne.symm ne]
  · direct_regs [PrepCert.Form.add32Imm8X]

end Kernel.Proofs.Direct.IngressFilter
