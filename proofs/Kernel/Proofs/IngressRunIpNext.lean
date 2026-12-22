import Kernel.Proofs.IngressRunIpPair

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

variable {x : View} {i : Nat}

theorem Leaf.jcc {D : Addr → Prop} {ps : List Addr} {Q : View → Prop}
    {pc : Addr} {c : BitVec 4} {d : BitVec 8}
    (site : SlotModel.Site pc (Form.jcc c d)) (dest fall : Addr)
    (hd : pc+2+d.signExtend 64 = dest) (hf : pc+2 = fall) (low : dest.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : Leaf D ps {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags)
      then dest else fall} Q) :
    Leaf D (pc::ps) x Q := by
  refine .issue site ip ?_ (fun _ => rfl) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => low
  · change Leaf D ps {x with pc := if condHolds c (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]
    exact cont

theorem ipIncrement (D : Addr → Prop) (ip : x.pc = 0x2076b3)
    (cursor : x.regs[1] = bump i) (hi : i+2 ≤ 34) :
    Leaf D [0x2076b3] x (IpSum x 0x2076b6 (i+2) (low32 x.regs[10])) := by
  apply Leaf.atPc ip
  refine .issue ip2076b3 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,?_,rfl⟩
  · change (x.put 1 ((low32 x.regs[1] + 2).setWidth 64))[1] = _
    simp [View.put,cursor,low32]
    exact indexPlus (i := i) (by omega)
  · direct_regs [PrepMap.add32Imm8]
  · intro j hj ne
    simp at ne
    direct_regs [PrepMap.add32Imm8,Ne.symm ne.2.1]

theorem ipJump (D : Addr → Prop) (ip : x.pc = 0x2076b6)
    (cursor : x.regs[1] = bump i) (hi : i ≤ 34) :
    Leaf D [0x2076b6,0x2076b9] x
      (IpSum x (if i < 34 then 0x2076a1 else 0x2076bb) i (low32 x.regs[10])) := by
  apply Leaf.atPc ip
  refine .issue ip2076b6 rfl trivial (fun _ => rfl) fun _ => ?_
  change Leaf D [0x2076b9] ⟨0x2076b9,x.regs,
    (cmpSpec (low32 x.regs[1]) 34).store x.flags,x.ram⟩ _
  refine Leaf.jcc ip2076b9 0x2076a1 0x2076bb (by decide +kernel) rfl (by decide)
    rfl (.done ⟨?_,cursor,rfl,.refl _ _,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,cursor,ipBranch hi,decide_eq_true_eq]

theorem ipNext (D : Addr → Prop) (ip : x.pc = 0x2076b3)
    (cursor : x.regs[1] = bump i) (hi : i+2 ≤ 34) :
    Leaf D [0x2076b3,0x2076b6,0x2076b9] x
      (IpSum x (if i+2 < 34 then 0x2076a1 else 0x2076bb) (i+2) (low32 x.regs[10])) := by
  refine (ipIncrement D ip cursor hi).bind (qs := [0x2076b6,0x2076b9]) fun _ a =>
    (ipJump D a.ip a.cursor hi).weaken fun _ b => ?_
  exact ⟨b.ip,b.cursor,b.acc.trans a.acc,a.keep.trans b.keep,b.ram.trans a.ram⟩

end Kernel.Proofs.Direct.IngressFilter
