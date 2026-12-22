import Kernel.Proofs.IngressRunFold

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z t : View} {a b c : Addr}

theorem combineFold
    (h : CarryOut x a (carry (low32 x.regs[10])) y)
    (k : CarryOut y b (carry (low32 y.regs[10])) z)
    (m : FoldOut z c (low32 z.regs[8] ||| ((~~~low32 z.regs[10]) &&& 0xffff#32)) t) :
    FoldOut x c (low32 x.regs[8] ||| folded (low32 x.regs[10])) t := by
  refine ⟨m.ip,?_,((h.keep.trans k.keep).mono (by simp)).trans m.keep,
    m.ram.trans (k.ram.trans h.ram)⟩
  rw [m.maskEq,k.accEq,h.accEq,k.keep 8 (by decide) (by decide),h.keep 8 (by decide) (by decide)]
  rfl

def ipFoldPCs : List Addr :=
  [0x2076bb,0x2076be,0x2076c3,0x2076c7,0x2076ca,0x2076cd,0x2076d2,0x2076d6,
   0x2076d9,0x2076dc,0x2076e3]

theorem ipFold (D : Addr → Prop) (ip : x.pc = 0x2076bb) :
    Leaf D ipFoldPCs x (FoldOut x 0x2076e6 (low32 x.regs[8] ||| folded (low32 x.regs[10]))) := by
  refine (carryStep D ip ip2076bb ip2076be ip2076c3 ip2076c7).bind fun _ h => ?_
  refine (carryStep D h.ip ip2076ca ip2076cd ip2076d2 ip2076d6).bind fun _ k => ?_
  exact (finishFold D k.ip ip2076d9 ip2076dc ip2076e3).weaken fun _ m => combineFold h k m

def tcpFoldPCs : List Addr :=
  [0x207794,0x207797,0x20779c,0x2077a0,0x2077a3,0x2077a6,0x2077ab,0x2077af,
   0x2077b2,0x2077b5,0x2077bc]

theorem tcpFold (D : Addr → Prop) (ip : x.pc = 0x207794) :
    Leaf D tcpFoldPCs x (FoldOut x 0x2077bf (low32 x.regs[8] ||| folded (low32 x.regs[10]))) := by
  refine (carryStep D ip ip207794 ip207797 ip20779c ip2077a0).bind fun _ h => ?_
  refine (carryStep D h.ip ip2077a3 ip2077a6 ip2077ab ip2077af).bind fun _ k => ?_
  exact (finishFold D k.ip ip2077b2 ip2077b5 ip2077bc).weaken fun _ m => combineFold h k m

end Kernel.Proofs.Direct.IngressFilter
