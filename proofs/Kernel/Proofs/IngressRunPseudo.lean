import Kernel.Proofs.IngressRunChecks
import Kernel.Proofs.IngressRunSitesChecksum

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc next : Addr} {acc : Word}
  {id off i : Nat} {f : ByteArray}

structure Seed (x : View) (pc : Addr) (sum : Word) (y : View) : Prop where
  ip : y.pc = pc
  accEq : low32 y.regs[10] = sum
  keep : KeepsRegs [0,1,10] x.regs y.regs
  ram : y.ram = x.ram

theorem seedLength (D : Addr → Prop) (ip : x.pc = 0x2076e6) :
    Leaf D [0x2076e6] x (Seed x 0x2076ea (low32 x.regs[11] + 6)) := by
  apply Leaf.atPc ip
  refine .issue ip2076e6 rfl trivial (fun _ => rfl) fun _ => .done ⟨rfl,?_,?_,rfl⟩
  · length_regs []
  · intro j hj ne
    simp at ne
    length_regs [Ne.symm ne.2.2]

theorem Seed.header (h : Seed x pc acc y) (src : Header D p x) : Header D p y := by
  refine ⟨?_,?_,(h.keep 6 (by decide) (by decide)).trans src.data,
    (h.keep 7 (by decide) (by decide)).trans src.cfg⟩
  · rw [h.ram]; exact src.frame
  · rw [h.ram]; exact src.config

theorem Seed.more {ps : List Addr} {addPc : Addr}
    (s : Seed x pc acc y) (i : Nat)
    (load : Leaf D ps y (WordAt y addPc (two y.ram p i)))
    (site : SlotModel.Site addPc (PrepMap.add32X 0x41 0xc2)) (advance : addPc+3 = next) :
    Leaf D (ps ++ [addPc]) y (Seed x next (acc + two x.ram p i)) := by
  refine load.bind fun z word => .issue site word.ip trivial (fun _ => rfl)
    fun _ => .done ⟨?_,?_,?_,word.ram.trans s.ram⟩
  · change z.pc+3 = _
    rw [word.ip,advance]
  · have old : low32 z.regs[10] = acc := by rw [word.keep 10 (by decide) (by decide),s.accEq]
    rw [← old,← s.ram,← word.value]
    direct_regs [PrepMap.add32X,low32,BitVec.setWidth_setWidth_of_le]
  · apply (s.keep.trans (word.keep.mono (by simp))).trans
    intro j hj ne
    simp at ne
    direct_regs [PrepMap.add32X,Ne.symm ne.2.2]

def pseudoPCs : List Addr :=
  [0x2076e6,0x2076ea,0x2076ee,0x2076f1,0x2076f5,0x2076f7,
   0x2076fa,0x2076fe,0x207701,0x207705,0x207707,
   0x20770a,0x20770e,0x207711,0x207715,0x207717,
   0x20771a,0x20771e,0x207721,0x207725,0x207727]

theorem seedWords (src : Header D p x) (ip : x.pc = 0x2076e6) :
    Leaf D pseudoPCs x (Seed x 0x20772a
      (low32 x.regs[11] + 6 + two x.ram p 26 + two x.ram p 28 + two x.ram p 30 + two x.ram p 32)) := by
  refine (seedLength D ip).bind fun _ a => ?_
  refine (a.more (next := 0x2076fa) 26 ((a.header src).loadTwo a.ip 26 0x2076f7
    ip2076ea ip2076ee ip2076f1 ip2076f5 rfl rfl (by decide) rfl rfl rfl rfl)
    ip2076f7 rfl).bind fun _ b => ?_
  refine (b.more (next := 0x20770a) 28 ((b.header src).loadTwo b.ip 28 0x207707
    ip2076fa ip2076fe ip207701 ip207705 rfl rfl (by decide) rfl rfl rfl rfl)
    ip207707 rfl).bind fun _ c => ?_
  refine (c.more (next := 0x20771a) 30 ((c.header src).loadTwo c.ip 30 0x207717
    ip20770a ip20770e ip207711 ip207715 rfl rfl (by decide) rfl rfl rfl rfl)
    ip207717 rfl).bind fun _ d => ?_
  exact d.more 32 ((d.header src).loadTwo d.ip 32 0x207727
    ip20771a ip20771e ip207721 ip207725 rfl rfl (by decide) rfl rfl rfl rfl) ip207727 rfl

theorem pseudoHeader (src : Header D (ptr id off) x) (h : RunService.Payload x.ram id off f)
    (lo : 54 ≤ f.size) (ip : x.pc = 0x2076e6)
    (count : low32 x.regs[11] = BitVec.ofNat 32 (tcpCount f)) :
    Leaf D pseudoPCs x (Seed x 0x20772a (pseudo f (tcpCount f)).toBitVec) := by
  refine (seedWords src ip).weaken fun _ a => ⟨a.ip,?_,a.keep,a.ram⟩
  rw [a.accEq,count,two_bytes h (by omega),two_bytes h (by omega),
    two_bytes h (by omega),two_bytes h (by omega),BitVec.add_comm (BitVec.ofNat 32 (tcpCount f)) 6]
  rfl

end Kernel.Proofs.Direct.IngressFilter
