import Kernel.Proofs.IngressRunWord

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {p pc next pc₂ pc₃ : Addr} {w bad v : Word}
  {code : List UInt8} {d : Disp} {len bits : Nat} {ps : List Addr}

theorem WordAt.merge (h : WordAt x pc w y) (D : Addr → Prop) (next : Addr)
    (merge : SlotModel.Site pc (PrepPci.or32X 0x41 0xc0)) (a : pc + 3 = next) :
    Leaf D [pc] y (Tests x next (low32 x.regs[8] ||| w)) := by
  refine .issue merge h.ip trivial (fun _ => rfl) fun _ => .done ⟨?_,?_,?_,h.ram⟩
  · change y.pc + 3 = next
    rw [h.ip,a]
  · rw [← h.value,← h.keep 8 (by decide) (by decide)]
    direct_regs [low32,PrepPci.or32X,BitVec.setWidth_setWidth_of_le]
  · apply KeepsRegs.trans (h.keep.mono (d := [0,1,8]) (by simp))
    intro j hj ne
    simp at ne
    direct_regs [PrepPci.or32X,Ne.symm ne.2.2]

def transform (code : List UInt8) (f : Bool → Word → Word × StatusFlags) :=
  Form.alu code 0 1 fun x q => f (oracleBit q) (low32 x.regs[0])

theorem WordAt.immediate (h : WordAt x pc w y) (D : Addr → Prop) (next : Addr)
    (f : Bool → Word → Word × StatusFlags)
    (site : SlotModel.Site pc (transform code f))
    (merge : SlotModel.Site pc₂ (PrepPci.or32X 0x41 0xc0))
    (a : pc + bump code.length = pc₂) (b : pc₂ + 3 = next)
    (result : ∀ af, (f af w).1 = v) :
    Leaf D [pc,pc₂] y (Tests x next (low32 x.regs[8] ||| v)) := by
  refine .issue site h.ip trivial (fun _ => rfl) fun q => ?_
  apply WordAt.merge (x := x) (w := v) _ D next merge b
  refine ⟨?_,?_,?_,h.ram⟩
  · change y.pc + bump code.length = pc₂
    rw [h.ip,a]
  · change low32 (y.put 0 ((f (oracleBit q.oracle) (low32 y.regs[0])).1.setWidth 64))[0] = v
    rw [h.value,result]
    simp [View.put]
  · apply h.keep.trans
    intro j hj ne
    simp at ne
    direct_regs [transform,Ne.symm ne.1]

def cfgField (m : Ram) (j bits : Nat) : Word :=
  low32 ((memLoad m (cfgPtr + bump j) bits).setWidth 64)

theorem WordAt.config (h : WordAt x pc w y) (src : Header D p x) (j : Nat) (next : Addr)
    (load : LoadAt pc code len bits 1 (.base 7 d))
    (diff : SlotModel.Site pc₂ (Form.xor32 0xc8))
    (merge : SlotModel.Site pc₃ (PrepPci.or32X 0x41 0xc0))
    (disp : d.value = bump j) (fit : j + bits/8 ≤ 22)
    (a : pc + bump len = pc₂) (b : pc₂ + 2 = pc₃) (c : pc₃ + 3 = next) :
    Leaf D [pc,pc₂,pc₃] y
      (Tests x next (low32 x.regs[8] ||| (w ^^^ cfgField x.ram j bits))) := by
  have fr := src.config.sub j (bits/8) fit
  rw [← h.ram] at fr
  refine .read load h.ip fr ?_ (.issue diff a trivial (fun _ => rfl) fun _ => ?_)
  · change y.regs[7] + d.value = _
    rw [h.keep 7 (by decide) (by decide),src.cfg,disp]
  apply WordAt.merge (x := x) (w := w ^^^ cfgField x.ram j bits) _ D next merge c
  refine ⟨?_,?_,?_,h.ram⟩
  · change pc + bump len + 2 = pc₃
    rw [a,b]
  · rw [← h.value,← h.ram]
    direct_regs [cfgField,low32,Form.xor32,xor_value,BitVec.setWidth_setWidth_of_le]
  · apply h.keep.trans
    intro k hk ne
    simp at ne
    direct_regs [Form.xor32,Ne.symm ne.1,Ne.symm ne.2]

theorem Tests.extend (h : Tests x pc bad y) (f : Ram → Word)
    (part : Leaf D ps y (Tests y next (low32 y.regs[8] ||| f y.ram))) :
    Leaf D ps y (Tests x next (bad ||| f x.ram)) := by
  rw [h.value,h.ram] at part
  exact part.weaken fun _ g => h.trans g

theorem Header.etherType (src : Header D p x) (ip : x.pc = 0x2075a1) :
    Leaf D [0x2075a1,0x2075a5,0x2075a8,0x2075ac,0x2075ae,0x2075b3] x
      (Tests x 0x2075b6 (low32 x.regs[8] ||| (two x.ram p 12 ^^^ 0x800))) := by
  refine (src.loadTwo ip 12 0x2075ae ip2075a1 ip2075a5 ip2075a8 ip2075ac
    rfl rfl (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  exact h.immediate D 0x2075b6 (fun af v => xorSpec af v 0x800)
    (code := 0x35 :: immBytes 32 0x800) ip2075ae ip2075b3 rfl rfl (fun _ => rfl)

end Kernel.Proofs.Direct.IngressFilter
