import Kernel.Proofs.IngressRunLeaf
import Kernel.Proofs.IngressRunSitesHeader

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Word := BitVec 32
abbrev low32 (v : Addr) := v.setWidth 32

structure Tests (x : View) (pc : Addr) (bad : Word) (y : View) : Prop where
  ip : y.pc = pc
  value : low32 y.regs[8] = bad
  keep : KeepsRegs [0,1,8] x.regs y.regs
  ram : y.ram = x.ram

variable {D : Addr → Prop} {x y z : View} {p pc next : Addr} {n : Nat}
  {a b : Word}

theorem Tests.trans (h : Tests x pc a y) (g : Tests y next b z) :
    Tests x next b z :=
  ⟨g.ip,g.value,h.keep.trans g.keep,g.ram.trans h.ram⟩

theorem xor_value (af : Bool) (x y : Word) : (xorSpec af x y).1 = x ^^^ y := rfl

theorem clearBad (D : Addr → Prop) (ip : x.pc = 0x207570) :
    Leaf D [0x207570] x (Tests x 0x207573 0) := by
  refine .issue ip207570 ip trivial (fun _ => rfl) fun _ => .done ⟨?_,?_,?_,rfl⟩
  · change x.pc + 3 = 0x207573
    rw [ip]
    rfl
  · direct_regs [low32,PrepCert.Form.xor32X]
  · intro j hj ne
    simp at ne
    direct_regs [PrepCert.Form.xor32X,Ne.symm ne.2.2]

def delta (m : Ram) (a b : Addr) (bits : Nat) : Word :=
  low32 ((memLoad m a bits).setWidth 64) ^^^ low32 ((memLoad m b bits).setWidth 64)

theorem macPart {pc₁ pc₂ pc₃ pc₄ : Addr} {code₁ code₂ : List UInt8}
    {len₁ len₂ bits : Nat} {d₁ d₂ : Disp} {a b : Addr}
    (readA : LoadAt pc₁ code₁ len₁ bits 0 (.base 6 d₁))
    (readB : LoadAt pc₂ code₂ len₂ bits 1 (.base 7 d₂))
    (diff : SlotModel.Site pc₃ (Form.xor32 0xc8))
    (merge : SlotModel.Site pc₄ (PrepPci.or32X 0x41 0xc0))
    (ip : x.pc = pc₁) (h1 : pc₁ + bump len₁ = pc₂) (h2 : pc₂ + bump len₂ = pc₃)
    (h3 : pc₃ + 2 = pc₄) (h4 : pc₄ + 3 = next)
    (fa : Source D x.ram a (bits/8)) (fb : Source D x.ram b (bits/8))
    (ea : x.regs[6] + d₁.value = a) (eb : x.regs[7] + d₂.value = b) :
    Leaf D [pc₁,pc₂,pc₃,pc₄] x
      (Tests x next (low32 x.regs[8] ||| delta x.ram a b bits)) := by
  refine .read readA ip fa ea (.read readB h1 fb ?_ ?_)
  · change (x.put 0 _)[7] + d₂.value = b
    simpa [View.put] using eb
  refine .issue diff h2 trivial (fun _ => rfl) fun _ =>
    .issue merge (by change pc₂ + bump len₂ + 2 = pc₄; rw [h2,h3]) trivial (fun _ => rfl) fun _ => .done ⟨?_,?_,?_,rfl⟩
  · change pc₂ + bump len₂ + 2 + 3 = next
    rw [h2,h3,h4]
  · direct_regs [low32,delta,Form.xor32,PrepPci.or32X,xor_value,BitVec.setWidth_setWidth_of_le]
  · intro j hj ne
    simp at ne
    direct_regs [Form.xor32,PrepPci.or32X,Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

end Kernel.Proofs.Direct.IngressFilter
