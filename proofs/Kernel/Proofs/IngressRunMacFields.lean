import Kernel.Proofs.IngressRunMac
import Kernel.Proofs.IngressRunReads

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Header (D : Addr → Prop) (p : Addr) (x : View) : Prop where
  frame : Source D x.ram p 54
  config : Source D x.ram cfgPtr 22
  data : x.regs[6] = p
  cfg : x.regs[7] = cfgPtr

variable {D : Addr → Prop} {x y : View} {p pc next : Addr} {bad : Word}
  {id off : Nat} {f : ByteArray}

theorem Header.ofPayload (h : RunService.Payload x.ram id off f) (hid : id < 32)
    (fits : off + f.size ≤ 2048) (lo : 54 ≤ f.size) (present : Present x.ram)
    (data : x.regs[6] = ptr id off) (cfg : x.regs[7] = cfgPtr) :
    Header (RxPost.Buffer id) (ptr id off) x := by
  refine ⟨?_,cfg_source _ present,data,cfg⟩
  have front := (payload_source h hid fits).sub 0 54 (by omega)
  rw [show ptr id off + bump 0 = ptr id off from BitVec.add_zero _] at front
  exact front

theorem Tests.macWord {pc₂ pc₃ pc₄ : Addr}
    {code₁ code₂ : List UInt8} {len₁ len₂ bits : Nat} {d₁ d₂ : Disp}
    (h : Tests x pc bad y) (src : Header D p x) (i j : Nat) (next : Addr)
    (readA : LoadAt pc code₁ len₁ bits 0 (.base 6 d₁))
    (readB : LoadAt pc₂ code₂ len₂ bits 1 (.base 7 d₂))
    (diff : SlotModel.Site pc₃ (Form.xor32 0xc8))
    (merge : SlotModel.Site pc₄ (PrepPci.or32X 0x41 0xc0))
    (da : d₁.value = bump i) (db : d₂.value = bump j)
    (fitA : i+bits/8 ≤ 54) (fitB : j+bits/8 ≤ 22)
    (h1 : pc + bump len₁ = pc₂) (h2 : pc₂ + bump len₂ = pc₃)
    (h3 : pc₃ + 2 = pc₄) (h4 : pc₄ + 3 = next) :
    Leaf D [pc,pc₂,pc₃,pc₄] y
      (Tests x next (bad ||| delta x.ram (p + bump i) (cfgPtr + bump j) bits)) := by
  have fa := src.frame.sub i (bits/8) fitA
  have fb := src.config.sub j (bits/8) fitB
  rw [← h.ram] at fa fb
  have ea : y.regs[6] + d₁.value = p + bump i := by
    rw [h.keep 6 (by decide) (by decide),src.data,da]
  have eb : y.regs[7] + d₂.value = cfgPtr + bump j := by
    rw [h.keep 7 (by decide) (by decide),src.cfg,db]
  have part := macPart readA readB diff merge h.ip h1 h2 h3 h4 fa fb ea eb
  rw [h.ram,h.value] at part
  exact part.weaken fun _ g => h.trans g

def macDiff (m : Ram) (p : Addr) : Word :=
  0 ||| delta m (p + bump 0) (cfgPtr + bump 6) 32 |||
    delta m (p + bump 4) (cfgPtr + bump 10) 16 |||
    delta m (p + bump 6) (cfgPtr + bump 0) 32 |||
    delta m (p + bump 10) (cfgPtr + bump 4) 16

def macPCs : List Addr :=
  [0x207570,0x207573,0x207575,0x207578,0x20757a,0x20757d,0x207581,0x207585,0x207587,
    0x20758a,0x20758d,0x20758f,0x207591,0x207594,0x207598,0x20759c,0x20759e]

theorem macFields (src : Header D p x) (ip : x.pc = 0x207570) :
    Leaf D macPCs x (Tests x 0x2075a1 (macDiff x.ram p)) := by
  refine (clearBad D ip).bind fun _ h => ?_
  refine (h.macWord src 0 6 0x20757d ip207573 ip207575 ip207578 ip20757a
    rfl rfl (by decide) (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  refine (h.macWord src 4 10 0x20758a ip20757d ip207581 ip207585 ip207587
    rfl rfl (by decide) (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  refine (h.macWord src 6 0 0x207594 ip20758a ip20758d ip20758f ip207591
    rfl rfl (by decide) (by decide) rfl rfl rfl rfl).bind fun _ h => ?_
  exact h.macWord src 10 4 0x2075a1 ip207594 ip207598 ip20759c ip20759e
    rfl rfl (by decide) (by decide) rfl rfl rfl rfl

end Kernel.Proofs.Direct.IngressFilter
