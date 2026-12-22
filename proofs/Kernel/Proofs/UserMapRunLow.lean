import Kernel.Proofs.UserMapRunPresent
import Kernel.Proofs.UserMapRunSmallMath
import Kernel.Proofs.UserMapRunResultSites
import Kernel.Proofs.UserMapRunMasks

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem Tested.success (a : Tested s va sp x y) (h : TranslateCaller s va sp ret x)
    (small : Small va) (m : Mapped x.ram s va) : Cert 13 y (Translated s va sp ret x) := by
  have pc : y.pc = 0x207c00 := a.pc.trans (ite_eq_right m.present)
  have full : y.regs[0] = frameBase s va ||| 0x67#64 := a.full.trans m.read
  have decoded : y.regs[0] &&& 0xffffffffff000#64 = frameBase s va := by
    rw [full]; exact small.mask s
  apply Cert.atPc pc
  pte_mask [decoded]
  reg_step ip207c0a with [and64,and_value,decoded]
  pte_result [a.size,a.base,a.addr,PrepMemory.andImm32,and_value,small.upper,small.lower]
  refine lookup_return ip207c2c ip207c2d h.toLookup ⟨?_,?_,a.mem⟩ rfl ?_
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa [m.translate small] using small.combine s

theorem translate_small_tail (h : TranslateCaller s va sp ret x)
    (a : Selected s va sp x y) (small : Small va) :
    Cert (smallTail x.ram s va) y (Translated s va sp ret x) := by
  unfold smallTail
  refine (load_pte h a small).bind fun _ l => ?_
  refine (test_pte h l small).bind fun _ t => ?_
  rcases h.tree.leaf4K (dir va) (idx va) small.dir_lt with hole | present
  · have empty : memLoad x.ram (pte s va) 64 = 0 := hole.read
    rw [ite_eq_left empty]
    exact t.hole h small empty
  · have m : Mapped x.ram s va := present
    rw [ite_eq_right m.present]
    exact t.success h small m

theorem translate_small (h : TranslateCaller s va sp ret x) (small : Small va) :
    Cert (translateCost x.ram s va) x (Translated s va sp ret x) := by
  rw [translateCost,ite_eq_left small]
  exact (lookup_select h).bind fun _ a => translate_small_tail h a small

theorem va_small (h : VaCaller s va sp ret x) (small : Small va) :
    Cert (8 + translateCost x.ram s va) x (Translated s va sp ret x) := by
  refine (va_wrapper h).bind fun _ w => ?_
  rw [← (translate_frame va (w.frame.mono h.pages)).2]
  exact (translate_small w.toTranslateCaller small).weaken fun _ r => w.finish h r

theorem va_mapped (h : VaCaller s va sp ret x) (small : Small va) (m : Mapped x.ram s va) :
    Cert 46 x (fun y => Translated s va sp ret x y ∧
      y.regs[0] = c6iMetalLayout.slotBase s + (va-0x100000000)) := by
  have eq : 8 + translateCost x.ram s va = 46 := by
    rw [translateCost,ite_eq_left small,smallTail,ite_eq_right m.present]
  rw [← eq]
  exact (va_small h small).weaken fun _ r => ⟨r,r.mapped m small⟩

theorem boot_roles_va (h : VaCaller 0 0x103ef0000 0x123ffc8 0x20812c x)
    (m : Mapped x.ram 0 0x103ef0000) :
    Cert 46 x (fun y => Translated 0 0x103ef0000 0x123ffc8 0x20812c x y ∧
      y.regs[0] = Kernel.Spec.PageTable.privatePage.base) :=
  (va_mapped h (by decide) m).weaken fun _ r => ⟨r.1,r.1.startup m⟩

end Kernel.Proofs.Direct.UserMap
