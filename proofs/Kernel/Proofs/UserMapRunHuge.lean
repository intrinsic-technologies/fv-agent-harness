import Kernel.Proofs.UserMapRunHugeLoad
import Kernel.Proofs.UserMapRunHugeMath
import Kernel.Proofs.UserMapRunMasks
import Kernel.Proofs.UserMapRunResultSites

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem HugeEntry.success (a : HugeEntry s va sp x y) (h : TranslateCaller s va sp ret x)
    (large : Large s va) (m : LargeMapped x.ram s va) : Cert 17 y (Translated s va sp ret x) := by
  have pc : y.pc = 0x207cbb := a.pc.trans (ite_eq_right m.present)
  have full : y.regs[7] = largeBase s va ||| 0xe7#64 := a.full.trans m.read
  have decoded : y.regs[7] &&& 0xffffffffff000#64 = largeBase s va := by
    rw [full]; exact large.mask
  have aligned (af : Bool) : condHolds 5#4
      (testSpec af (y.regs[7].setWidth 32) 0x1ff000#32) = false := by
    rw [full]; exact large.aligned af
  apply Cert.atPc pc
  huge_clear []
  reg_step ip207cbd with [test32Imm32]
  direct_jcc ip207cc3 to 0x207cfd else 0x207cc5
  simp only [aligned,Bool.false_eq_true,↓reduceIte]
  reg_step ip207cc5 with [a.base]
  reg_step ip207ccf with [and64,and_value,decoded]
  huge_lower [a.base]
  simp only [large.lower,Bool.false_eq_true,↓reduceIte]
  huge_upper [a.base,a.size]
  simp only [large.upper,↓reduceIte]
  pde_result [a.addr,PrepMemory.andImm32,and_value]
  refine lookup_return ip207cfd ip207cfe h.toLookup ⟨?_,?_,a.mem⟩ rfl ?_
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · rw [translatePA,ite_eq_right large.not_small,ite_eq_left large,ite_eq_right m.present]
    simpa [Form.or_value] using large.combine

theorem HugeEntry.finish (a : HugeEntry s va sp x y) (h : TranslateCaller s va sp ret x)
    (large : Large s va) :
    Cert (if memLoad x.ram (pde s va) 64 = 0 then 3 else 17) y (Translated s va sp ret x) := by
  rcases large.cases h.tree with empty | full
  · rw [ite_eq_left empty]
    refine lookup_zero h.toLookup a.toLookupFrame (a.pc.trans (ite_eq_left empty)) ?_
    rw [translatePA,ite_eq_right large.not_small,ite_eq_left large,ite_eq_left empty]
  · rw [ite_eq_right full.present]
    exact a.success h large full

theorem translate_large_tail (h : TranslateCaller s va sp ret x)
    (a : Selected s va sp x y) (big : ¬ Small va) :
    Cert (largeTail x.ram s va) y (Translated s va sp ret x) := by
  unfold largeTail
  refine (check_high a big).bind fun _ c => ?_
  by_cases early : va.toNat < hugeVaBase
  · rw [ite_eq_left early]
    have no : ¬ Large s va := fun l => Nat.not_lt_of_le l.1 early
    refine lookup_zero h.toLookup c.toLookupFrame (c.pc.trans (ite_eq_left early)) ?_
    rw [translatePA,ite_eq_right big,ite_eq_right no]
  rw [ite_eq_right early]
  refine (calc_index c (Nat.le_of_not_lt early)).bind fun _ i => ?_
  refine (check_limit i).bind fun _ l => ?_
  by_cases fits : largeIndex va < UserImage.hugePages s
  · rw [ite_eq_left fits]
    have large : Large s va := ⟨Nat.le_of_not_lt early,fits⟩
    exact (load_pde h l large).bind fun _ r => r.finish h large
  · rw [ite_eq_right fits]
    have no : ¬ Large s va := fun q => fits q.2
    refine lookup_zero h.toLookup l.toLookupFrame (l.pc.trans (ite_eq_right fits)) ?_
    rw [translatePA,ite_eq_right big,ite_eq_right no]

end Kernel.Proofs.Direct.UserMap
