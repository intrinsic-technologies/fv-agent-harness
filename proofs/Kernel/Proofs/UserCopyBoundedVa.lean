import Kernel.Proofs.UserCopyBoundedLoop
import Kernel.Proofs.UserMapRunSlotVa

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

bounded_copy_rule UserMap.lookup_return using readOnly
bounded_copy_rule UserMap.load_pte using plain
bounded_copy_rule UserMap.lookup_zero using plain
bounded_copy_rule UserMap.lookup_select using room
bounded_copy_rule UserMap.test_pte using plain
bounded_copy_rule UserMap.Tested.hole using plain
bounded_copy_rule UserMap.Tested.success using plain
bounded_copy_rule UserMap.translate_small_tail using plain
bounded_copy_rule UserMap.check_high using plain
bounded_copy_rule UserMap.calc_index using plain
bounded_copy_rule UserMap.check_limit using plain
bounded_copy_rule UserMap.load_pde using plain
bounded_copy_rule UserMap.HugeEntry.success using plain
bounded_copy_rule UserMap.HugeEntry.finish using plain
bounded_copy_rule UserMap.translate_large_tail using plain

namespace UserMap
open Direct.UserMap (TranslateCaller translateCost Translated Small)
theorem translate_leaf {W : Addr → Prop} {s : Fin 16} {va sp ret : Addr} {x : View}
    (h : TranslateCaller s va sp ret x) (room : Room W sp) :
    Cert W (translateCost x.ram s va) x (Translated s va sp ret x) := by
  by_cases small : Small va
  · rw [translateCost, ite_eq_left small]
    exact (lookup_select h room).bind fun _ a => translate_small_tail h a small
  · rw [translateCost, ite_eq_right small]
    exact (lookup_select h room).bind fun _ a => translate_large_tail h a small
end UserMap

theorem splitRoom {W : Addr → Prop} {s : Addr} (area : Inside (Workspace W) (s-16) 16) :
    Room W s ∧ Room W (s-8) := by
  constructor
  · have eq : s-16+8 = s-8 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    unfold Room
    rw [← eq]
    exact area.sub 8 8 (by decide)
  · have eq : s-8-8 = s-16 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    unfold Room
    rw [eq]
    simpa using area.sub 0 8 (by decide)

end Kernel.Proofs.Direct.SlotModel.Bounded
