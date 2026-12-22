import Kernel.Proofs.HighCopyStackLoop
import Kernel.Proofs.UserMapRunSlotVa

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem UserMap.Lookup.stack {s : Fin 16} {va sp ret : Addr} {x : View}
    (h : Direct.UserMap.Lookup s va sp ret x) : Inside Workspace (sp-8#64) 8 := by
  have := h.lo
  have := h.hi
  have := h.save
  exact ⟨by omega,by omega,fun p lo hi => by unfold Workspace; omega⟩

highcopy_stack_rule UserMap.lookup_return
highcopy_stack_rule UserMap.load_pte
highcopy_stack_rule UserMap.lookup_zero
highcopy_stack_rule UserMap.lookup_select
highcopy_stack_rule UserMap.test_pte
highcopy_stack_rule UserMap.Tested.hole
highcopy_stack_rule UserMap.Tested.success
highcopy_stack_rule UserMap.translate_small_tail
highcopy_stack_rule UserMap.translate_small
highcopy_stack_rule UserMap.check_high
highcopy_stack_rule UserMap.calc_index
highcopy_stack_rule UserMap.check_limit
highcopy_stack_rule UserMap.load_pde
highcopy_stack_rule UserMap.HugeEntry.success
highcopy_stack_rule UserMap.HugeEntry.finish
highcopy_stack_rule UserMap.translate_large_tail
highcopy_stack_rule UserMap.translate_leaf
end Kernel.Proofs.Direct.SlotModel.StackOnly
