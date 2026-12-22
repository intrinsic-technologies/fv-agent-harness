import Kernel.Proofs.UserCopyRunBootCall

namespace Kernel.Proofs.Direct.UserCopy.Boot.Map
open Kernel.Proofs.Direct.UserMap
open NicExec (GuardCert SafeJournal)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {va sp ret : Addr} {x : View}

theorem lookup_select (h : TranslateCaller s va sp ret x) :
    GuardCert 9 x (Selected s va sp x) := by
  have low : (x.regs[7].setWidth 32).setWidth 64 = bump s.val := by
    rw [h.index,UserImage.slot_cast]
  have stack := h.stack
  have baseIn := field_inputs (a := 0x20d020#64) s (by decide) (by decide)
  have sizeIn := UserImage.size_input s
  have data := h.layout.frame (h.save_frame.mono h.data)
  have base : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d020#64 + BitVec.ofNat 64 (8*s.val)) 64 = c6iMetalLayout.slotBase s :=
    (data.base s).read
  have size : memLoad (memStore x.ram (sp-8#64) x.regs[5])
      (0x20d0a0#64 + BitVec.ofNat 64 (8*s.val)) 64 = bump (c6iMetalLayout.slotSize s) :=
    (data.size s).read
  apply GuardCert.atPc h.pc
  refine GuardCert.issue ip207b90 rfl ?_ (fun _ => ?_) (fun _ => ?_)
  · direct_normalize
    rw [h.rsp]; exact stack
  · change SafeJournal (Write.store (x.regs[4]-8#64) x.regs[5]).journal
    rw [h.rsp]
    have := h.save
    have := h.lo
    have := h.hi
    apply SafeJournal.store <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  direct_normalize
  journal_direct_step ip207b91 with []
  journal_reg_step ip207b94 with [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  journal_read_step ip207b96 with [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  · direct_guard [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  journal_read_step ip207b9e with [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  · direct_guard [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  journal_direct_step ip207ba6 with []
  journal_reg_step ip207ba9 with [h.rsp,h.arg,low,base_address,UserImage.size_address,base,size]
  journal_direct_step ip207bad with []
  journal_direct_jcc ip207bb1 to 0x207c2e else 0x207bb3
  apply GuardCert.done
  refine ⟨⟨⟨?_,?_,rfl⟩,?_,?_,?_⟩,?_,?_⟩
  · simp
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp
  · simp
  · simpa using h.arg
  · exact small_branch va
  · simp

usercopy_read UserMap.lookup_zero
usercopy_read UserMap.load_pte
usercopy_read UserMap.test_pte
usercopy_read UserMap.Tested.success
usercopy_read UserMap.translate_small_tail
usercopy_read UserMap.check_high
usercopy_read UserMap.calc_index
usercopy_read UserMap.check_limit
usercopy_read UserMap.HugeEntry.finish
usercopy_read UserMap.translate_large_tail
usercopy_read UserMap.translate_leaf

end Kernel.Proofs.Direct.UserCopy.Boot.Map

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.Map.lookup_select
boundary_direction UserCopy.Boot.Map.lookup_zero
boundary_direction UserCopy.Boot.Map.load_pte
boundary_direction UserCopy.Boot.Map.test_pte
boundary_direction UserCopy.Boot.Map.Tested.success
boundary_direction UserCopy.Boot.Map.translate_small_tail
boundary_direction UserCopy.Boot.Map.check_high
boundary_direction UserCopy.Boot.Map.calc_index
boundary_direction UserCopy.Boot.Map.check_limit
boundary_direction UserCopy.Boot.Map.HugeEntry.finish
boundary_direction UserCopy.Boot.Map.translate_large_tail
boundary_direction UserCopy.Boot.Map.translate_leaf

end Kernel.Proofs.Direct.LoaderBoundary.Direction
