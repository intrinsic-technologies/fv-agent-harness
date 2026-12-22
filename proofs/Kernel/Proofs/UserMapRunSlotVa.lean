import Kernel.Proofs.UserMapRunSlotVaSites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserMap
open Kernel.Proofs.Direct.UserMap (Lookup VaCaller Wrapped sub64 sub_value imul32Imm32 imul_value proc_slot32 LookupFrame Translated translatePA TranslateCaller Selected Small pte Loaded base_address)
variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem Lookup.stack (h : Lookup s va sp ret x) : Inside Workspace (sp-8#64) 8 := by
  have := h.lo
  have := h.hi
  have := h.save
  exact ⟨by omega,by omega,fun p lo hi => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem lookup_return {ip : Addr} (pop : Site ip (Form.pop 0x5d))
    (last : Site (ip+1) Form.ret) (h : Lookup s va sp ret x) (e : LookupFrame sp x y)
    (pc : y.pc = ip) (result : y.regs[0] = translatePA x.ram s va) :
    Cert 2 y (Translated s va sp ret x) := by
  have old : memLoad y.ram (sp-8#64) 64 = x.regs[5] := by rw [e.mem,word64_at]
  have get : memLoad y.ram sp 64 = ret := ((e.frame h).load h.retArea).trans h.fetch
  apply Cert.atPc pc
  slot_step pop with []
  · rw [e.rsp]; exact (Lookup.stack h).mono fun _ => Workspace.input
  refine Cert.retTo last ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,e.rsp,BitVec.sub_add_cancel] using h.top
  · simpa [View.sp,View.reg,e.rsp,BitVec.sub_add_cancel] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,e.frame h⟩
  · simp [View.put,View.sp,View.reg,e.rsp,BitVec.sub_add_cancel]
  · simpa [View.put] using result
  · intro j hj free
    by_cases bp : j = 5
    · subst j; simp [View.put,e.rsp,old]
    simp at free
    simp (disch := omega) [View.put]
    exact e.regs j hj (by simp; omega)

theorem va_wrapper (h : VaCaller s va sp ret x) : Cert 8 x (Wrapped s va sp ret x) := by
  have st := Lookup.stack h.toLookup
  have inp : Inside Inputs (sp-8#64) 8 := st.mono fun _ => Workspace.input
  apply Cert.atPc h.pc
  slot_step ip2056b0 with []
  · rw [h.rsp]; exact st
  slot_step ip2056b1 with []
  slot_step ip2056b4 with []
  slot_step ip2056b9 with [h.rsp,h.proc,sub64,sub_value]
  slot_step ip2056bc with [h.rsp]
  slot_step ip2056c0 with [imul32Imm32,imul_value,proc_slot32]
  slot_step ip2056c6 with []
  · exact inp
  refine Cert.jump ip2056c7 0x207b90 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨h.afterSave ?_ ?_ h.save_frame,rfl,?_⟩,?_,h.save_frame⟩
  · simpa using h.arg
  · simp [BitVec.sub_add_cancel]
  · simp [bump]
  · intro j hj free
    simp at free
    by_cases rbp : j = 5
    · subst j; simp
    by_cases rsp : j = 4
    · subst j; simp [h.rsp,BitVec.sub_add_cancel]
    simp (disch := omega)

theorem load_pte (h : TranslateCaller s va sp ret x) (a : Selected s va sp x y)
    (small : Small va) : Cert 13 y (Loaded s va sp x) := by
  have pc : y.pc = 0x207bb3 := a.pc.trans (ite_eq_left small)
  have input := SlotInit.slot_input s
  have entry : Inside Inputs (pte s va) 8 := (small.pte_write s).mono fun _ => .inl
  have root := a.toLookupFrame.slot h.toLookup
  have rd : memLoad y.ram (pte s va) 64 = memLoad x.ram (pte s va) 64 :=
    (a.tables h.toLookup).load (small.pte_area s)
  have low := SlotInit.high s (p := 3) (by decide)
  simp [SlotMap.table] at low
  apply Cert.atPc pc
  slot_step ip207bb3 with [a.slot,SlotInit.slot_add,root]
  · exact input
  slot_step ip207bbb with [a.addr]
  slot_step ip207bc2 with []
  slot_step ip207bc5 with [low]
  slot_step ip207bc9 with []
  slot_step ip207bd3 with []
  slot_step ip207bd6 with []
  slot_step ip207bd9 with [SlotInit.test_z]
  slot_step ip207bdd with [a.addr]
  slot_step ip207be7 with [a.addr]
  slot_step ip207bea with []
  slot_step ip207bee with [small.pte_addr,rd]
  · exact entry
  slot_step ip207bf2 with []
  apply Cert.done
  refine ⟨⟨⟨?_,?_,a.mem⟩,?_,?_,?_⟩,rfl,?_,?_⟩
  · simpa using a.rsp
  · intro j hj free
    have eq := a.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simpa using a.base
  · simpa using a.size
  · simpa using a.addr
  · simp
  · simp

end UserMap

slot_rule UserMap.lookup_zero
slot_rule UserMap.lookup_select
slot_rule UserMap.test_pte
slot_rule UserMap.Tested.hole
slot_rule UserMap.Tested.success
slot_rule UserMap.translate_small_tail
slot_rule UserMap.translate_small
slot_rule UserMap.va_small
slot_rule UserMap.va_mapped
slot_rule UserMap.check_high
slot_rule UserMap.calc_index
slot_rule UserMap.check_limit
slot_rule UserMap.load_pde
slot_rule UserMap.HugeEntry.success
slot_rule UserMap.HugeEntry.finish
slot_rule UserMap.translate_large_tail
slot_rule UserMap.translate_leaf

end Kernel.Proofs.Direct.SlotModel
