import Kernel.Proofs.UserMapRunTranslate

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem ip207c2c : Site 0x207c2c (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207c2d : Site 0x207c2d Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip207ced : Site 0x207ced (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cef : Site 0x207cef (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cf0 : Site 0x207cf0 Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

theorem ip207cfd : Site 0x207cfd (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip207cfe : Site 0x207cfe Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

variable {s : Fin 16} {va sp ret : Addr} {x y : View}

theorem Lookup.top (h : Lookup s va sp ret x) : Inside Inputs sp 8 := by
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega,fun p lo hi => .inl (by unfold Workspace; omega)⟩

theorem lookup_return {ip : Addr} (pop : Site ip (Form.pop 0x5d))
    (last : Site (ip+1) Form.ret) (h : Lookup s va sp ret x) (e : LookupFrame sp x y)
    (pc : y.pc = ip) (result : y.regs[0] = translatePA x.ram s va) :
    Cert 2 y (Translated s va sp ret x) := by
  have old : memLoad y.ram (sp-8#64) 64 = x.regs[5] := by rw [e.mem,word64_at]
  have get : memLoad y.ram sp 64 = ret := ((e.frame h).load h.retArea).trans h.fetch
  apply Cert.atPc pc
  direct_step pop
  · rw [e.rsp]; exact h.stack.mono fun _ => .inl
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

theorem lookup_zero (h : Lookup s va sp ret x) (e : LookupFrame sp x y)
    (pc : y.pc = 0x207ced) (zero : translatePA x.ram s va = 0) :
    Cert 3 y (Translated s va sp ret x) := by
  apply Cert.atPc pc
  direct_step ip207ced
  refine lookup_return ip207cef ip207cf0 h ⟨?_,?_,e.mem⟩ rfl ?_
  · simpa using e.rsp
  · intro j hj free
    have eq := e.regs j hj free
    simp at free
    simp (disch := omega) [eq]
  · simp [zero,Form.xor_self]

end Kernel.Proofs.Direct.UserMap
