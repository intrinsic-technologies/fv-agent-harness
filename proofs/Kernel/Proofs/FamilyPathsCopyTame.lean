import Kernel.Proofs.SlotStackCopy
import Kernel.Proofs.FsRunResolveResult

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem Local.Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.push {x : View} {s : Addr}
    (pc : x.pc = 0x203f10) (sp : x.regs[4] = s+184) (st : FsRun.Resolve.Stack s) :
    SCert 8 x (FsRun.Resolve.Pushed x s) := by
  have lo := st.lo
  have hi := st.hi
  have n176 : (s+176).toNat = s.toNat+176 := addr_sum _ 176 (by omega)
  have n168 : (s+168).toNat = s.toNat+168 := addr_sum _ 168 (by omega)
  have n160 : (s+160).toNat = s.toNat+160 := addr_sum _ 160 (by omega)
  have n152 : (s+152).toNat = s.toNat+152 := addr_sum _ 152 (by omega)
  have n144 : (s+144).toNat = s.toNat+144 := addr_sum _ 144 (by omega)
  have n136 : (s+136).toNat = s.toNat+136 := addr_sum _ 136 (by omega)
  apply SCert.atPc pc
  s_store FsRun.Resolve.ip203f10 tame (tame_pc (by decide) mxField_rfl)
    with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 176 8 (by decide)
  · in_stack [n176]
  s_step FsRun.Resolve.ip203f11 with [BitVec.add_assoc]
  s_store FsRun.Resolve.ip203f14 tame (tame_auto FsRun.Resolve.ip203f14 bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 168 8 (by decide)
  · in_stack [n168]
  s_store FsRun.Resolve.ip203f16 tame (tame_auto FsRun.Resolve.ip203f16 bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 160 8 (by decide)
  · in_stack [n160]
  s_store FsRun.Resolve.ip203f18 tame (tame_auto FsRun.Resolve.ip203f18 bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 152 8 (by decide)
  · in_stack [n152]
  s_store FsRun.Resolve.ip203f1a tame (tame_auto FsRun.Resolve.ip203f1a bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 144 8 (by decide)
  · in_stack [n144]
  s_store FsRun.Resolve.ip203f1c tame (tame_auto FsRun.Resolve.ip203f1c bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 136 8 (by decide)
  · in_stack [n136]
  s_step FsRun.Resolve.ip203f1d with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem Local.Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.call_string {x y : View} {s : Addr}
    (h : FsRun.Resolve.Pushed x s y) (st : FsRun.Resolve.Stack s) :
    SCert 9 y (FsRun.Resolve.Called x s) := by
  have lo := st.lo
  have hi := st.hi
  have n96 : (s+96).toNat = s.toNat+96 := addr_sum _ 96 (by omega)
  have r1 := h.rest 1 (by decide) (by decide)
  have r2 := h.rest 2 (by decide) (by decide)
  have r6 := h.rest 6 (by decide) (by decide)
  have r7 := h.rest 7 (by decide) (by decide)
  have r8 := h.rest 8 (by decide) (by decide)
  have r9 := h.rest 9 (by decide) (by decide)
  apply SCert.atPc h.pc
  s_step FsRun.Resolve.ip203f21 with [r9]
  s_step FsRun.Resolve.ip203f24 with [r8]
  s_step FsRun.Resolve.ip203f27 with [r1]
  s_step FsRun.Resolve.ip203f2a with [r2]
  s_step FsRun.Resolve.ip203f2d with [r6]
  s_step FsRun.Resolve.ip203f30 with []
  s_store FsRun.Resolve.ip203f35 tame (tame_auto FsRun.Resolve.ip203f35 bool_true_rfl mxField_rfl)
    with [r7,h.bp,BitVec.add_assoc]
  · exact st.area.sub 96 8 (by decide)
  · in_stack [n96]
  s_step FsRun.Resolve.ip203f39 with []
  s_call FsRun.Resolve.ip203f3c to 0x205db0 return 0x203f41 with [h.sp,BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  · exact st.area.sub 72 8 (by decide)
  · omega
  · omega
  apply SCert.done
  constructor <;> simp [FsRun.Resolve.called,h.ram,h.bp,r7]

stack_read FsRun.Resolve.enter

namespace UserCopy.Str

theorem lookup {i : Fin 16} {s k : Addr} {x y : View} (pc : y.pc = 0x205df0)
    (live : Direct.UserCopy.Str.Live i s k x y) (data : Direct.UserCopy.CallData i s y.ram) :
    SCert 3 y (Direct.UserCopy.Str.Lookup i s k x y) := by
  have stack := SlotModel.UserCopy.CallData.area data
  have move := SlotInit.move_low (k := i.val) (by omega)
  have dlo := data.lo
  have dhi := data.hi
  have dsub := data.sub
  apply SCert.atPc pc
  s_step UserCopy.Str.ip205df0 with [live.va,live.pos]
  s_step UserCopy.Str.ip205df4 with [Direct.PrepCert.Form.move32X,live.slot,move]
  s_call UserCopy.Str.ip205df7 to 0x207b90 return 0x205dfc with [live.sp]
  · slot_guard [live.sp]
  · first | omega | (simp only [live.sp] at *; omega)
  · first | omega | (simp only [live.sp] at *; omega)
  apply SCert.done
  refine ⟨data.invoke rfl ?_ ?_ ?_ ?_ (by decide),?_,?_⟩
  · simp
  · simp [bump]
  · simp
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

end UserCopy.Str

stack_read UserCopy.Str.translate
stack_read UserCopy.Str.begin_loop
stack_read UserCopy.Str.Running.locate
stack_read UserCopy.Str.Located.miss
stack_read UserCopy.Str.Written.nul
stack_read UserCopy.Str.Written.advance
stack_read UserCopy.Str.Written.full
stack_read UserCopy.Str.Written.more
stack_read UserCopy.Str.Caller.returned
stack_read UserCopy.Str.direct_map
stack_read UserCopy.Str.nul

namespace UserCopy.Str
variable {i : Fin 16} {s ret : Addr} {x y : View}

theorem branchK (stack : Inside Workspace s 64) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + 64 ≤ 0x1240000)
    (h : Direct.UserCopy.Pushed Direct.UserCopy.Kind.string.entry (s+8) x y) :
    SCert 5 y (Direct.UserCopy.Str.Start s x) := by
  have area : Inside Workspace s 8 := by simpa using stack.sub 0 8 (by decide)
  have pc : y.pc = 0x205dbd := h.pc
  have off : y.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  have base : y.regs[5] = s+48 := by simpa [BitVec.add_assoc] using h.bp
  have a := h.regs 0 (by decide) (by decide)
  have c := h.regs 1 (by decide) (by decide)
  have d := h.regs 6 (by decide) (by decide)
  have test (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply SCert.atPc pc
  s_store UserCopy.Str.ip205dbd tame (tame_auto UserCopy.Str.ip205dbd bool_true_rfl mxField_rfl)
    with [off]
  · first | exact area | (rw [off]; exact area) | slot_guard [off]
  · in_stack [off]
  s_store UserCopy.Str.ip205dbe tame (tame_auto UserCopy.Str.ip205dbe bool_true_rfl mxField_rfl)
    with [base,BitVec.add_assoc]
  · simpa [base,BitVec.add_assoc] using area
  · in_stack [base,BitVec.add_assoc]
  s_step UserCopy.Str.ip205dc2 with [off,base,BitVec.add_assoc]
  s_step UserCopy.Str.ip205dc9 with [c]
  s_jcc32 UserCopy.Str.ip205dcc to 0x205e64 else 0x205dd2
  apply SCert.done
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [test]
  · simp
  · simp [base]
  · simp
  · intro j hj keep
    simp at keep
    obtain ⟨aa,sp,bp⟩ := keep
    simp [Ne.symm aa,Ne.symm sp]
    exact h.regs _ hj (by simp [sp,bp])
  · simp [Direct.UserCopy.Str.localFrame,h.mem,a,d]

theorem startK (pc : x.pc = 0x205db0) (sp : x.regs[4] = s+56) (stack : Inside Workspace s 64)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 64 ≤ 0x1240000) :
    SCert 12 x (Direct.UserCopy.Str.Start s x) := by
  have sp' : x.regs[4] = (s+8)+48 := by simpa [BitVec.add_assoc] using sp
  have n8 : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  exact (UserCopy.saveK .string pc sp' (stack.sub 8 56 (by decide)) (by omega) (by omega)).bind
    fun _ h => branchK stack lo hi h

end UserCopy.Str

end Kernel.Proofs.Direct.SlotModel.StackCopy
