import Kernel.Proofs.NanoTimeSlotSample
import Kernel.Proofs.NanoTimeDelivered
import Kernel.Proofs.NicAdminMacTrackRxCheck
import Kernel.Proofs.SlotStackRip

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

stack_read NanoTime.Sys.select

variable {s tick : Addr} {x y : View}

theorem Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.enter (stack : Direct.NanoTime.Sys.Stack s)
    (ip : x.pc = 0x206da0) (sp : x.regs[4] = s+64) (valid : x.regs[6].toNat ≤ 1) :
    SCert 13 x (Direct.NanoTime.Sys.Entered s x) := by
  have lo := stack.lo
  have hi := stack.hi
  have n32 : (s+32).toNat = s.toNat+32 := addr_sum _ 32 (by omega)
  have n40 : (s+40).toNat = s.toNat+40 := addr_sum _ 40 (by omega)
  have n48 : (s+48).toNat = s.toNat+48 := addr_sum _ 48 (by omega)
  have n56 : (s+56).toNat = s.toNat+56 := addr_sum _ 56 (by omega)
  refine (Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.select ip).bind (m := 10) ?_
  rintro _ rfl
  simp only [Direct.NanoTime.Sys.checked,ite_eq_right (Nat.not_lt.mpr valid)]
  s_store SlotModel.NanoTime.Sys.ip206db1
    tame (tame_pc (by decide) mxField_rfl)
    with [Form.push,shortReg,sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 56 8 (by decide)
  · in_stack [n56]
  s_step SlotModel.NanoTime.Sys.ip206db2 with []
  s_store SlotModel.NanoTime.Sys.ip206db5
    tame (tame_auto SlotModel.NanoTime.Sys.ip206db5 bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 48 8 (by decide)
  · in_stack [n48]
  s_store SlotModel.NanoTime.Sys.ip206db7
    tame (tame_auto SlotModel.NanoTime.Sys.ip206db7 bool_true_rfl mxField_rfl)
    with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 40 8 (by decide)
  · in_stack [n40]
  s_store SlotModel.NanoTime.Sys.ip206db9
    tame (tame_auto SlotModel.NanoTime.Sys.ip206db9 bool_true_rfl mxField_rfl)
    with [Form.push,shortReg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 32 8 (by decide)
  · in_stack [n32]
  s_step SlotModel.NanoTime.Sys.ip206dba with
    [Form.subImm8,Form.sub_value,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_step SlotModel.NanoTime.Sys.ip206dbe with []
  s_step SlotModel.NanoTime.Sys.ip206dc1 with []
  s_step SlotModel.NanoTime.Sys.ip206dc4 with []
  s_call SlotModel.NanoTime.Sys.ip206dc7 to 0x2074f0 return 0x206dcc with [BitVec.add_sub_cancel]
  all_goals try (first | (exact SlotModel.NanoTime.Sys.Stack.low stack; done) | (omega; done) | (simp only [BitVec.add_sub_cancel]; exact SlotModel.NanoTime.Sys.Stack.low stack; done) | (decide; done) | (simp [BitVec.add_sub_cancel]; done) | (simp [BitVec.add_sub_cancel]; omega))
  apply SCert.done
  try simp only [BitVec.add_sub_cancel]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

theorem Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.store (stack : Direct.NanoTime.Sys.Stack s)
    (h : Direct.NanoTime.Sys.Parts s x tick y) :
    SCert 6 y (Direct.NanoTime.Sys.Stored s x tick) := by
  have lo := stack.lo
  have hi := stack.hi
  have n16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  have n24 : (s+24).toNat = s.toNat+24 := addr_sum _ 24 (by omega)
  apply SCert.atPc h.pc
  s_store SlotModel.NanoTime.Sys.ip206e10
    tame (tame_auto SlotModel.NanoTime.Sys.ip206e10 bool_true_rfl mxField_rfl)
    with [Form.store64,h.bp,h.dx,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 16 8 (by decide)
  · in_stack [n16]
  s_step SlotModel.NanoTime.Sys.ip206e14 with [Form.mulImm32,Form.mul_value,h.dx]
  s_step SlotModel.NanoTime.Sys.ip206e1b with [UserMap.sub64,UserMap.sub_value,h.cx]
  s_store SlotModel.NanoTime.Sys.ip206e1e
    tame (tame_auto SlotModel.NanoTime.Sys.ip206e1e bool_true_rfl mxField_rfl)
    with [Form.store64,h.bp,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 24 8 (by decide)
  · in_stack [n24]
  s_step SlotModel.NanoTime.Sys.ip206e22 with [h.r15]
  s_jcc SlotModel.NanoTime.Sys.ip206e25 to 0x206e32 else 0x206e27
  apply SCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.bx
  · simpa using h.r14
  · simpa using h.regs 12 (by decide) (by decide)
  · simpa using h.regs 13 (by decide) (by decide)
  · simp
    exact Direct.NanoTime.Sys.nonzero_branch _ _
  · simpa [Direct.NanoTime.Sys.sec] using h.dx
  · simp only [h.ram,Direct.NanoTime.Sys.baseRam,Direct.NanoTime.Sys.sec,Direct.NanoTime.Sys.nsec]
    exact congrArg (memStore _ (s+24)) (Direct.NanoTime.subSeconds (Direct.NanoTime.Sys.ns x tick))

theorem Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.storeEpoch
    (stack : Direct.NanoTime.Sys.Stack s) (pc : y.pc = 0x206e2e) (bp : y.regs[5] = s+56) :
    SCert 1 y (fun z => z.pc = 0x206e32 ∧ z.regs = y.regs ∧
      z.ram = memStore y.ram (s+16) y.regs[2]) := by
  have lo := stack.lo
  have hi := stack.hi
  have n16 : (s+16).toNat = s.toNat+16 := addr_sum _ 16 (by omega)
  apply SCert.atPc pc
  s_store SlotModel.NanoTime.Sys.ip206e2e
    tame (tame_auto SlotModel.NanoTime.Sys.ip206e2e bool_true_rfl mxField_rfl)
    with [Form.store64,bp,BitVec.add_assoc]
  · exact (SlotModel.NanoTime.Sys.Stack.area stack).sub 16 8 (by decide)
  · in_stack [n16]
  exact .done ⟨rfl,rfl,rfl⟩

theorem Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.call_copy
    (stack : Direct.NanoTime.Sys.Stack s) (h : Direct.NanoTime.Sys.Adjusted s x tick y) :
    SCert 5 y (Direct.NanoTime.Sys.AtCopy s x tick) := by
  have lo := stack.lo
  have hi := stack.hi
  have off : y.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel s 8
  apply SCert.atPc h.pc
  s_step SlotModel.NanoTime.Sys.ip206e32 with [h.bp,BitVec.add_assoc]
  s_step SlotModel.NanoTime.Sys.ip206e36 with []
  s_step SlotModel.NanoTime.Sys.ip206e3b with []
  s_step SlotModel.NanoTime.Sys.ip206e3e with []
  s_call SlotModel.NanoTime.Sys.ip206e41 to 0x205b90 return 0x206e46 with [off]
  all_goals try (first | (exact SlotModel.NanoTime.Sys.Stack.low stack; done) | (omega; done) | (rw [off]; exact SlotModel.NanoTime.Sys.Stack.low stack; done) | (simp only [off]; exact SlotModel.NanoTime.Sys.Stack.low stack; done) | (decide; done) | (simp [off]; done) | (simp [off]; omega))
  apply SCert.done
  simp only [h.ram]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simpa using h.r14
  · simpa using h.bx
  · simp
  · simp
  · simpa using h.r12
  · simpa using h.r13

stack_read NanoTime.Sys.afterStamp

stack_read NanoTime.Sys.Request.deliver
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.enter
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.afterStamp
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.Request.deliver
end Kernel.Proofs.Direct.SlotModel.StackCopy
