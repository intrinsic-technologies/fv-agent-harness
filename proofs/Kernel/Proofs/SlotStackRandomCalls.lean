import Kernel.Proofs.SlotStackRandomControl
import Kernel.Proofs.RandomRunSlotCalls

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Proofs.Direct.RandomRun (AccessCall clamp testEQ GenerationStart CopyCall Clear
  clearExtend atDisp shiftTwo outputNumber)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {x y : View} {i : Nat}

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.accessCall (pc : x.pc = 0x206bcd)
    (sp : x.regs[4] = 0x123fee8) : SCert 10 x (AccessCall x) := by
  apply SCert.atPc pc
  s_step SlotModel.RandomRun.ip206bcd with [sp]
  s_step SlotModel.RandomRun.ip206bd1 with []
  s_step SlotModel.RandomRun.ip206bd4 with []
  s_step SlotModel.RandomRun.ip206bd7 with []
  s_step SlotModel.RandomRun.ip206bda with [sp]
  s_step SlotModel.RandomRun.ip206be1 with []
  s_step SlotModel.RandomRun.ip206be6 with [sp]
  s_step SlotModel.RandomRun.ip206bea with []
  s_step SlotModel.RandomRun.ip206bed with []
  s_call SlotModel.RandomRun.ip206bf2 to 0x205890 return 0x206bf7 with [sp]
  all_goals try (first | (slot_guard [sp]; done) | (decide; done) | (simp [sp]; done) |
    (simp [sp,BitVec.toNat_sub]; omega))
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
    exact clamp _
  · simp
  · simp
  · simp
  · simp
  · simp
    exact clamp _
  · rfl

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.checkLength (pc : x.pc = 0x206c0a)
    (bp : x.regs[5] = 0x123ff10) : SCert 3 x (GenerationStart x) := by
  apply SCert.atPc pc
  s_store SlotModel.RandomRun.ip206c0a
    tame (tame_auto SlotModel.RandomRun.ip206c0a bool_true_rfl mxField_rfl) with [bp]
  · slot_guard [bp]
  · in_stack [bp]
  s_step SlotModel.RandomRun.ip206c0e with [bp]
  s_jcc SlotModel.RandomRun.ip206c11 to 0x206c7b else 0x206c13
  apply SCert.done
  refine ⟨?_,rfl,rfl⟩
  simp [testEQ]

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.copyCall (pc : x.pc = 0x206ce1)
    (sp : x.regs[4] = 0x123fea0) : SCert 4 x (CopyCall x) := by
  apply SCert.atPc pc
  s_step SlotModel.RandomRun.ip206ce1 with []
  s_step SlotModel.RandomRun.ip206ce6 with []
  s_step SlotModel.RandomRun.ip206ce9 with []
  s_call SlotModel.RandomRun.ip206cec to 0x205b90 return 0x206cf1 with [sp]
  all_goals try (first | (slot_guard [sp]; done) | (decide; done) | (simp [sp]; done) |
    (simp [sp,BitVec.toNat_sub]; omega))
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.clearWord (hi : i < 16) (h : Clear x i y) :
    SCert 4 y (Clear x (i+1)) := by
  have pc : y.pc = 0x206cd0 := h.pc.trans (ite_eq_right (by omega))
  have a : (0x123ff10 : Addr) + bump (4*i) + 0xffffffffffffff90#64 =
      0x123fea0 + bump (4*i) := atDisp _ _ _
  have num := outputNumber hi
  have dst : Inside Workspace (0x123fea0 + bump (4*i)) 4 := by slot_guard [bump]
  apply SCert.atPc pc
  s_store SlotModel.RandomRun.ip206cd0
    tame (tame_auto SlotModel.RandomRun.ip206cd0 bool_true_rfl mxField_rfl)
    with [SlotModel.RandomRun.storeDword,Direct.RandomRun.storeDword]
  · rw [h.index,h.bp,shiftTwo,a]; exact dst
  · rw [h.index,h.bp,shiftTwo,a]
    exact InStack.store (by omega) (by omega)
  s_step SlotModel.RandomRun.ip206cd8 with [h.index,bump_next]
  s_step SlotModel.RandomRun.ip206cdb with []
  s_jcc SlotModel.RandomRun.ip206cdf to 0x206cd0 else 0x206ce1
  apply SCert.done
  simp only [h.bp,shiftTwo,a]
  refine ⟨?_,?_,?_,?_,?_,clearExtend hi h,?_⟩
  · exact bump_branch (limit := 16) (i+1) hi (by decide) 0x206cd0 0x206ce1
  · simp
  · simp [h.bp]
  · simp [h.user]
  · intro j hj keep
    have ne : 0 ≠ j := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs j hj keep
  · exact Frame.afterWrite _ _ _ h.frame (by omega) fun _ out lo up =>
      out (by unfold Window; omega)

end Kernel.Proofs.Direct.SlotModel.StackCopy
