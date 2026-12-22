import Kernel.Proofs.SlotStackRandomCore
import Kernel.Proofs.RandomRunSlotControl

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Round Mixing roundPc left localStore Counted rol32X rol32)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {x y : View} {i : Nat}

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.saveCount (hi : i < 10) (h : Round x i y) :
    SCert 1 y (Mixing x (left i) 0x2069b6) := by
  have ip : y.pc = 0x2069b0 := h.ip.trans (by simp [roundPc,Nat.ne_of_lt hi])
  apply SCert.atPc ip
  s_store SlotModel.RandomRun.ip2069b0
    tame (tame_auto SlotModel.RandomRun.ip2069b0 bool_true_rfl mxField_rfl) with []
  · slot_guard [h.bp]
  · in_stack [h.bp]
  apply SCert.done
  rw [h.bp,h.counter]
  refine ⟨⟨rfl,h.sp,h.bp,?_,localStore h.frame (by decide) (by decide)⟩,?_⟩
  · rw [read_past _ _ _ _ _ (by decide)]
    exact h.ptr
  · exact read_back _ 0x123fe0c (left i) (by decide) (by decide)

theorem Local.Kernel.Proofs.Direct.SlotModel.RandomRun.mixTail (h : Counted x i 0x206b17 y) :
    SCert 5 y (Counted x i 0x206b28) := by
  apply SCert.atPc h.ip
  s_step SlotModel.RandomRun.ip206b17 with [rol32X]
  s_step SlotModel.RandomRun.ip206b1b with [Direct.PrepMap.add32X]
  s_store SlotModel.RandomRun.ip206b1e
    tame (tame_auto SlotModel.RandomRun.ip206b1e bool_true_rfl mxField_rfl)
    with [Form.store32X,h.bp]
  · slot_guard []
  · in_stack [h.bp]
  s_step SlotModel.RandomRun.ip206b22 with [Direct.PrepCert.Form.xor32X]
  s_step SlotModel.RandomRun.ip206b25 with [rol32]
  apply SCert.done
  refine ⟨⟨rfl,?_,?_,?_,localStore h.frame (by decide) (by decide)⟩,?_⟩
  · simp [h.sp]
  · simp [h.bp]
  · rw [read_past _ _ _ _ _ (by decide)]
    exact h.ptr
  · simp [h.counter]

end Kernel.Proofs.Direct.SlotModel.StackCopy
