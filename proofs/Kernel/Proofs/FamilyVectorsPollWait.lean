import Kernel.Proofs.FamilyVectorsPollFront

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.check_timeout
stack_read Borrow.Poll.check_ready
stack_read Borrow.Poll.check_clock
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem LeafMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x : View}

theorem NanoTime.entryK (h : NanoTime.Caller s ret x) : SCert 3 x (Direct.NanoTime.AtRead s x) := by
  have low : Inside Workspace s 8 :=
    ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have := h.lo
  have := h.hi
  have push : x.regs[4]-8#64 = s+8#64 := by
    rw [h.sp,show s+16 = s+8#64+8#64 from (BitVec.add_assoc s 8 8).symm,BitVec.add_sub_cancel]
  have n8 : (s+8#64).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  apply SCert.atPc h.pc
  s_store NanoTime.ip206d60 tame (tame_pc (by decide) mxField_rfl) with [push]
  · exact h.stack.sub 8 8 (by decide)
  · in_stack [n8]
  s_step NanoTime.ip206d61 with []
  s_call NanoTime.ip206d64 to 0x2074f0 return 0x206d69 with [push,BitVec.add_sub_cancel]
  · first | exact low | simpa [push,BitVec.add_sub_cancel] using low
  · first | omega | (simp [push,BitVec.add_sub_cancel]; omega)
  · first | omega | (simp [push,BitVec.add_sub_cancel]; omega)
  apply SCert.done
  try simp [push,BitVec.add_sub_cancel]
  refine ⟨rfl,?_,?_,rfl,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.SlotModel
