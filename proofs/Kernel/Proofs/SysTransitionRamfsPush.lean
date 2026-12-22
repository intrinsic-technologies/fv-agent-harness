import Kernel.Proofs.SysTransitionRamfsStack
import Kernel.Proofs.SlotStackEntry

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open _root_.Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.FsRun.Read
open _root_.Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {x : View} {s : Addr}

theorem push (pc : x.pc = 0x203380) (sp : x.regs[4] = s+72) (st : FsRun.Read.Stack s) :
    StackCopy.SCert 9 x (FsRun.Read.Pushed x s) := by
  have lo := st.lo
  have hi := st.hi
  apply SCert.atPc pc
  s_store ip203380 tame (tame_pc (by decide) mxField_rfl) with [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 64 8 (by decide)
  · in_stack [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_step ip203381 with [BitVec.add_assoc]
  s_store ip203384 tame (tame_auto ip203384 bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 56 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip203386 tame (tame_auto ip203386 bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 48 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip203388 tame (tame_auto ip203388 bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 40 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip20338a tame (tame_auto ip20338a bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 32 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip20338c tame (tame_auto ip20338c bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 24 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip20338d tame (tame_auto ip20338d bool_true_rfl mxField_rfl) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact st.area.sub 16 8 (by decide)
  · in_stack [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  s_store ip20338e tame (tame_auto ip20338e bool_true_rfl mxField_rfl) with [BitVec.add_assoc]
  · exact st.area.sub 16 8 (by decide)
  · in_stack [BitVec.add_assoc]
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read FsRun.Read.open_file
end Kernel.Proofs.Direct.SlotModel.StackCopy
