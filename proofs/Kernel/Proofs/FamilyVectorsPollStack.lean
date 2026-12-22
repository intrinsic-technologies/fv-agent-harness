import Kernel.Proofs.FamilyVectorsPollLoop
import Kernel.Proofs.SlotStackCert

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy (SCert InStack tame_auto mxField_rfl)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {t : Addr} {k : Nat} {y : View}

theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.store
    (st : Stack t) (hk : k < 32) (pc : y.pc = 0x208760) (bp : y.regs[5] = t - 8)
    (idx : y.regs[12] = bump k) :
    SCert 1 y (fun z => z.pc = 0x208769 ∧ z.regs = y.regs ∧
      ∃ v : BitVec 16, z.ram = memStore y.ram (t - 344#64 + bump (8*k + 6)) v) := by
  have a := rev_ea t k
  have a0 := st.arr_nat (8*k + 6) (by omega)
  have := st.lo
  have := st.hi
  refine SCert.issue ip208760 pc ?_ (fun _ => ?_) (tame_auto ip208760 rfl mxField_rfl)
    (fun _ => ?_)
  all_goals try direct_regs [FsRun.Fcntl.store16X,bp,idx,a]
  · exact st.entry hk 6 2 (by decide)
  · exact InStack.store (by rw [a0]; omega) (by rw [a0]; omega)
  · exact .done ⟨by rw [pc] <;> rfl,rfl,_,rfl⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.AtScan.scanAll

end Kernel.Proofs.Direct.SlotModel.StackCopy
