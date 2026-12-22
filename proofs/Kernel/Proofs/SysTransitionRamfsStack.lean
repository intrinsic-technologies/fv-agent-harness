import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.FsRunReadPublicCopy
import Kernel.Proofs.FsRunReadAdvance

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open _root_.Kernel.Proofs.Direct.SlotModel.FsRun.Read
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {x y u z : View} {i k : Nat} {s d ret pc src ra target : Addr}

theorem call_inner {disp : BitVec 32} (site : SlotModel.Site pc (SlotModel.Form.call disp))
    (jump : pc+5+disp.signExtend 64 = target) (next : pc+5 = ra)
    (low : target.toNat < 2^30) (st : FsRun.Read.Stack s)
    (h : FsRun.Read.Located x i s ret d k y) (r : FsRun.Read.Prepared x i k y pc src u) :
    StackCopy.SCert 1 u (FsRun.Read.Called x i k s y target src ra) := by
  have off : u.sp-8 = s+8 := by
    change u.regs[4] - 8 = _
    rw [r.regs 4 (by decide) (by decide),h.sp,show s+16 = s+8+8 by
      rw [BitVec.add_assoc]; rfl,BitVec.add_sub_cancel]
  have lo := st.lo
  have hi := st.hi
  have e : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  refine StackCopy.Rules.callAt site target ra jump next low r.pc_eq ?_ ?_ ?_ ?_
  · rw [off]; exact st.inner.sub 8 8 (by decide)
  · rw [off,e]; omega
  · rw [off,e]; omega
  rw [off]
  apply StackCopy.SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [View.put]
  · simpa [View.put] using r.srcReg
  · simpa [View.put] using r.dstReg
  · simpa [View.put] using r.nReg
  · intro j hj free
    simp at free
    have ne : 4 ≠ j := by omega
    simpa [View.put,ne] using r.regs j hj (by simp; omega)
  · rw [r.ram]

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read FsRun.Read.copy_call
stack_read FsRun.Read.fill_call
stack_read FsRun.Read.empty
stack_read FsRun.Read.begin_loop
stack_read FsRun.Read.locate
stack_read FsRun.Read.fill_return
stack_read FsRun.Read.advance
stack_read FsRun.Read.Cursor.end_read
end Kernel.Proofs.Direct.SlotModel.StackCopy
