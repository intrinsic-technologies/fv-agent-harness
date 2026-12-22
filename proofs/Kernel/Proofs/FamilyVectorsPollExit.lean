import Kernel.Proofs.FamilyVectorsPollWait
import Kernel.Proofs.BorrowFormsPollWrite

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
stack_read Borrow.Poll.Scanned.block
stack_read Borrow.Poll.Scanned.before_write
stack_read Borrow.Poll.WriteCall.finish
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {t ret r : Addr} {x y : View}

theorem Scanned.writeEntryK (h : Scanned i t ret r x y) (st : Stack t) (pc : y.pc = 0x20888f)
    (data : Direct.UserMap.LayoutWords x.ram) : SCert 5 y (WriteCall i t r x y) := by
  refine (Local.Kernel.Proofs.Direct.SlotModel.Borrow.Poll.Scanned.before_write h st pc).bind
    (m := 1) fun z p => ?_
  have dest : z.sp-8 = t-352 := by
    change z.regs[4]-8 = _
    rw [p.sp]
    simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have slot : t-424+72 = t-352 := by simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have new := st.call_frame (Frame.refl y.ram) (0x2088a6#64)
  have fr := h.frame.trans (new.mono fun _ hp => hp.1)
  have n352 : (t-352).toNat = t.toNat-352 := st.shift352
  have := st.shift424
  have := st.lo
  have := st.hi
  refine Rules.callAt ip2088a1 0x205b90 0x2088a6 (by decide +kernel) rfl (by decide)
    p.pc (by rw [dest]; exact st.callee) (by rw [dest,n352]; omega) (by rw [dest,n352]; omega) ?_
  rw [dest,p.ram]
  apply SCert.done
  refine ⟨⟨⟨rfl,?_,st.bulk,?_,by decide⟩,?_,?_,?_,st.poll_layout fr data,st.poll_pages fr,
    by omega,by omega⟩,?_,?_,rfl⟩
  · simp [View.put]
    exact slot.symm
  · rw [slot,word64_at]
  all_goals simp [View.put,Direct.UserCopy.Bulk.user,p.di,p.si,p.dx,p.cx,p.ready]

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
