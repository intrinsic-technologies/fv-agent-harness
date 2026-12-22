import Kernel.Proofs.SlotStackEntry
import Kernel.Proofs.PrepQuietReadSecure

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy (Words Pushed saved)
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x : View}

theorem enterS (h : Caller s ret x) (st : Stack s) : SCert 9 x (Entry s x) := by
  have sp : x.regs[4] = s+8+48 := by simpa [BitVec.add_assoc] using h.sp
  have lo := st.lo
  have hi := st.hi
  have e8 : (s+8).toNat = s.toNat + 8 := addr_sum _ 8 (by omega)
  refine SCert.bind (m := 2)
    (StackCopy.UserCopy.saveAtK saveSites (by decide) h.pc sp h.upper (by omega) (by omega)) ?_
  intro y p
  have pc : y.pc = 0x20252d := p.pc
  have ax := p.regs 0 (by decide) (by decide)
  apply SCert.atPc pc
  s_store ip20252d tame (tame_auto ip20252d bool_true_rfl mxField_rfl) with [p.sp,ax,BitVec.add_sub_cancel]
  · simpa [bump] using h.stack.sub 0 8 (by decide)
  · in_stack [p.sp,ax,BitVec.add_sub_cancel]
  s_step ip20252e with []
  apply SCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [ebadf]
  · simpa using p.regs 7 (by decide) (by decide)
  · simpa using p.regs 6 (by decide) (by decide)
  · simpa using p.regs 2 (by decide) (by decide)
  · simpa using p.regs 1 (by decide) (by decide)
  · simp only [p.mem,spill]

end Kernel.Proofs.Direct.SlotModel.SysRead
