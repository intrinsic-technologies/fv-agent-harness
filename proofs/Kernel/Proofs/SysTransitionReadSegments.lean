import Kernel.Proofs.SysTransitionReadDescriptor
import Kernel.Proofs.PrepQuietReadSecure

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open _root_.Kernel.Proofs.Direct.SlotModel.SysRead
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {s : Addr} {x y : View} {file : Bool}

theorem send (st : SysRead.Stack s) (pc : x.pc = copyPC file) (sp : x.regs[4] = s) :
    StackCopy.SCert 1 x (SysRead.Sent file s x) := by
  have room : Inside Workspace (s-8) 8 := st.below 8 (by decide)
  have e8 : (s-8).toNat = s.toNat-8 := st.sub_nat 8 (by decide)
  have lo := st.lo
  have hi := st.hi
  have b1 : 0x1220000 ≤ (s-8).toNat := by omega
  have b2 : (s-8).toNat + 8 ≤ 0x1240000 := by omega
  apply StackCopy.SCert.atPc pc
  cases file
  case' false =>
    refine StackCopy.Rules.callAt ip20263e 0x205b90 0x202643 (by decide) rfl (by decide) rfl
      ?_ ?_ ?_ ?_
    · simpa [View.sp,View.reg,sp] using room
    · simpa [View.sp,View.reg,sp] using b1
    · simpa [View.sp,View.reg,sp] using b2
  case' true =>
    refine StackCopy.Rules.callAt ip2026e2 0x205b90 0x2026e7 (by decide) rfl (by decide) rfl
      ?_ ?_ ?_ ?_
    · simpa [View.sp,View.reg,sp] using room
    · simpa [View.sp,View.reg,sp] using b1
    · simpa [View.sp,View.reg,sp] using b2
  all_goals
    apply StackCopy.SCert.done
    refine ⟨rfl,?_,?_,?_⟩
    · simp [View.put,View.sp,View.reg,sp]
    · intro k hk free
      have ne : 4 ≠ k := fun e => free (by simp [e])
      simp [View.put,ne]
    · simp [View.sp,View.reg,sp,copyRet]

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read SysRead.Buffered.fault
stack_read SysRead.early
stack_read SysRead.Guarded.rejected
stack_read SysRead.test_copy
stack_read SysRead.write_only
stack_read SysRead.before_file
stack_read SysRead.before_pipe
stack_read SysRead.probe
stack_read SysRead.FetchedFile.args
stack_read SysRead.missing
stack_read SysRead.directory
stack_read SysRead.invalid
stack_read SysRead.Probe.empty
end Kernel.Proofs.Direct.SlotModel.StackCopy
