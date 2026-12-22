import Kernel.Proofs.RandomRunSlotGenerate
import Kernel.Proofs.RandomRunDispatch
import Kernel.Proofs.RandomRunZero

namespace Kernel.Proofs.Direct.SlotModel.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.RandomRun (Caller capped)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure AtAccess (x y : View) : Prop where
  caller : UserCopy.Access.Caller 0x123fe90 0x206bf7 y
  proc : y.regs[7] = x.regs[7]
  user : y.regs[6] = x.regs[6]
  length : y.regs[2] = bump (capped x.regs[2])
  write : y.regs[1] = 1
  bp : y.regs[5] = 0x123ff10
  savedProc : y.regs[15] = x.regs[7]
  savedUser : y.regs[14] = x.regs[6]
  savedLen : y.regs[12] = x.regs[2]
  size : y.regs[3] = bump (capped x.regs[2])
  mem : y.ram = memStore (Direct.UserCopy.saved 0x123fee8 x) 0x123fe98 0x206bf7#64

variable {x : View}

theorem start (h : Caller x) : Cert 17 x (AtAccess x) := by
  refine (saveCaller h).bind (m := 10) fun t p => ?_
  apply (accessCall (x := t) p.pc p.sp).weaken
  intro u a
  have hp := p.regs 7 (by decide) (by decide)
  have hu := p.regs 6 (by decide) (by decide)
  have hn := p.regs 2 (by decide) (by decide)
  refine ⟨⟨a.pc,a.sp,by slot_guard [],?_,by decide⟩,a.proc.trans hp,a.user.trans hu,
    a.len.trans (congrArg (fun n => bump (capped n)) hn),a.write,a.bp.trans p.bp,
    a.savedProc.trans hp,a.savedUser.trans hu,a.savedLen.trans hn,
    a.size.trans (congrArg (fun n => bump (capped n)) hn),?_⟩
  · rw [a.ram]; exact word64_at _ 0x123fe98 _
  · rw [a.ram,p.mem]

slot_rule RandomRun.checked
slot_rule RandomRun.finish
slot_rule RandomRun.denied
slot_rule RandomRun.toCopy
slot_rule RandomRun.fromCopy

end Kernel.Proofs.Direct.SlotModel.RandomRun
