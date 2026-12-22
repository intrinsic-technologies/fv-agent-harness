import Kernel.Proofs.FsSyscallPipe2Entry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

structure Setup (x y : View) : Prop where
  pc : y.pc = 0x202cf5
  sp : y.regs[4] = 0x123fed0
  flags : y.regs[15] = x.regs[2]
  array : y.regs[3] = x.regs[6]
  proc : y.regs[14] = x.regs[7]
  len : y.regs[2] = 8
  mode : y.regs[1] = 1
  keep : KeepsRegs [1,2,3,4,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem setup (pc : x.pc = 0x202cde) (sp : x.regs[4] = 0x123fee8) : ACert 6 x (Setup x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202cde rfl unchanged) with [sp,Direct.Form.subImm8,
    Direct.Form.sub_value]
  slot_avoid_step (mark _ _ ip202ce2 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202ce5 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202ce8 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202ceb rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202cf0 rfl unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,by simp,by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.1,
    Ne.symm keep.2.2.2.2.1,Ne.symm keep.2.2.2.2.2]

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
