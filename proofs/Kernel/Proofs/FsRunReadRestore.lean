import Kernel.Proofs.FsRunReadStack

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Returned (x y : View) (s ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+80
  ax : z.regs[0] = y.regs[3]
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  rest : KeepsRegs [0,3,4,5,12,13,14,15] y.regs z.regs
  ram : z.ram = y.ram

variable {x y : View} {s ret : Addr}

theorem restore (pc : y.pc = 0x203451) (sp : y.regs[4] = s+16) (st : Stack s)
    (low : ret.toNat < 2^30) (w : Words x s ret y.ram) :
    Cert 9 y (Returned x y s ret) := by
  have area : Inside Inputs s 80 := st.area.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip203451 with [BitVec.add_assoc]
  slot_step ip203454 with [sp,BitVec.add_assoc]
  slot_step ip203458 with [BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  slot_step ip203459 with [BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  slot_step ip20345b with [BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  slot_step ip20345d with [BitVec.add_assoc]
  · exact area.sub 48 8 (by decide)
  slot_step ip20345f with [BitVec.add_assoc]
  · exact area.sub 56 8 (by decide)
  slot_step ip203461 with [BitVec.add_assoc]
  · exact area.sub 64 8 (by decide)
  refine Cert.retTo ip203462 ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 72 8 (by decide)
  · simpa [View.sp,View.reg] using w.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · simpa [View.put] using w.bx
  · simpa [View.put] using w.bp
  · simpa [View.put] using w.r12
  · simpa [View.put] using w.r13
  · simpa [View.put] using w.r14
  · simpa [View.put] using w.r15
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f,g,h⟩ := free
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,
      Ne.symm e,Ne.symm f,Ne.symm g,Ne.symm h]

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
