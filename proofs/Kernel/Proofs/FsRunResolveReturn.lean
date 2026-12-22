import Kernel.Proofs.FsRunResolveStack

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Returned (x y : View) (s ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+192
  ax : z.regs[0] = y.regs[0]
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  ram : z.ram = y.ram

variable {x y : View} {s ret : Addr}

theorem restore (pc : y.pc = 0x20423f) (sp : y.regs[4] = s+80) (st : Stack s)
    (low : ret.toNat < 2^30) (w : Words x s ret y.ram) :
    Cert 8 y (Returned x y s ret) := by
  have area : Inside Inputs s 192 := st.area.mono (fun _ => Workspace.input)
  apply Cert.atPc pc
  slot_step ip20423f with [sp,BitVec.add_assoc]
  slot_step ip204243 with [BitVec.add_assoc]
  · exact area.sub 136 8 (by decide)
  slot_step ip204244 with [BitVec.add_assoc]
  · exact area.sub 144 8 (by decide)
  slot_step ip204246 with [BitVec.add_assoc]
  · exact area.sub 152 8 (by decide)
  slot_step ip204248 with [BitVec.add_assoc]
  · exact area.sub 160 8 (by decide)
  slot_step ip20424a with [BitVec.add_assoc]
  · exact area.sub 168 8 (by decide)
  slot_step ip20424c with [BitVec.add_assoc]
  · exact area.sub 176 8 (by decide)
  refine Cert.retTo ip20424d ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 184 8 (by decide)
  · simpa [View.sp,View.reg] using w.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simp [View.put]
  · simpa [View.put] using w.bx
  · simpa [View.put] using w.bp
  · simpa [View.put] using w.r12
  · simpa [View.put] using w.r13
  · simpa [View.put] using w.r14
  · simpa [View.put] using w.r15

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
