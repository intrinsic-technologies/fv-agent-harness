import Kernel.Proofs.SysCallDup2Install

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View}

structure Words (s ret : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m s 64 = x.regs[3]
  r12 : memLoad m (s+8) 64 = x.regs[12]
  r14 : memLoad m (s+16) 64 = x.regs[14]
  r15 : memLoad m (s+24) 64 = x.regs[15]
  bp : memLoad m (s+32) 64 = x.regs[5]
  target : memLoad m (s+40) 64 = ret

structure Restored (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+48
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  keep : KeepsRegs [3,4,5,12,14,15] y.regs z.regs
  ram : z.ram = y.ram

theorem restore (pc : y.pc = 0x202ead) (sp : y.regs[4] = s)
    (area : Inside Workspace s 48) (low : ret.toNat < 2^30)
    (w : Words s ret x y.ram) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 6 y (Restored s ret x y) := by
  have a := area.mono (fun _ => Workspace.input)
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202ead rfl unchanged) with [sp]
  · simpa using a.sub 0 8 (by decide)
  slot_avoid_step (mark _ _ ip202eae rfl unchanged) with [BitVec.add_assoc]
  · exact a.sub 8 8 (by decide)
  slot_avoid_step (mark _ _ ip202eb0 rfl unchanged) with [BitVec.add_assoc]
  · exact a.sub 16 8 (by decide)
  slot_avoid_step (mark _ _ ip202eb2 rfl unchanged) with [BitVec.add_assoc]
  · exact a.sub 24 8 (by decide)
  slot_avoid_step (mark _ _ ip202eb4 rfl unchanged) with [BitVec.add_assoc]
  · exact a.sub 32 8 (by decide)
  refine AvoidCert.retTo (mark _ _ ip202eb5 rfl unchanged) ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using a.sub 40 8 (by decide)
  · simpa [View.sp,View.reg] using w.target
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using w.bx
  · simpa [View.put] using w.bp
  · simpa [View.put] using w.r12
  · simpa [View.put] using w.r14
  · simpa [View.put] using w.r15
  · intro j hj ne
    simp at ne
    obtain ⟨a,b,c,d,e,f⟩ := ne
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
