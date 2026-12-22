import Kernel.Proofs.FlowCertSubmitExitSites
import Kernel.Proofs.FlowCertSubmitFrame
import Kernel.Proofs.FlowCertGuardBridge

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicExec

structure SubmitExit (r : Regs) (ret value : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fe90
  bp : y.regs[5] = r[5]
  bx : y.regs[3] = r[3]
  r14 : y.regs[14] = r[14]
  ax : y.regs[0] = value
  regs : KeepsRegs [0,1,3,4,5,14] x.regs y.regs
  ram : y.ram = x.ram

variable {x y z : View} {r : Regs} {ret value : Addr}

theorem SubmitExit.before (done : SubmitExit r ret value y z)
    (regs : KeepsRegs [0,1,3,4,5,14] x.regs y.regs) (ram : y.ram = x.ram) :
    SubmitExit r ret value x z :=
  ⟨done.pc,done.sp,done.bp,done.bx,done.r14,done.ax,regs.trans done.regs,done.ram.trans ram⟩

theorem submitRestore (pc : x.pc = 0x209f84) (sp : x.regs[4] = 0x123fdf0)
    (ax : x.regs[0] = value) (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 5 x (SubmitExit r ret value x) := by
  apply GuardCert.atPc pc
  guard_step ip209f84 with [sp]
  guard_step ip209f8b with [sp]
  · direct_guard []
  guard_step ip209f8c with [sp]
  · direct_guard []
  guard_step ip209f8e with [sp]
  · direct_guard []
  refine guardReturn ip209f8f ret low rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard []
  · exact saved.returnPc
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp
  · simpa using saved.bp
  · simpa using saved.bx
  · simpa using saved.r14
  · simpa using ax
  · intro j hj keep
    simp at keep
    obtain ⟨_,_,n3,n4,n5,n14⟩ := keep
    simp [Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n14]

theorem submitExit {al : BitVec 8} (pc : x.pc = 0x209f81) (sp : x.regs[4] = 0x123fdf0)
    (ax : x.regs[0].setWidth 8 = al) (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 6 x (SubmitExit r ret (al.setWidth 64) x) := by
  apply GuardCert.atPc pc
  refine .issue ip209f81 rfl trivial (fun _ => .nil) (fun _ => ?_)
  change GuardCert 5 ⟨0x209f84,x.put 0 ((x.regs[0].setWidth 8).setWidth 32 |>.setWidth 64),
    x.flags,x.ram⟩ _
  rw [ax]
  apply (submitRestore (value := al.setWidth 64)
    (x := ⟨0x209f84,x.put 0 ((al.setWidth 32).setWidth 64),x.flags,x.ram⟩)
    rfl (by simp [View.put,sp]) (by simp [View.put]) saved low).weaken
  intro z done
  refine done.before (x := x) ?_ rfl
  intro j hj keep
  simp at keep
  simp [View.put,Ne.symm keep.1]

theorem submitExitFrom {al : BitVec 8} (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30)
    (pc : y.pc = 0x209f81) (sp : y.regs[4] = 0x123fdf0) (ax : y.regs[0].setWidth 8 = al)
    (regs : KeepsRegs [0,1,3,4,5,14] x.regs y.regs) (ram : y.ram = x.ram) :
    GuardCert 6 y (SubmitExit r ret (al.setWidth 64) x) := by
  apply (submitExit pc sp ax (ram.symm ▸ saved) low).weaken
  exact fun _ done => done.before regs ram

theorem submitFail (pc : x.pc = 0x209f7f) (sp : x.regs[4] = 0x123fdf0)
    (saved : SubmitSaved r ret x.ram) (low : ret.toNat < 2^30) :
    GuardCert 7 x (SubmitExit r ret 0 x) := by
  apply GuardCert.atPc pc
  guard_step ip209f7f with [sp]
  refine submitExitFrom (al := 0) saved low ?_ ?_ ?_ ?_ ?_
  · rfl
  · simp [sp]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1]
  · rfl

end Kernel.Proofs.Direct.FlowCert
