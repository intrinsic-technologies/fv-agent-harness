import Kernel.Proofs.WordCompareOpenEnter
import Kernel.Proofs.WordCompareOpenSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x : View} {r : Regs}

structure Returned (r : Regs) (x y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  ax : y.regs[0] = x.regs[0]
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  keep : KeepsRegs [3,4,5,12,13,14,15] x.regs y.regs
  ram : y.ram = x.ram

theorem restore (pc : x.pc = 0x203efe) (sp : x.regs[4] = 0x123fed0)
    (h : Saved r x.ram) : Cert 8 x (Returned r x) := by
  apply Cert.atPc pc
  slot_step ip203efe with [sp]
  slot_step ip203f02 with [sp]
  · slot_guard []
  slot_step ip203f03 with [sp]
  · slot_guard []
  slot_step ip203f05 with [sp]
  · slot_guard []
  slot_step ip203f07 with [sp]
  · slot_guard []
  slot_step ip203f09 with [sp]
  · slot_guard []
  slot_step ip203f0b with [sp]
  · slot_guard []
  refine Cert.retTo ip203f0c 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact h.ret
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · simpa using h.bx
  · simpa using h.bp
  · simpa using h.r12
  · simpa using h.r13
  · simpa using h.r14
  · simpa using h.r15
  intro j hj keep
  simp at keep
  obtain ⟨a,b,c,d,e,f,g⟩ := keep
  simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]

end Kernel.Proofs.Direct.SlotModel.FsRun.Open
