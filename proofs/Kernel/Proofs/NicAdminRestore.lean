import Kernel.Proofs.NicAdminSpill
import Kernel.Proofs.EntryRestoreNicWaitExit

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec EntryRestore.Nic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View} {r : Regs}

abbrev Across (r r' : Regs) : Prop :=
  KeepsRegs [0,1,2,3,4,5,6,7,8,12,13,14,15] r r'

structure Lower (s : Addr) (r : Regs) (x y : View) : Prop where
  pc : y.pc = 0x209f21
  sp : y.regs[4] = s-24
  bx : y.regs[3] = r[3]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  keep : KeepsRegs [3,4,12,13] x.regs y.regs
  ram : y.ram = x.ram

theorem lower (hs : Slot s) (pc : x.pc = 0x209f18)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) :
    GuardCert 4 x (Lower s r x) := by
  have area : Inside Inputs (s-72) 80 := by
    rcases hs with rfl | rfl | rfl <;> direct_guard []
  apply GuardCert.atPc pc
  guard_step ip209f18 with [sp]
  guard_step ip209f1c with [sp,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  guard_step ip209f1d with [BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  guard_step ip209f1f with [BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  refine .done ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · simp
    rcases hs with rfl | rfl | rfl <;> decide
  · rcases hs with rfl | rfl | rfl <;> simpa using saved.bx
  · rcases hs with rfl | rfl | rfl <;> simpa using saved.r12
  · rcases hs with rfl | rfl | rfl <;> simpa using saved.r13
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

theorem upper (hs : Slot s) (low : ret.toNat < 2^30)
    (saved : Saved s ret r x.ram) (h : Lower s r x y) :
    GuardCert 4 y (Wait.Popped s ret r x) := by
  have area : Inside Inputs (s-24) 32 := by
    rcases hs with rfl | rfl | rfl <;> direct_guard []
  apply GuardCert.atPc h.pc
  guard_step ip209f21 with [h.sp]
  · simpa using area.sub 0 8 (by decide)
  guard_step ip209f23 with [BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  guard_step ip209f25 with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  refine GuardCert.retTo ip209f26 ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 24 8 (by decide)
  · simpa [View.sp,View.reg,h.ram,BitVec.sub_add_cancel] using saved.ret
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,h.ram⟩
  · simp [View.put,View.sp,View.reg,BitVec.sub_add_cancel]
  · simpa [View.put] using h.bx
  · rcases hs with rfl | rfl | rfl <;> simpa [View.put,h.ram] using saved.bp
  · simpa [View.put] using h.r12
  · simpa [View.put] using h.r13
  · simpa [View.put,h.ram] using saved.r14
  · rcases hs with rfl | rfl | rfl <;> simpa [View.put,h.ram] using saved.r15
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,f,g,k⟩ := keep
    simp [View.put,Ne.symm b,Ne.symm c,Ne.symm g,Ne.symm k]
    exact h.keep j hj (by simp [a,b,d,f])

structure Returned (s ret : Addr) (r : Regs) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+8
  ax : y.regs[0] = x.regs[0]
  keep : KeepsRegs [0,1,2,4,6,7,8] r y.regs
  ram : y.ram = x.ram

theorem returned (p : Wait.Popped s ret r x y) (keep : Across r x.regs) :
    Returned s ret r x y := by
  refine ⟨p.pc,p.sp,p.keep 0 (by decide) (by decide),?_,p.ram⟩
  intro j hj other
  by_cases saved : j ∈ [3,5,12,13,14,15]
  · simp at saved
    rcases saved with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p.bx
    · exact p.bp
    · exact p.r12
    · exact p.r13
    · exact p.r14
    · exact p.r15
  simp at saved other
  exact (p.keep j hj (by simp; omega)).trans (keep j hj (by simp; omega))

theorem restore (hs : Slot s) (low : ret.toNat < 2^30) (pc : x.pc = 0x209f18)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) (keep : Across r x.regs) :
    GuardCert 8 x (Returned s ret r x) :=
  (lower hs pc sp saved).bind (m := 4) fun _ lo =>
    (upper hs low saved lo).weaken fun _ p => returned p keep

end Kernel.Proofs.Direct.NicAdmin.Submit
