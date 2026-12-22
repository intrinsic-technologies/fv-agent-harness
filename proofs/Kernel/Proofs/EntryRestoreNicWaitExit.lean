import Kernel.Proofs.EntryRestoreNicWaitSelect

namespace Kernel.Proofs.Direct.EntryRestore.Nic.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret a : Addr} {x y z : View} {r : Regs} {v : BitVec 32}

abbrev Across (r r' : Regs) : Prop :=
  KeepsRegs [0,1,2,3,4,5,6,7,12,13,14,15] r r'

structure Popped (s ret : Addr) (r : Regs) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+8
  bx : y.regs[3] = r[3]
  bp : y.regs[5] = r[5]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  r14 : y.regs[14] = r[14]
  r15 : y.regs[15] = r[15]
  keep : KeepsRegs [3,4,5,12,13,14,15] x.regs y.regs
  ram : y.ram = x.ram

structure Lower (s : Addr) (r : Regs) (x y : View) : Prop where
  pc : y.pc = 0x209d67
  sp : y.regs[4] = s-24
  bx : y.regs[3] = r[3]
  r12 : y.regs[12] = r[12]
  r13 : y.regs[13] = r[13]
  keep : KeepsRegs [3,4,12,13] x.regs y.regs
  ram : y.ram = x.ram

theorem lower (hs : Slot s) (pc : x.pc = 0x209d5e)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) :
    GuardCert 4 x (Lower s r x) := by
  have area : Inside Inputs (s-72) 80 := by
    rcases hs with rfl | rfl <;> direct_guard []
  apply GuardCert.atPc pc
  guard_step ip209d5e with [sp]
  guard_step ip209d62 with [sp,BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  guard_step ip209d63 with [BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  guard_step ip209d65 with [BitVec.add_assoc]
  · exact area.sub 40 8 (by decide)
  refine .done ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
  · simp
    rcases hs with rfl | rfl <;> decide
  · rcases hs with rfl | rfl <;> simpa using saved.bx
  · rcases hs with rfl | rfl <;> simpa using saved.r12
  · rcases hs with rfl | rfl <;> simpa using saved.r13
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d]

theorem upper (hs : Slot s) (low : ret.toNat < 2^30)
    (saved : Saved s ret r x.ram) (h : Lower s r x y) :
    GuardCert 4 y (Popped s ret r x) := by
  have area : Inside Inputs (s-24) 32 := by
    rcases hs with rfl | rfl <;> direct_guard []
  apply GuardCert.atPc h.pc
  guard_step ip209d67 with [h.sp]
  · simpa using area.sub 0 8 (by decide)
  guard_step ip209d69 with [BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  guard_step ip209d6b with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  refine GuardCert.retTo ip209d6c ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 24 8 (by decide)
  · simpa [View.sp,View.reg,h.ram,BitVec.sub_add_cancel] using saved.ret
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,h.ram⟩
  · simp [View.put,View.sp,View.reg,BitVec.sub_add_cancel]
  · simpa [View.put] using h.bx
  · rcases hs with rfl | rfl <;> simpa [View.put,h.ram] using saved.bp
  · simpa [View.put] using h.r12
  · simpa [View.put] using h.r13
  · simpa [View.put,h.ram] using saved.r14
  · rcases hs with rfl | rfl <;> simpa [View.put,h.ram] using saved.r15
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,f,g,k⟩ := keep
    simp [View.put,Ne.symm b,Ne.symm c,Ne.symm g,Ne.symm k]
    exact h.keep j hj (by simp [a,b,d,f])

structure Returned (s ret : Addr) (r : Regs) (a : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+8
  ax : y.regs[0] = a
  keep : KeepsRegs [0,1,2,4,6,7] r y.regs
  ram : y.ram = x.ram

theorem Popped.returned (p : Popped s ret r x y) (keep : Across r x.regs)
    (ax : x.regs[0] = a) : Returned s ret r a x y := by
  refine ⟨p.pc,p.sp,(p.keep 0 (by decide) (by decide)).trans ax,?_,p.ram⟩
  intro j hj other
  by_cases save : j ∈ [3,5,12,13,14,15]
  · simp at save
    rcases save with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p.bx
    · exact p.bp
    · exact p.r12
    · exact p.r13
    · exact p.r14
    · exact p.r15
  simp at save other
  exact (p.keep j hj (by simp; omega)).trans (keep j hj (by simp; omega))

theorem restore (hs : Slot s) (low : ret.toNat < 2^30) (pc : x.pc = 0x209d5e)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) (keep : Across r x.regs)
    (ax : x.regs[0] = a) : GuardCert 8 x (Returned s ret r a x) := by
  exact (lower hs pc sp saved).bind (m := 4) fun _ lo =>
    (upper hs low saved lo).weaken fun _ p => p.returned keep ax

theorem finish (hs : Slot s) (low : ret.toNat < 2^30) (sp : x.regs[4] = s-72)
    (saved : Saved s ret r x.ram) (keep : Across r x.regs)
    (h : Selected v x y) :
    GuardCert 12 y (Returned s ret r (v.setWidth 64) x) := by
  apply (answer h).bind (m := 8)
  rintro z ⟨pc,ax,regs,ram⟩
  have stk : Saved s ret r z.ram := ram.symm ▸ saved
  have kept : Across r z.regs := keep.trans (regs.mono (by simp))
  apply (restore hs low pc ((regs 4 (by decide) (by decide)).trans sp) stk kept ax).weaken
  exact fun _ p => ⟨p.pc,p.sp,p.ax,p.keep,p.ram.trans ram⟩

theorem failure (hs : Slot s) (low : ret.toNat < 2^30) (pc : x.pc = 0x209cea)
    (sp : x.regs[4] = s-72) (saved : Saved s ret r x.ram) (keep : Across r x.regs)
    (dead : x.regs[1].setWidth 32 = 0xffffffff) :
    GuardCert 20 x (Returned s ret r 0 x) := by
  apply (sentinel pc).bind (m := 18)
  rintro y ⟨ip,regs,ram⟩
  rw [ite_eq_left dead] at ip
  apply (failed ip).bind (m := 12)
  intro z hz
  have sel : Selected 0 x z := ⟨hz.pc,hz.cx,hz.code,by rw [← regs]; exact hz.keep,hz.ram.trans ram⟩
  exact finish hs low sp saved keep sel

theorem success (hs : Slot s) (low : ret.toNat < 2^30) (pc : x.pc = 0x209cea)
    (sp : x.regs[4] = s-72) (bp : x.regs[5] = s-8) (saved : Saved s ret r x.ram)
    (keep : Across r x.regs) (live : x.regs[1].setWidth 32 ≠ 0xffffffff)
    (matchBits : x.regs[1].setWidth 32 &&& r[7].setWidth 32 = r[6].setWidth 32) :
    GuardCert 23 x (Returned s ret r 1 x) := by
  apply (sentinel pc).bind (m := 21)
  rintro y ⟨ip,regs,ram⟩
  rw [ite_eq_right live] at ip
  have stk : Saved s ret r y.ram := ram.symm ▸ saved
  apply (compare hs ip (by rw [regs,bp]) stk).bind (m := 18)
  rintro z ⟨atCheck,maskRegs,maskRam⟩
  rw [regs,ite_eq_left matchBits] at atCheck
  apply (matched atCheck).bind (m := 12)
  intro t ht
  have sel : Selected 1 x t := by
    refine ⟨ht.pc,ht.cx,ht.code,?_,ht.ram.trans (maskRam.trans ram)⟩
    rw [← regs]
    exact (maskRegs.mono (by simp)).trans ht.keep
  exact finish hs low sp saved keep sel

end Kernel.Proofs.Direct.EntryRestore.Nic.Wait
