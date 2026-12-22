import Kernel.Proofs.RandomRunStack
import Kernel.Proofs.RandomRunCall
import Kernel.Proofs.UserCopyRunAccess

namespace Kernel.Proofs.Direct.RandomRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def beforeGeneration (p : Addr) := ¬Window 0x123fee8 48 p ∧ ¬Window 0x123fe90 16 p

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
  mem : y.ram = memStore (UserCopy.saved 0x123fee8 x) 0x123fe98 0x206bf7#64

structure Checked (x : View) (res : Addr) (y : View) : Prop where
  pc : y.pc = if res = 0 then 0x206c0a else 0x206cff
  sp : y.regs[4] = 0x123fea0
  bp : y.regs[5] = 0x123ff10
  result : y.regs[0] = fault
  proc : y.regs[15] = x.regs[7]
  user : y.regs[14] = x.regs[6]
  len : y.regs[12] = x.regs[2]
  size : y.regs[3] = bump (capped x.regs[2])
  words : UserCopy.Words 0x123fee8 0x200cae x y.ram
  frame : Frame beforeGeneration x.ram y.ram

variable {x y z : View} {res : Addr}

theorem start (h : Caller x) : Cert 17 x (AtAccess x) := by
  refine (saveCaller h).bind (m := 10) fun t p => ?_
  apply (accessCall (x := t) p.pc p.sp).weaken
  intro u a
  have hp := p.regs 7 (by decide) (by decide)
  have hu := p.regs 6 (by decide) (by decide)
  have hn := p.regs 2 (by decide) (by decide)
  refine ⟨⟨a.pc,a.sp,by direct_bounds,?_,by decide⟩,a.proc.trans hp,a.user.trans hu,
    a.len.trans (congrArg (fun n => bump (capped n)) hn),a.write,a.bp.trans p.bp,
    a.savedProc.trans hp,a.savedUser.trans hu,a.savedLen.trans hn,
    a.size.trans (congrArg (fun n => bump (capped n)) hn),?_⟩
  · rw [a.ram]; exact word64_at _ 0x123fe98 _
  · rw [a.ram,p.mem]

theorem checked (h : Caller x) (a : AtAccess x y)
    (post : UserCopy.Access.Post 0x123fe90 0x206bf7 res y z) :
    Cert 4 z (Checked x res) := by
  have fr : Frame (fun p => ¬Window 0x123fe90 16 p) (UserCopy.saved 0x123fee8 x) z.ram := by
    refine Frame.trans (m' := y.ram) ?_ (post.frame.mono ?_)
    · rw [a.mem]
      apply away _ 0x123fe98 _ (by decide)
      intro p hp
      unfold Window at *
      omega
    · intro p hp
      change ¬Window 0x123fe90 8 p
      unfold Window at *
      omega
  have saved : UserCopy.Words 0x123fee8 0x200cae x z.ram := by
    refine (UserCopy.saved_words syscallStack h.target).frame syscallStack (fr.mono ?_)
    intro p hp
    change Window 0x123fee8 56 p at hp
    unfold Window at *
    omega
  have before : Frame beforeGeneration x.ram z.ram :=
    ((UserCopy.saved_frame syscallStack x).mono (fun _ hp => hp.1)).trans
      (fr.mono (fun _ hp => hp.2))
  apply (afterAccess post.pc).weaken
  intro u s
  have keep (j : Nat) (hj : j < 32) (h1 : j ∉ [0,1]) (h2 : j ∉ [0,1,2,4,6,7,8,9]) :
      u.regs[j] = y.regs[j] := (s.regs j hj h1).trans (post.regs j hj h2)
  refine ⟨?_,(s.regs 4 (by decide) (by decide)).trans post.sp,
    (keep 5 (by decide) (by decide) (by decide)).trans a.bp,s.result,
    (keep 15 (by decide) (by decide) (by decide)).trans a.savedProc,
    (keep 14 (by decide) (by decide) (by decide)).trans a.savedUser,
    (keep 12 (by decide) (by decide) (by decide)).trans a.savedLen,
    (keep 3 (by decide) (by decide) (by decide)).trans a.size,?_,?_⟩
  · rw [s.pc,post.value]
  · rw [s.ram]; exact saved
  · rw [s.ram]; exact before

theorem finish (pc : y.pc = 0x206cff) (sp : y.regs[4] = 0x123fea0)
    (words : UserCopy.Words 0x123fee8 0x200cae x y.ram) :
    Cert 8 y (fun u => Returned x u ∧ u.regs[0] = y.regs[0] ∧ u.ram = y.ram) := by
  refine (leave pc sp).bind (m := 7) fun t ht => ?_
  have saved : UserCopy.Words 0x123fee8 0x200cae x t.ram := by
    rw [ht.2.2.2]; exact words
  apply (UserCopy.restoreAt syscallPop ht.1 ht.2.1 syscallStack (by decide) saved).weaken
  intro u hu
  exact ⟨⟨hu.pc,hu.sp,hu.bx,hu.bp,hu.r12,hu.r13,hu.r14,hu.r15⟩,
    (hu.regs 0 (by decide) (by decide)).trans ht.2.2.1,hu.mem.trans ht.2.2.2⟩

def Denied (x y : View) := Returned x y ∧ y.regs[0] = fault ∧
  y.regs[0] ≠ park ∧ Frame beforeGeneration x.ram y.ram

theorem denied (h : Checked x res y) (bad : res ≠ 0) : Cert 8 y (Denied x) := by
  have pc : y.pc = 0x206cff := h.pc.trans (ite_eq_right bad)
  apply (finish pc h.sp h.words).weaken
  intro u hu
  have err := hu.2.1.trans h.result
  exact ⟨hu.1,err,noPark (n := x.regs[2]) (.inl err),hu.2.2.symm ▸ h.frame⟩

end Kernel.Proofs.Direct.RandomRun
