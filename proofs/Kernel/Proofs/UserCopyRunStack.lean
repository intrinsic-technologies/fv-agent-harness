import Kernel.Proofs.UserCopyRunStackSites

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def saved (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore
    x.ram (s + 40) x.regs[5]) (s + 32) x.regs[15]) (s + 24) x.regs[14])
    (s + 16) x.regs[13]) (s + 8) x.regs[12]) s x.regs[3]

structure Pushed (entry : Addr) (s : Addr) (x y : View) : Prop where
  pc : y.pc = entry + 13
  sp : y.regs[4] = s
  bp : y.regs[5] = s + 40
  regs : KeepsRegs [4,5] x.regs y.regs
  flags : y.flags = x.flags
  mem : y.ram = saved s x

variable {s ret : Addr} {x y : View}

theorem saveAt {entry : Addr} (sites : SaveSites entry) (pc : x.pc = entry) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) : Cert 7 x (Pushed entry s x) := by
  apply Cert.atPc pc
  direct_step (pushBP sites)
  · simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 40 8 (by decide)
  direct_step (setBP sites)
  simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  reg_step (push15 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 32 8 (by decide)
  reg_step (push14 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 24 8 (by decide)
  reg_step (push13 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 16 8 (by decide)
  reg_step (push12 sites) with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 8 8 (by decide)
  direct_step (pushBX sites)
  · simpa [BitVec.add_sub_cancel] using stack.sub 0 8 (by decide)
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl,?_⟩
  · simp [BitVec.add_assoc]
  · simp [BitVec.add_sub_cancel]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [saved,BitVec.add_sub_cancel]

theorem saved_frame (stack : Inside Workspace s 56) (x : View) :
    Frame (fun p => ¬ Window s.toNat 48 p) x.ram (saved s x) := by
  have bound := stack.1
  unfold saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

structure Words (s ret : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m s 64 = x.regs[3]
  r12 : memLoad m (s+8) 64 = x.regs[12]
  r13 : memLoad m (s+16) 64 = x.regs[13]
  r14 : memLoad m (s+24) 64 = x.regs[14]
  r15 : memLoad m (s+32) 64 = x.regs[15]
  bp : memLoad m (s+40) 64 = x.regs[5]
  target : memLoad m (s+48) 64 = ret

theorem saved_words (stack : Inside Workspace s 56)
    (target : memLoad x.ram (s+48) 64 = ret) : Words s ret x (saved s x) := by
  have bound := stack.1
  constructor <;> unfold saved
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at, read_past, target]

theorem Words.frame {m m' : Ram} (words : Words s ret x m)
    (stack : Inside Workspace s 56) (fr : Frame (Window s.toNat 56) m m') :
    Words s ret x m' := by
  have area : Inside (Window s.toNat 56) s 56 :=
    ⟨stack.1,stack.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have get (j : Nat) (fit : j + 8 ≤ 56) :
      memLoad m' (s+bump j) 64 = memLoad m (s+bump j) 64 := fr.load (area.sub j 8 fit)
  refine ⟨?_,(get 8 (by decide)).trans words.r12,(get 16 (by decide)).trans words.r13,
    (get 24 (by decide)).trans words.r14,(get 32 (by decide)).trans words.r15,
    (get 40 (by decide)).trans words.bp,(get 48 (by decide)).trans words.target⟩
  have eq := get 0 (by decide)
  simp [bump] at eq
  exact eq.trans words.bx

structure Returned (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+56
  bx : z.regs[3] = x.regs[3]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  bp : z.regs[5] = x.regs[5]
  regs : KeepsRegs [3,4,5,12,13,14,15] y.regs z.regs
  flags : z.flags = y.flags
  mem : z.ram = y.ram

theorem restoreAt {entry : Addr} (sites : PopSites entry) (pc : y.pc = entry) (sp : y.regs[4] = s)
    (stack : Inside Workspace s 56) (low : ret.toNat < 2^30)
    (words : Words s ret x y.ram) : Cert 7 y (Returned s ret x y) := by
  have area : Inside Inputs s 56 := stack.mono fun _ => .inl
  apply Cert.atPc pc
  direct_step (popBX sites)
  · simpa [sp] using area.sub 0 8 (by decide)
  reg_step (pop12 sites) with [sp,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  reg_step (pop13 sites) with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  reg_step (pop14 sites) with [BitVec.add_assoc]
  · exact area.sub 24 8 (by decide)
  reg_step (pop15 sites) with [BitVec.add_assoc]
  · exact area.sub 32 8 (by decide)
  direct_step (popBP sites)
  · exact area.sub 40 8 (by decide)
  simp [BitVec.add_assoc]
  refine Cert.retTo (returnSite sites) ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 48 8 (by decide)
  · simpa [View.sp,View.reg] using words.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using words.bx
  · simpa [View.put] using words.r12
  · simpa [View.put] using words.r13
  · simpa [View.put] using words.r14
  · simpa [View.put] using words.r15
  · simpa [View.put] using words.bp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e,f,g⟩ := keep
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f,Ne.symm g]

theorem save (k : Kind) (pc : x.pc = k.entry) (sp : x.regs[4] = s + 48)
    (stack : Inside Workspace s 56) : Cert 7 x (Pushed k.entry s x) :=
  saveAt (saveSites k) pc sp stack

theorem restore (k : Kind) (pc : y.pc = k.pops) (sp : y.regs[4] = s)
    (stack : Inside Workspace s 56) (low : ret.toNat < 2^30)
    (words : Words s ret x y.ram) : Cert 7 y (Returned s ret x y) :=
  restoreAt (popSites k) pc sp stack low words

end Kernel.Proofs.Direct.UserCopy
