import Kernel.Proofs.FsRunXor
import Kernel.Proofs.FsRunPipeSites
import Kernel.Proofs.FsRunCountSites
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FsRun.Create
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def saved (s : Addr) (x : View) : Ram :=
  memStore (memStore (memStore (memStore x.ram (s+24) x.regs[5])
    (s+16) x.regs[15]) (s+8) x.regs[14]) s x.regs[3]

structure Entered (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20243b
  sp : y.regs[4] = s
  counters : y.regs[1] = 0x100000001
  reader : y.regs[2] = 0x300000001
  writer : y.regs[8] = 0x400000001
  index : y.regs[9] = 0
  rest : KeepsRegs [1,2,4,5,8,9] x.regs y.regs
  ram : y.ram = saved s x

variable {s ret : Addr} {x y : View} {m r : Ram}

theorem enter (pc : x.pc = 0x2023f0) (sp : x.regs[4] = s+32)
    (stack : Inside Workspace s 40) : Cert 10 x (Entered s x) := by
  apply Cert.atPc pc
  direct_step ip2023f0
  · simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact stack.sub 24 8 (by decide)
  direct_step ip2023f1
  simp [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  reg_step ip2023f4 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 16 8 (by decide)
  reg_step ip2023f6 with [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · exact stack.sub 8 8 (by decide)
  direct_step ip2023f8
  · simpa [BitVec.add_sub_cancel] using stack.sub 0 8 (by decide)
  reg_step ip2023f9 with [BitVec.add_sub_cancel]
  reg_step ip202403 with [BitVec.add_sub_cancel]
  reg_step ip20240d with [BitVec.add_sub_cancel]
  reg_step ip202417 with [PrepCert.Form.xor32X]
  direct_jump ip20241a to 0x20243b
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e,f⟩ := free
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]
  · rfl

theorem saved_frame (stack : Inside Workspace s 40) (x : View) :
    Frame (fun p => ¬ Window s.toNat 32 p) x.ram (saved s x) := by
  have bound := stack.1
  unfold saved
  repeat' first
    | exact Frame.refl _
    | (refine Frame.afterWrite _ _ _ ?_ ?_ ?_
       case refine_2 => simp [BitVec.toNat_add]; omega
       case refine_3 => simp [Window,BitVec.toNat_add]; intros; omega)

structure Words (s ret : Addr) (x : View) (m : Ram) : Prop where
  bx : memLoad m s 64 = x.regs[3]
  r14 : memLoad m (s+8) 64 = x.regs[14]
  r15 : memLoad m (s+16) 64 = x.regs[15]
  bp : memLoad m (s+24) 64 = x.regs[5]
  target : memLoad m (s+32) 64 = ret

theorem saved_words (stack : Inside Workspace s 40)
    (target : memLoad x.ram (s+32) 64 = ret) : Words s ret x (saved s x) := by
  have bound := stack.1
  constructor <;> unfold saved
  all_goals
    simp (disch := (unfold Separate; simp [BitVec.toNat_add]; omega)) only
      [word64_at,read_past,target]

theorem Words.frame (words : Words s ret x m) (stack : Inside Workspace s 40)
    (fr : Frame (Window s.toNat 40) m r) : Words s ret x r := by
  have area : Inside (Window s.toNat 40) s 40 :=
    ⟨stack.1,stack.2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have get (j : Nat) (fit : j+8 ≤ 40) :
      memLoad r (s+bump j) 64 = memLoad m (s+bump j) 64 := fr.load (area.sub j 8 fit)
  refine ⟨?_,(get 8 (by decide)).trans words.r14,(get 16 (by decide)).trans words.r15,
    (get 24 (by decide)).trans words.bp,(get 32 (by decide)).trans words.target⟩
  have eq := get 0 (by decide)
  simp [bump] at eq
  exact eq.trans words.bx

structure Returned (s ret : Addr) (x y z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+40
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  rest : KeepsRegs [3,4,5,14,15] y.regs z.regs
  ram : z.ram = y.ram

theorem restore (pc : y.pc = 0x202512) (sp : y.regs[4] = s)
    (stack : Inside Workspace s 40) (low : ret.toNat < 2^30)
    (words : Words s ret x y.ram) : Cert 5 y (Returned s ret x y) := by
  have area : Inside Inputs s 40 := stack.mono fun _ => .inl
  apply Cert.atPc pc
  direct_step ip202512
  · simpa [sp] using area.sub 0 8 (by decide)
  reg_step ip202513 with [sp,BitVec.add_assoc]
  · exact area.sub 8 8 (by decide)
  reg_step ip202515 with [BitVec.add_assoc]
  · exact area.sub 16 8 (by decide)
  direct_step ip202517
  · exact area.sub 24 8 (by decide)
  simp [BitVec.add_assoc]
  refine Cert.retTo Count.ip202518 ret low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using area.sub 32 8 (by decide)
  · simpa [View.sp,View.reg] using words.target
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,rfl⟩
  · simp [View.put,View.sp,View.reg,BitVec.add_assoc]
  · simpa [View.put] using words.bx
  · simpa [View.put] using words.bp
  · simpa [View.put] using words.r14
  · simpa [View.put] using words.r15
  · intro j hj free
    simp at free
    obtain ⟨a,b,c,d,e⟩ := free
    simp [View.put,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]

end Kernel.Proofs.Direct.FsRun.Create
