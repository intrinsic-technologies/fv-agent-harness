import Kernel.Proofs.ZeroEntry

namespace Kernel.Proofs.Direct.ZeroPage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

structure Caller (s ret a : Addr) (x : View) : Prop where
  pc : x.pc = 0x206f40
  sp : x.regs[4] = s+8
  arg : x.regs[7] = a
  page : Inside Workspace a 4096
  stack : Inside Workspace s 16
  disjoint : Separate s 16 a 4096
  target : ret.toNat < 2^30
  fetch : memLoad x.ram (s+8) 64 = ret

def outside (s a p : Addr) := away a p ∧ ¬ Window s.toNat 8 p

structure Post (s ret a : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = a
  index : y.regs[1] = 512
  regs : KeepsRegs [0,1,4] x.regs y.regs
  flags : y.flags = (cmpSpec 512#64 512#64).store x.flags
  cleared : initialized a 512 y.ram
  frame : Frame (outside s a) x.ram y.ram

variable {x y z : View} {s ret a : Addr}

theorem Caller.saved (h : Caller s ret a x) : x.regs[4]-8 = s := by
  rw [h.sp,BitVec.add_sub_cancel]

theorem Caller.low (h : Caller s ret a x) : Inside Workspace s 8 :=
  ⟨by have := h.stack.1; omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩

theorem Caller.stackArea (h : Caller s ret a x) : Inside (away a) s 16 := by
  refine ⟨h.stack.1,h.stack.2.1,?_⟩
  intro p lo hi
  unfold away Window
  obtain ⟨_,_,sep⟩ := h.disjoint
  omega

theorem restore (h : Caller s ret a x) (en : Entered x a y) (run : Loop a y 512 z) :
    Cert 2 z (Post s ret a x) := by
  have sp : z.regs[4] = s := (run.regs 4 (by decide) (by decide)).trans (en.stack.trans h.saved)
  have frame : Inside (away a) s 8 :=
    ⟨h.low.1,h.low.2.1,fun p lo hi => h.stackArea.2.2 p lo (by omega)⟩
  have eq : y.ram = memStore x.ram s x.regs[5] := by rw [en.ram,h.saved]
  have old : memLoad z.ram s 64 = x.regs[5] := by
    rw [run.outside.load frame,eq,word64_at]
  have tail : Inside (away a) (s+8) 8 := h.stackArea.sub 8 8 (by decide)
  have get : memLoad z.ram (s+8) 64 = ret := by
    have limit := h.stack.1
    rw [run.outside.load tail,eq,read_past _ _ _ _ _ ?_,h.fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have top : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have next : Inside Inputs (s+8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : z.pc = 0x206f84 := run.pc
  apply Cert.atPc pc
  direct_step ip206f84
  · rw [sp]; exact top
  refine Cert.retTo ip206f85 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using next
  · simpa [View.sp,View.reg,sp] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,run.filled,?_⟩
  · simp [View.put,View.sp,View.reg,sp,BitVec.add_assoc]
  · simp [View.put,run.arg]
  · simp [View.put,run.index,bump]
  · intro j hj free
    simp at free
    obtain ⟨a,b,c⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,sp,old]
    · simp [View.put,Ne.symm c,Ne.symm bp]
      exact (run.regs j hj (by simp [a,b])).trans (en.regs j hj (by simp [a,b,c,bp]))
  · obtain ⟨f,hf⟩ := en.flags
    rw [run.exit rfl,hf,Form.overwrite]
  · refine Frame.trans ?_ (run.outside.mono fun _ hp => hp.1)
    rw [eq]
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := h.stack.1; omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem run (h : Caller s ret a x) : Cert 2060 x (Post s ret a x) := by
  have st : Inside Workspace (x.regs[4]-8) 8 := h.saved.symm ▸ h.low
  exact (entry h.pc h.arg h.page st).bind (m := 2050) fun _ en =>
    (clear en h.page).bind (m := 2) fun _ loop => restore h en loop

end Kernel.Proofs.Direct.ZeroPage
