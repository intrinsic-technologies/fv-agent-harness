import Kernel.Proofs.UserImageRunPageLoop

namespace Kernel.Proofs.Direct.UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def outside (s d p : Addr) := ¬Window d.toNat 4096 p ∧ ¬Window s.toNat 8 p

structure Post (s ret d a : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  regs : KeepsRegs [0,1,2,4,6] x.regs y.regs
  copied : Copied a d 4096 x.ram y.ram
  frame : Frame (outside s d) x.ram y.ram

variable {s ret dst d src a : Addr} {x y : View}

theorem restore (h : Caller s ret dst d src a x) (l : Loop s dst d src a x 512 y) :
    Cert 2 y (Post s ret d a x) := by
  have bound := h.stack.1
  have high := h.dest.lo
  have low : Inside Workspace s 8 :=
    ⟨by omega,h.stack.2.1,fun p lo hi => h.stack.2.2 p lo (by omega)⟩
  have top : Inside Inputs s 8 := low.mono fun _ => .inl
  have below : Inside (fun p => ¬Window d.toNat (8*512) p) s 16 :=
    ⟨bound,h.stack.2.1,fun p _ hi => by unfold Window; omega⟩
  have first : Inside (fun p => ¬Window d.toNat (8*512) p) s 8 :=
    ⟨low.1,low.2.1,fun p lo hi => below.2.2 p lo (by omega)⟩
  have last : Inside Inputs (s+8) 8 := (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have old : memLoad y.ram s 64 = x.regs[5] := by
    rw [l.outside.load first,saved,word64_at]
  have second : Inside (fun p => ¬Window d.toNat (8*512) p) (s+8) 8 :=
    below.sub 8 8 (by decide)
  have get : memLoad y.ram (s+8) 64 = ret := by
    rw [l.outside.load second,saved,read_past _ _ _ _ _ ?_,h.fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have pc : y.pc = 0x206fe4 := l.pc
  apply Cert.atPc pc
  direct_step ip206fe4
  · rw [l.stack]; exact top
  refine Cert.retTo ip206fe5 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.stack] using last
  · simpa [View.sp,View.reg,l.stack] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,l.copied,?_⟩
  · simp [View.put,View.sp,View.reg,l.stack,BitVec.add_assoc]
  · intro j hj free
    simp at free
    obtain ⟨r0,r1,r2,r4,r6⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,l.stack,old]
    · simp [View.put,Ne.symm r4,Ne.symm bp]
      exact l.regs j hj (by simp [r0,r1,r2,r4,bp,r6])
  · refine Frame.trans ?_ (l.outside.mono fun _ hp => hp.1)
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

end Kernel.Proofs.Direct.UserImage.Page
