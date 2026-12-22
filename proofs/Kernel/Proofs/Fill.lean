import Kernel.Proofs.FillEntry

namespace Kernel.Proofs.Direct.Fill
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def outside (s a : Addr) (n : Nat) (p : Addr) :=
  away a n p ∧ ¬ Window s.toNat 8 p

structure Post (s ret a : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = a
  index : y.regs[1] = if n = 0 then x.regs[1] else bump n
  regs : KeepsRegs [0,1,4] x.regs y.regs
  flags : n ≠ 0 → y.flags = (cmpSpec (bump n) (bump n)).store x.flags
  empty : n = 0 → ∃ af, y.flags = (testSpec af 0#64 0#64).store x.flags
  filled : Bytes y.ram a.toNat n (fun _ => value x)
  frame : Frame (outside s a n) x.ram y.ram

variable {s ret a : Addr} {n : Nat} {x z : View}

theorem restore (h : Caller s ret a n x) (l : Loop x s a n n z) :
    Cert 2 z (Post s ret a n x) := by
  have frame : Inside (away a n) s 8 :=
    ⟨h.low.1,h.low.2.1,fun p lo hi => h.stackArea.2.2 p lo (by omega)⟩
  have old : memLoad z.ram s 64 = x.regs[5] := by
    rw [l.frame.load frame,word64_at]
  have tail : Inside (away a n) (s+8) 8 := h.stackArea.sub 8 8 (by decide)
  have get : memLoad z.ram (s+8) 64 = ret := by
    have limit := h.stack.1
    rw [l.frame.load tail,read_past _ _ _ _ _ ?_,h.fetch]
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega
  have top : Inside Inputs s 8 := h.low.mono fun _ => .inl
  have second : Inside Inputs (s+8) 8 :=
    (h.stack.sub 8 8 (by decide)).mono fun _ => .inl
  have pc : z.pc = 0x206f0c := l.pc.trans (by simp [next])
  apply Cert.atPc pc
  direct_step ip206f0c
  · rw [l.sp]; exact top
  refine Cert.retTo ip206f0d ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,l.sp] using second
  · simpa [View.sp,View.reg,l.sp] using get
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,fun ne => l.exit (by omega),l.empty,l.filled,?_⟩
  · simp [View.put,View.sp,View.reg,l.sp,BitVec.add_assoc]
  · simp [View.put,l.ptr]
  · simp [View.put,l.index]
  · intro j hj free
    simp at free
    obtain ⟨na,nc,sp⟩ := free
    by_cases bp : j = 5
    · subst j
      simp [View.put,l.sp,old]
    · simp [View.put,Ne.symm sp,Ne.symm bp]
      exact l.regs j hj (by simp [na,nc,sp,bp])
  · refine Frame.trans ?_ (l.frame.mono fun _ hp => hp.1)
    exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) (by have := h.stack.1; omega)
      fun _ hp lo hi => hp.2 ⟨lo,hi⟩

def cost (n : Nat) := (5 + setup n) + (4*n + 2)

theorem run (h : Caller s ret a n x) : Cert (cost n) x (Post s ret a n x) :=
  (entry h).bind fun _ beginLoop => (fill h beginLoop).bind fun _ done => restore h done

end Kernel.Proofs.Direct.Fill
