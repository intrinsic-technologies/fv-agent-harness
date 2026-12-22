import Kernel.Proofs.PrepCopySnapshot

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def pushed (x : View) (ip ret : Addr) : View :=
  ⟨ip,x.put 4 0x123fee8,x.flags,memStore x.ram 0x123fee8 ret⟩

structure CallPost (ret dst d a : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = 0x123fef0
  ptr : y.regs[0] = dst
  regs : KeepsRegs [0,1,2,7] x.regs y.regs
  copied : Copied x.ram y.ram d a n
  frame : Frame (fun p => ¬ Window d.toNat n p ∧ ¬ Window 0x123fee0 16 p) x.ram y.ram
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome
  fit : d.toNat+n ≤ 2^64
  sourceFit : a.toNat+n ≤ 2^64

variable {ip ret dst d a : Addr} {n : Nat} {x y : View} {m : Ram} {P : Addr → Prop}

theorem Post.call (h : Post 0x123fee0 ret dst d a n (pushed x ip ret) y)
    (sp : x.regs[4] = 0x123fef0) (fit : d.toNat+n ≤ 2^64)
    (sep : Separate 0x123fee0 16 a n) : CallPost ret dst d a n x y := by
  have top : Frame (fun p => ¬ Window 0x123fee8 8 p) x.ram (pushed x ip ret).ram :=
    Frame.afterWrite _ 0x123fee8 ret (Frame.refl _) (by decide)
      (fun _ hp lo hi => hp ⟨lo,hi⟩)
  have stack : (0x123fee0 : Addr).toNat = 0x123fee0 := rfl
  refine ⟨h.pc,h.sp,h.ptr,?_,?_,?_,?_,fit,sep.2.1⟩
  · intro j hj keep
    by_cases eq : j = 4
    · subst j
      exact h.sp.trans sp.symm
    · refine (h.regs j hj (by simp at keep; simp [keep,eq])).trans ?_
      simp [pushed,View.put,Ne.symm eq]
  · intro i hi
    rw [h.copied i hi,top]
    have pos : (a+bump i).toNat = a.toNat + i := addr_sum _ _ (by have := sep.2.1; omega)
    have := sep.2.2
    unfold Window
    omega
  · intro p hp
    refine (h.frame p ⟨hp.1,?_⟩).trans (top p ?_)
    all_goals
      have := hp.2
      unfold Window at *
      omega
  · exact fun p hp => h.present p (memStore_isSome _ _ _ _ hp)

theorem CallPost.snapshot (h : CallPost ret dst d a n x y) :
    Frame (fun p => ¬ Window 0x123fee0 16 p)
      (ramWriteBytes x.ram d (ramReadBytes x.ram a n)) y.ram := by
  have actual := h.copied.image h.fit
  have spec := LoaderSpan.written x.ram d (ramReadBytes x.ram a n) actual.fits
  intro p hp
  by_cases inside : Window d.toNat n p
  · have mem : (PhysRange.mk d (ramReadBytes x.ram a n).size).contains p := by
      rw [LoaderSpan.read_size]
      exact inside
    obtain ⟨i,hi,rfl⟩ := LoaderSpan.offset mem
    rw [actual.byte i hi,spec.byte i hi]
  · rw [h.frame p ⟨inside,hp⟩,writeBytes_eq,peek_put _ _ _ _ _ actual.fits]
    rw [ite_eq_right]
    rw [LoaderSpan.read_size]
    exact inside

theorem CallPost.snapshot_frame (h : CallPost ret dst d a n x y)
    (src : Frame (Window a.toNat n) m x.ram)
    (before : Frame (fun p => P p ∧ ¬ Window d.toNat n p) m x.ram)
    (scratch : ∀ p, P p → ¬ Window 0x123fee0 16 p) :
    Frame P (ramWriteBytes m d (ramReadBytes m a n)) y.ram := by
  have read : ramReadBytes x.ram a n = ramReadBytes m a n :=
    src.read_slice a n fun _ hi => LoaderSpan.member h.sourceFit hi
  refine Frame.trans ?_ (h.snapshot.mono scratch)
  intro p hp
  rw [read,writeBytes_eq,writeBytes_eq]
  have bound : d.toNat + (ramReadBytes m a n).size ≤ 2^64 := by
    rw [LoaderSpan.read_size]; exact h.fit
  rw [peek_put _ _ _ _ _ bound,peek_put _ _ _ _ _ bound]
  split
  · rfl
  · rename_i out
    rw [LoaderSpan.read_size] at out
    exact before p ⟨hp,out⟩

end Kernel.Proofs.Direct.PrepCopy
