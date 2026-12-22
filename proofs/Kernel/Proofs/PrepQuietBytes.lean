import Kernel.Proofs.Fill
import Kernel.Proofs.BusMemoryHigh
import Kernel.Proofs.LoaderSpanScrub

namespace Kernel.Proofs.Direct.PrepQuiet.Clear

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Written (x : View) (s p : Addr) (n i : Nat) (m : Ram) : Prop where
  filled : Bytes m p.toNat i (fun _ => Fill.value x)
  frame : Frame (Fill.away p n) (memStore x.ram s x.regs[5]) m
  grows : ∀ a, (peek x.ram a).isSome → (peek m a).isSome

structure Post (s ret dst p : Addr) (n : Nat) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+16
  ptr : y.regs[0] = dst
  index : y.regs[1] = if n = 0 then x.regs[1] else bump n
  regs : KeepsRegs [0,1,4] x.regs y.regs
  filled : Bytes y.ram p.toNat n (fun _ => Fill.value x)
  frame : Frame (Fill.outside s p n) x.ram y.ram
  grows : ∀ a, (peek x.ram a).isSome → (peek y.ram a).isSome

variable {s ret dst p : Addr} {n i : Nat} {x y : View} {m : Ram}

theorem Written.start (x : View) (s p : Addr) (n : Nat) :
    Written x s p n 0 (memStore x.ram s x.regs[5]) :=
  ⟨fun _ hi => False.elim (Nat.not_lt_zero _ hi), Frame.refl _,
    fun a => memStore_isSome x.ram s x.regs[5] a⟩

theorem Written.step (h : Written x s p n i m) (bound : p.toNat + n ≤ 2^64) (hi : i < n) :
    Written x s p n (i+1) (memStore m (p+bump i) (Fill.value x).toBitVec) := by
  have addr : (p+bump i).toNat = p.toNat + i := addr_sum _ _ (by omega)
  refine ⟨Fill.extend (a := p) (f := fun _ => Fill.value x) (i := i) (by omega) h.filled,
    Frame.afterWrite _ _ _ h.frame (by omega) ?_,?_⟩
  · intro a out lo up
    apply out
    unfold Window
    omega
  · exact fun a before => memStore_isSome _ _ _ a (h.grows a before)

theorem Written.saved (h : Written x s p n i m) (sp : Inside (Fill.away p n) s 16)
    (fetch : memLoad x.ram (s+8) 64 = ret) :
    memLoad m s 64 = x.regs[5] ∧ memLoad m (s+8) 64 = ret := by
  have first : Inside (Fill.away p n) s 8 :=
    ⟨by have := sp.1; omega,sp.2.1,fun a lo up => sp.2.2 a lo (by omega)⟩
  constructor
  · rw [h.frame.load first, word64_at]
  · rw [h.frame.load (sp.sub 8 8 (by decide)), read_past _ _ _ _ _ ?_, fetch]
    have := sp.1
    unfold Separate
    rw [show (s+8).toNat = s.toNat + 8 from addr_sum _ 8 (by omega)]
    omega

theorem Written.outside (h : Written x s p n i m) (bound : s.toNat + 8 ≤ 2^64) :
    Frame (Fill.outside s p n) x.ram m := by
  refine Frame.trans ?_ (h.frame.mono fun _ hp => hp.1)
  exact Frame.afterWrite _ s x.regs[5] (Frame.refl _) bound
    fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem Post.zeroed (h : Post s ret dst p n x y) (zero : Fill.value x = 0) :
    LoaderSpan.Zeroed y.ram ⟨p,n⟩ := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := LoaderSpan.offset ha
  have byte := h.filled j hj
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,zero] at byte
  exact byte

theorem Post.erase (h : Post s ret dst p n x y) (zero : Fill.value x = 0)
    (bound : p.toNat + n ≤ 2^64) :
    Frame (fun a => ¬ Window s.toNat 8 a) (ramWriteZeros x.ram p n) y.ram := by
  intro a out
  rw [writeZeros_eq,peek_put _ _ _ _ _ bound]
  split
  · rename_i hit
    exact h.zeroed zero a hit
  · rename_i away
    exact h.frame a ⟨away,out⟩

end Kernel.Proofs.Direct.PrepQuiet.Clear
