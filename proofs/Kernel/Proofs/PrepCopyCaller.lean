import Kernel.Proofs.PrepCopyHigh
import Kernel.Proofs.PrepCopyRegions

namespace Kernel.Proofs.Direct.PrepCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PrepCert (Read Store Permit)

structure Caller (w : InitialWorld) (s ret dst d a : Addr) (n : Nat) (x : View) : Prop where
  sp : x.regs[4] = s+8
  arg : x.regs[7] = dst
  src : x.regs[6] = a
  len : x.regs[2] = bump n
  stackRange : 0x1220000 ≤ s.toNat ∧ s.toNat+16 ≤ 0x1240000
  stack : Store x.ram s 16
  target : inText ret
  fetch : memLoad x.ram (s+8) 64 = ret
  input : n ≠ 0 → Read x.ram a n
  area : n ≠ 0 → (dst = d ∧ Store x.ram d n) ∨ (BusMemory.High dst d n ∧ Backed x.ram ⟨d,n⟩)
  declared : ∀ p, Window d.toNat n p → DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p
  spill : n ≠ 0 → Separate s 8 a n
  disjoint : n ≠ 0 → Separate s 16 d n

variable {m r : Ram} {s ret dst d a : Addr} {n i k : Nat} {x y : View}
  {w : InitialWorld} {l : Loader}

theorem readPart (h : Read m a n) (pres : ∀ p, (peek m p).isSome → (peek r p).isSome)
    (i k : Nat) (pos : 0 < k) (fit : i+k ≤ n) : Read r (a + bump i) k := by
  obtain ⟨bound,⟨lo,zones⟩,back,apart⟩ := h
  have addr : (a + bump i).toNat = a.toNat + i := addr_sum _ _ (by omega)
  refine ⟨by omega,⟨by omega,by omega⟩,?_,apart.sub i k pos fit⟩
  intro j hj
  apply pres
  rw [BitVec.add_assoc,bump,← BitVec.ofNat_add]
  exact back _ (by omega)

theorem storePart (h : Store m a n) (pres : ∀ p, (peek m p).isSome → (peek r p).isSome)
    (i k : Nat) (pos : 0 < k) (fit : i+k ≤ n) : Store r (a + bump i) k :=
  ⟨readPart h.1 pres i k pos fit,h.2.sub i k pos fit⟩

theorem Caller.saved (h : Caller w s ret dst d a n x) : x.regs[4]-8#64 = s := by
  rw [h.sp]
  exact BitVec.add_sub_cancel s 8

theorem Caller.low (h : Caller w s ret dst d a n x) : Store x.ram s 8 := by
  simpa [bump] using storePart h.stack (fun _ hp => hp) 0 8 (by decide) (by decide)

theorem Caller.inside (h : Caller w s ret dst d a n x) : Inside (fun _ => True) s 16 :=
  ⟨h.stack.1.1,by have := h.stackRange; omega,fun _ _ _ => trivial⟩

theorem Caller.push (h : Caller w s ret dst d a n x) : Permit w l (.store s x.regs[5]) := by
  intro p lo hi
  left; right; left
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
  have := h.stackRange
  omega

theorem Caller.write (h : Caller w s ret dst d a n x) (hi : i < n) (v : BitVec 8) :
    Permit w l (.store (d+bump i) v) := by
  have := (h.disjoint (by omega)).2.1
  have addr : (d+bump i).toNat = d.toNat + i := addr_sum _ _ (by omega)
  intro p lo up
  exact .inl (h.declared p (by unfold Window; omega))

theorem Caller.returnReads (h : Caller w s ret dst d a n x)
    (pres : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) :
    Read y.ram s 8 ∧ Read y.ram (s+8) 8 := by
  constructor
  · simpa [bump] using readPart h.stack.1 pres 0 8 (by decide) (by decide)
  · exact readPart h.stack.1 pres 8 8 (by decide) (by decide)

theorem Caller.destByte (h : Caller w s ret dst d a n x) (hi : i < n)
    (pres : ∀ p, (peek x.ram p).isSome → (peek r p).isSome) :
    (dst = d ∧ Store r (d+bump i) 1) ∨
      (PrepCert.HighStore r (dst+bump i) 1 ∧ dst+bump i-0xffff800000000000 = d+bump i) := by
  rcases h.area (by omega) with ⟨eq,store⟩ | ⟨path,back⟩
  · exact .inl ⟨eq,storePart store pres i 1 (by decide) hi⟩
  · have sub := path.sub i 1 hi
    refine .inr ⟨PrepCert.HighStore.of_high sub ?_,PrepCert.high_physical sub⟩
    intro j hj
    have fit := path.hi
    apply pres
    apply back
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact LoaderSpan.member (by omega) (by omega)

end Kernel.Proofs.Direct.PrepCopy
