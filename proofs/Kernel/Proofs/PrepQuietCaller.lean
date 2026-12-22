import Kernel.Proofs.PrepQuietLoop
import Kernel.Proofs.PrepCertBase

namespace Kernel.Proofs.Direct.PrepQuiet.Clear

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Caller (w : InitialWorld) (l : Loader) (s ret dst p : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = 0x206ef0
  sp : x.regs[4] = s+8
  arg : x.regs[7] = dst
  len : x.regs[2] = bump n
  area : n ≠ 0 → (dst = p ∧ PrepCert.Store x.ram p n) ∨
    (BusMemory.High dst p n ∧ Backed x.ram ⟨p,n⟩)
  permit : ∀ a, Window p.toNat n a → LoaderSpan.Allowed w l a (Fill.value x)
  stack : PrepCert.Store x.ram s 16
  stackRange : 0x1220000 ≤ s.toNat ∧ s.toNat + 16 ≤ 0x1240000
  disjoint : n ≠ 0 → Separate s 16 p n
  target : inText ret
  fetch : memLoad x.ram (s+8) 64 = ret

variable {w : InitialWorld} {l : Loader} {s ret dst p : Addr} {n i : Nat} {x y : View}

theorem Caller.bounds (h : Caller w l s ret dst p n x) :
    p.toNat + n ≤ 2^38 ∨ n = 0 := by
  by_cases eq : n = 0
  · exact .inr eq
  rcases h.area eq with low | high
  · exact .inl (Nat.le_trans low.2.1.1 (by decide))
  · exact .inl high.1.hi

theorem Caller.stack_area (h : Caller w l s ret dst p n x) :
    Inside (Fill.away p n) s 16 := by
  have lo : 0x100000 ≤ s.toNat := Nat.le_trans (by decide) h.stackRange.1
  refine ⟨h.stack.1.1,lo,?_⟩
  intro a first last
  unfold Fill.away Window
  by_cases eq : n = 0
  · omega
  have sep := (h.disjoint eq).2.2
  omega

theorem Caller.push_permit (h : Caller w l s ret dst p n x) :
    PrepCert.Permit w l (.store s x.regs[5]) := by
  intro a lo hi
  refine .inl (.inr (.inl ?_))
  change 0x1200000 ≤ a.toNat ∧ a.toNat < 0x1600000
  have := h.stackRange
  omega

theorem Caller.byte_permit (h : Caller w l s ret dst p n x) (hi : i < n) :
    PrepCert.Permit w l (.store (p+bump i) (Fill.value x).toBitVec) := by
  have := h.bounds.resolve_right (by omega)
  have addr : (p+bump i).toNat = p.toNat + i := addr_sum _ _ (by omega)
  intro a lo up
  rcases h.permit a ⟨by omega,by omega⟩ with dec | ⟨source,zero⟩
  · exact .inl dec
  · exact .inr ⟨source,by rw [zero] <;> rfl⟩

theorem Caller.push (h : Caller w l s ret dst p n x) :
    PrepCert.Store x.ram s 8 := by
  obtain ⟨⟨bound,geo,bytes,tmp⟩,protectedMem⟩ := h.stack
  exact ⟨⟨by omega,by omega,fun i hi => bytes i (by omega),tmp.first 8 (by decide)⟩,
    protectedMem.first 8 (by decide)⟩

theorem Loop.stack_reads (loop : Loop x s dst p n n y)
    (h : Caller w l s ret dst p n x) :
    PrepCert.Read y.ram s 8 ∧ PrepCert.Read y.ram (s+8) 8 := by
  obtain ⟨bound,geo,bytes,tmp⟩ := h.stack.1
  have addr : (s+8).toNat = s.toNat+8 := addr_sum _ 8 (by omega)
  refine ⟨⟨by omega,by omega,fun i hi => loop.mem.grows _ (bytes i (by omega)),
    tmp.first 8 (by decide)⟩,by omega,by omega,?_,tmp.sub 8 8 (by decide) (by decide)⟩
  intro i hi
  change (peek y.ram (s+BitVec.ofNat 64 8+BitVec.ofNat 64 i)).isSome
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact loop.mem.grows _ (bytes (8+i) (by omega))

theorem Loop.byte_write (loop : Loop x s dst p n i y)
    (low : PrepCert.Store x.ram p n) (hi : i < n) :
    PrepCert.Store y.ram (p+bump i) 1 := by
  obtain ⟨⟨bound,geo,bytes,tmp⟩,protectedMem⟩ := low
  have addr : (p+bump i).toNat = p.toNat+i := addr_sum _ _ (by omega)
  refine ⟨⟨by omega,by omega,?_,tmp.sub i 1 (by decide) hi⟩,
    protectedMem.sub i 1 (by decide) hi⟩
  intro j hj
  have eq : j = 0 := by omega
  subst j
  change (peek y.ram (p+bump i+0#64)).isSome
  rw [BitVec.add_zero]
  exact loop.mem.grows _ (bytes i hi)

end Kernel.Proofs.Direct.PrepQuiet.Clear
