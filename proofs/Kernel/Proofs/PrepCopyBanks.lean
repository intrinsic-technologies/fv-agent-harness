import Kernel.Proofs.PrepCopyRegions

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {x y : View} {n : Nat} {pc ret dst d a : Addr}

theorem CallInput.of_banks (lo : Backed x.ram ⟨0x100000,0x3ff00000⟩)
    (hi : Backed x.ram ⟨0x100000000,0x3f00000000⟩)
    (src : Source a n) (t : Target dst d n)
    (ip : x.pc = pc) (sp : x.regs[4] = 0x123fef0) (arg : x.regs[7] = dst)
    (srcReg : x.regs[6] = a) (len : x.regs[2] = bump n) :
    CallInput pc dst d a n x := by
  refine ⟨ip,sp,arg,srcReg,len,?_,?_,?_⟩
  · intro p hp
    change 0x123fee0 ≤ p.toNat ∧ p.toNat < 0x123fee0+16 at hp
    apply lo
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
    omega
  · intro p hp
    change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat+n at hp
    apply lo
    change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
    have := src.lo
    have := src.bound
    omega
  · intro p hp
    change d.toNat ≤ p.toNat ∧ p.toNat < d.toNat+n at hp
    cases t with
    | low _ _ _ =>
      apply lo
      change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
      omega
    | high path _ =>
      apply hi
      change 0x100000000 ≤ p.toNat ∧ p.toNat < 0x4000000000
      have := path.lo
      have := path.hi
      omega

theorem CallPost.backed (h : CallPost ret dst d a n x y) {r : PhysRange}
    (back : Backed x.ram r) : Backed y.ram r :=
  fun p hp => h.present p (back p hp)

end Kernel.Proofs.Direct.PrepCopy
