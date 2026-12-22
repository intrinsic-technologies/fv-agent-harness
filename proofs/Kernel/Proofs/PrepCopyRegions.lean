import Kernel.Proofs.PrepCopyCallPost
import Kernel.Proofs.PrepCopyHighGuard
import Kernel.Proofs.PrepMemoryRoles

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure CallInput (pc dst d a : Addr) (n : Nat) (x : View) : Prop where
  pc : x.pc = pc
  sp : x.regs[4] = 0x123fef0
  arg : x.regs[7] = dst
  src : x.regs[6] = a
  len : x.regs[2] = bump n
  stack : Backed x.ram ⟨0x123fee0,16⟩
  source : Backed x.ram ⟨a,n⟩
  dest : Backed x.ram ⟨d,n⟩

structure Source (a : Addr) (n : Nat) : Prop where
  lo : 0x100000 ≤ a.toNat
  bound : a.toNat+n ≤ 2^30
  safe : a.toNat+n ≤ 0x1200000 ∨ 0x123fef0 ≤ a.toNat

inductive Target (dst d : Addr) (n : Nat) : Prop
  | low (eq : dst = d) (lo : 0x801000 ≤ d.toNat) (hi : d.toNat+n ≤ 0xe80000)
  | high (path : BusMemory.High dst d n) (hi : d.toNat+n ≤ 0x100000000+43*2^30)

variable {l : Loader} {w : InitialWorld} {m : Ram} {a dst d : Addr}
variable {n i : Nat} {bytes : ByteArray}

theorem Source.of_module (src : LoaderSpan.Module l w m i a bytes) : Source a bytes.size := by
  have safe := (LoaderSpan.safe_disjoint src.safe).2.1
  change 0x1600000 ≤ a.toNat ∨ a.toNat + bytes.size ≤ 0x1200000 at safe
  exact ⟨src.lo,LoaderSpan.safe_bound src.safe,by omega⟩

theorem Source.stack (h : Source a n) : Separate 0x123fee0 16 a n := by
  obtain ⟨_,_,_⟩ := h
  change 0x123fee0 + 16 ≤ 2^64 ∧ a.toNat+n ≤ 2^64 ∧
    (0x123fee0 + 16 ≤ a.toNat ∨ a.toNat+n ≤ 0x123fee0)
  omega

theorem Target.bound (h : Target dst d n) :
    d.toNat+n ≤ 0xe80000 ∨ (2^32 ≤ d.toNat ∧ d.toNat+n ≤ 2^38) := by
  cases h with
  | low _ _ hi => exact .inl hi
  | high path _ => exact .inr ⟨path.lo,path.hi⟩

theorem Target.stack (h : Target dst d n) : Separate 0x123fee0 16 d n := by
  have := h.bound
  change 0x123fee0 + 16 ≤ 2^64 ∧ d.toNat+n ≤ 2^64 ∧
    (0x123fee0 + 16 ≤ d.toNat ∨ d.toNat+n ≤ 0x123fee0)
  omega

theorem Target.declared (h : Target dst d n) (w : InitialWorld) (p : Addr)
    (hp : Window d.toNat n p) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  unfold Window at hp
  cases h with
  | low _ _ _ =>
    apply PrepMemory.low_declared
    unfold PrepMemory.low
    omega
  | high path _ =>
    refine .inr (.inr (.inr (.inl ?_)))
    have := path.lo
    change 0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + 43*2^30
    omega

theorem declared_stack (w : InitialWorld) (p : Addr) (hp : Window 0x123fee0 16 p) :
    DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  right; left
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
  unfold Window at hp
  omega

theorem host_target (hw : valid w) (src : LoaderSpan.Module l w m 2 a (w.payload 3)) :
    Target 0xffff800100000000 0x100000000 (w.payload 3).size ∧
      Separate 0x100000000 (w.payload 3).size a (w.payload 3).size := by
  have ⟨eq,sz,_⟩ := key_length hw
  have bound := (Source.of_module src).bound
  constructor
  · apply Target.high
    · exact ⟨by decide,by change 0x100000000 + (w.payload 3).size ≤ 2^38; omega,rfl⟩
    · change 0x100000000 + (w.payload 3).size ≤ 0x100000000 + 43*2^30
      omega
  · unfold Separate
    have c : (0x100000000 : Addr).toNat = 0x100000000 := rfl
    omega

theorem service_target (hw : valid w) : Target 0x900000 0x900000 w.elfService.size := by
  have := hw.1.serviceElfValid.2.1
  exact .low rfl (by decide) (by change 0x900000 + w.elfService.size ≤ 0xe80000; omega)

theorem tools_target (hw : valid w) : Target 0xb00000 0xb00000 w.elfTools.size := by
  have := hw.1.toolsElfValid.2.1
  exact .low rfl (by decide) (by change 0xb00000 + w.elfTools.size ≤ 0xe80000; omega)

theorem controller_target (hw : valid w) : Target 0xd00000 0xd00000 w.elfController.size := by
  have := hw.1.controllerElfValid.2.1
  exact .low rfl (by decide) (by change 0xd00000 + w.elfController.size ≤ 0xe80000; omega)

theorem seed_target :
    Source 0x123fef8 40 ∧ Target 0x801000 0x801000 40 ∧ Separate 0x801000 40 0x123fef8 40 :=
  ⟨⟨by decide,by decide,by decide⟩,.low rfl (by decide) (by decide),by decide⟩

end Kernel.Proofs.Direct.PrepCopy
