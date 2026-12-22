import Kernel.Proofs.PrepCertBase
import Kernel.Proofs.PrepRamBacking
import Kernel.Proofs.TableFrame

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {m : Ram} {a : Addr} {n : Nat} {w : InitialWorld} {l : Loader} {e : PlatformEnv}

private theorem apart_slice {P : Addr → Prop} (h : Apart P a n)
    (i k : Nat) (fit : i + k ≤ n) (bound : a.toNat + n ≤ 2^30) :
    Apart P (a + BitVec.ofNat 64 i) k := by
  have := addr_sum a i (by omega)
  refine ⟨by omega,?_⟩
  intro p hp
  have sep := h.2 p hp
  omega

theorem read_sub (h : Read m a n) (i k : Nat) (fit : i + k ≤ n) :
    Read m (a + BitVec.ofNat 64 i) k := by
  obtain ⟨bound,⟨lo,wb⟩,mem,safe⟩ := h
  have off := addr_sum a i (by omega)
  refine ⟨by omega,⟨by omega,by omega⟩,?_,apart_slice safe i k fit bound⟩
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact mem _ (by omega)

theorem span_read (safe : SafeSpan ⟨a,n⟩) (back : Backed m ⟨a,n⟩) : Read m a n := by
  have size : a.toNat + n ≤ 2^64 := LoaderSpan.safe_fits safe
  change 4096 ≤ a.toNat ∧ a.toNat + n ≤ 0x40000000 ∧
    (a.toNat + n ≤ 0x9e000 ∨ (0x100000 ≤ a.toNat ∧ a.toNat + n ≤ 0x200000) ∨
    (0x62b000 ≤ a.toNat ∧ a.toNat + n ≤ 0x1200000) ∨ 0x21a00000 ≤ a.toNat) at safe
  refine ⟨safe.2.1,⟨safe.1,by omega⟩,fun _ hi => back _ (LoaderSpan.member size hi),
    size,?_⟩
  intro p hp
  unfold Scratch at hp
  omega

theorem span_store (safe : SafeSpan ⟨a,n⟩) (back : Backed m ⟨a,n⟩) : Store m a n := by
  refine ⟨span_read safe back,LoaderSpan.safe_fits safe,?_⟩
  intro p hp
  have dis := LoaderSpan.safe_disjoint safe
  change (0x62b000 ≤ a.toNat ∨ a.toNat + n ≤ 0x200000) ∧
    (0x1600000 ≤ a.toNat ∨ a.toNat + n ≤ 0x1200000) ∧
    (0x1a00000 ≤ a.toNat ∨ a.toNat + n ≤ 0x1600000) ∧
    (0x21a00000 ≤ a.toNat ∨ a.toNat + n ≤ 0x1a00000) at dis
  rcases hp with code | pt | desc
  · unfold imm inText inRO at code
    omega
  · have ha := BootPT.used.area pt
    unfold BootPT.area at ha
    omega
  · omega

theorem info_read (h : l.Valid w e m) : Read m l.info 52 :=
  let ok := LoaderSpan.info_ok h
  span_read ok.1 ok.2

theorem stack_read_of_backed (back : Backed m ⟨a,n⟩)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x1240000) : Read m a n := by
  have size : a.toNat + n ≤ 2^64 := by omega
  refine ⟨by omega,⟨by omega,.inr (by omega)⟩,fun _ h => back _ (LoaderSpan.member size h),
    size,?_⟩
  intro p hp
  unfold Scratch at hp
  exact .inl (by omega)

theorem stack_store_of_backed (back : Backed m ⟨a,n⟩)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x1240000) : Store m a n := by
  refine ⟨stack_read_of_backed back lo hi,by omega,?_⟩
  intro p hp
  rcases hp with code | pt | desc
  · unfold imm inText inRO at code
    omega
  · have ha := BootPT.used.area pt
    unfold BootPT.area at ha
    omega
  · omega

theorem low_backed (bank : Backed m ⟨0x100000,0x3ff00000⟩)
    (lo : 0x100000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x40000000) : Backed m ⟨a,n⟩ := by
  intro p hp
  apply bank
  change a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n at hp
  change 0x100000 ≤ p.toNat ∧ p.toNat < 0x40000000
  omega

theorem stack_store (bank : Backed m ⟨0x100000,0x3ff00000⟩)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x1240000) : Store m a n :=
  stack_store_of_backed (low_backed bank (by omega) (by omega)) lo hi

theorem stack_read (bank : Backed m ⟨0x100000,0x3ff00000⟩)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x1240000) : Read m a n :=
  (stack_store bank lo hi).1

theorem stack_declared (w : InitialWorld) {p : Addr}
    (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat < 0x1240000) : DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
  right; left
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
  omega

theorem stack_permit {bits : Nat} (v : BitVec bits)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat+bits/8 ≤ 0x1240000) :
    Permit w l (.store a v) := by
  intro p hl hu
  exact .inl (stack_declared w (by omega) (by omega))

end Kernel.Proofs.Direct.PrepRam
