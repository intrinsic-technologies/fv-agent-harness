import Kernel.Proofs.PrepRamBacking
import Kernel.Proofs.PrepCopyHighGuard
import Kernel.Proofs.PrepMemoryKey
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepMemory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {m : Ram} {a p : Addr} {n : Nat}

structure PoolTarget (m : Ram) (a p : Addr) (n : Nat) : Prop where
  path : BusMemory.High a p n
  backed : Backed m ⟨p,n⟩
  declared : ∀ (w : InitialWorld) (q : Addr), Window p.toNat n q → DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w q

theorem PoolTarget.separate (h : PoolTarget m a p n) (b : Addr) (k : Nat)
    (lo : b.toNat + k ≤ 2^30) : Separate p n b k := by
  have := h.path.lo
  exact ⟨h.path.safe.1,by omega,.inr (by omega)⟩

theorem pool_backed (bank : Backed m ⟨0x100000000,0x3f00000000⟩) :
    Backed m ⟨0x100000000,0x800000⟩ := by
  intro q hq
  apply bank
  change 0x100000000 ≤ q.toNat ∧ q.toNat < 0x4000000000
  change 0x100000000 ≤ q.toNat ∧ q.toNat < 0x100800000 at hq
  omega

theorem pool_target (bank : Backed m ⟨0x100000000,0x800000⟩)
    (i n : Nat) (fit : i + n ≤ 0x800000) :
    PoolTarget m (0xffff800100000000 + BitVec.ofNat 64 i)
      (0x100000000 + BitVec.ofNat 64 i) n := by
  have full : BusMemory.High 0xffff800100000000 0x100000000 0x800000 :=
    ⟨by decide,by decide,rfl⟩
  have off : (0x100000000 + BitVec.ofNat 64 i).toNat = 0x100000000 + i :=
    addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)
  refine ⟨full.sub i n fit,?_,?_⟩
  · intro q hq
    apply bank
    change 0x100000000 ≤ q.toNat ∧ q.toNat < 0x100800000
    unfold PhysRange.contains at hq
    dsimp only at hq
    omega
  · intro w q hq
    refine .inr (.inr (.inr (.inl ?_)))
    change 0x100000000 ≤ q.toNat ∧ q.toNat < 0x100000000 + 43 * 2^30
    unfold Window at hq
    omega

theorem pad_target (hw : valid w) (bank : Backed m ⟨0x100000000,0x800000⟩) :
    let n := (w.payload 3).size
    PoolTarget m (0xffff800100000000 + BitVec.ofNat 64 n)
      (0x100000000 + BitVec.ofNat 64 n) (keyPad n) := by
  obtain ⟨len,limit,_⟩ := key_length hw
  dsimp only
  apply pool_target bank
  unfold keyPad
  omega

theorem pad_register (n : Nat) :
    ((-BitVec.ofNat 32 n &&& 0xfff).setWidth 64) = BitVec.ofNat 64 (keyPad n) := by
  rw [addr_eq,BitVec.toNat_setWidth,BitVec.toNat_and,
    show (0xfff : BitVec 32).toNat = 2^12-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_neg,BitVec.toNat_ofNat]
  unfold keyPad
  rw [addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.PrepRam
