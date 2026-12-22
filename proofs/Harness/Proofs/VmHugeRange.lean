import Harness.Proofs.HugeMath
import Harness.Proofs.ProbePages

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.VmClock
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.PageTable

def hugeCount (len : BitVec 64) := (len.toNat + 0x1fffff) / 0x200000

def hugeRange (s : Fin 16) (v len : BitVec 64) :=
  hugeVaBase ≤ v.toNat ∧ v.toNat % hugePageSize = 0 ∧
  v.toNat < hugeVaBase + hugeBytes s ∧ v.toNat + len.toNat ≤ hugeVaBase + hugeBytes s

instance (s : Fin 16) (v len : BitVec 64) : Decidable (hugeRange s v len) := by
  unfold hugeRange; infer_instance

theorem hugeBound (s : Fin 16) : 0 < hugeBytes s ∧ hugeBytes s ≤ 32 * 2^30 := by
  rw [←(Hybrid.user_huge_bytes s).1,(Hybrid.user_huge_bytes s).2]
  unfold hugePageSize
  split <;> decide

theorem hugeMask (a : Nat) : a &&& 0xffffffffffe00000 = (a / 2^21 % 2^43) * 2^21 := by
  have hi := Nat.and_div_two_pow (a := a) (b := 0xffffffffffe00000) (n := 21)
  have lo := Nat.and_mod_two_pow (a := a) (b := 0xffffffffffe00000) (n := 21)
  change _ = _ &&& (2^43-1) at hi
  change _ = _ &&& 0 at lo
  rw [Nat.and_two_pow_sub_one_eq_mod] at hi
  rw [Nat.and_zero] at lo
  omega

theorem hugeRound {s : Fin 16} {len : BitVec 64} (nz : len ≠ 0) (ok : len.toNat ≤ hugeBytes s) :
    (len + 0x1fffff) &&& 0xffffffffffe00000 = BitVec.ofNat 64 (0x200000 * hugeCount len) ∧
    0 < hugeCount len ∧ hugeCount len ≤ Hybrid.hugePages s := by
  have pos : len.toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
  rw [←(Hybrid.user_huge_bytes s).1] at ok
  have bd := Hybrid.hugePages_le s
  unfold hugePageSize at ok
  have count : hugeCount len = (0x1fffff + len.toNat) / 0x200000 := by
    unfold hugeCount
    rw [Nat.add_comm]
  rw [count, BitVec.add_comm]
  refine ⟨?_,by omega,by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_add]
  change ((0x1fffff + len.toNat) % 2^64 &&& 0xffffffffffe00000) =
    (0x200000 * ((0x1fffff + len.toNat) / 0x200000)) % 2^64
  rw [hugeMask]
  omega

theorem hugeRoundRange {s : Fin 16} {v len : BitVec 64} (nz : len ≠ 0) (ok : hugeRange s v len) :
    v = hugeVaAt (hugeIndex v) ∧
    (len + 0x1fffff) &&& 0xffffffffffe00000 = BitVec.ofNat 64 (0x200000 * hugeCount len) ∧
    hugeIndex v + hugeCount len ≤ Hybrid.hugePages s ∧ 0 < hugeCount len := by
  unfold hugeRange at ok
  obtain ⟨rounded,pos,_⟩ := hugeRound (s := s) nz (by omega)
  rw [←(Hybrid.user_huge_bytes s).1] at ok
  have bd := Hybrid.hugePages_le s
  unfold hugePageSize hugeVaBase at ok
  refine ⟨?_,rounded,?_,pos⟩
  · apply BitVec.eq_of_toNat_eq
    unfold hugeIndex hugePageSize hugeVaBase
    rw [hugeVaNat (by omega)]
    unfold hugePageSize hugeVaBase
    omega
  · unfold hugeCount hugeIndex hugePageSize hugeVaBase
    omega

theorem hugeEndNat (s : Fin 16) :
    (BitVec.ofNat 64 (hugeBytes s) + 0x200000000).toNat = hugeVaBase + hugeBytes s := by
  have bd := hugeBound s
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  change (hugeBytes s % 2^64 + 0x200000000) % 2^64 = 0x200000000 + hugeBytes s
  omega

theorem hugeAligned (v : BitVec 64) : (v <<< 43 == 0) = decide (v.toNat % hugePageSize = 0) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,
    BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  change v.toNat * 2^43 % 2^64 = 0 ↔ v.toNat % 0x200000 = 0
  omega

theorem hugeLowBits (v : BitVec 64) :
    (((v.setWidth 32).setWidth 64).setWidth 32 &&& 0x1fffff) = 0 ↔
      v.toNat % hugePageSize = 0 := by
  rw [←BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  change (v.toNat % 2^32 % 2^64 % 2^32 &&& (2^21-1)) = 0 ↔ v.toNat % 0x200000 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

end JobChannel.HTTPS.Agent.Low.VmClock
