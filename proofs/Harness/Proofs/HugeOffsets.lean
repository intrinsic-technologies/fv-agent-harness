import Harness.Proofs.HugeMath

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.Low.VmClock
open Harness.Spec.Runtime Kernel.Spec.Layout Kernel.Spec.PageTable

variable {s : Fin 16} {i n : Nat}

theorem hugeVaStep (i n : Nat) :
    BitVec.ofNat 64 (0x200000*n) + hugeVaAt i = hugeVaAt (i+n) := by
  unfold hugeVaAt hugePageSize
  rw [←BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem hugeVaSucc (i : Nat) : hugeVaAt i + 0x200000 = hugeVaAt (i+1) := by
  rw [BitVec.add_comm]
  exact hugeVaStep i 1

theorem hugeVaStop (s : Fin 16) :
    BitVec.ofNat 64 (hugeBytes s) + 0x200000000 = hugeVaAt (Hybrid.hugePages s) := by
  rw [←(Hybrid.user_huge_bytes s).1]
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 hugeVaBase = _
  rw [←BitVec.ofNat_add,Nat.add_comm]
  unfold hugeVaAt
  rw [Nat.mul_comm]

theorem hugeVaOrder {j : Nat} (hi : i ≤ 16384) (hj : j ≤ 16384) :
    (hugeVaAt i).toNat < (hugeVaAt j).toNat ↔ i < j := by
  rw [hugeVaNat hi,hugeVaNat hj]
  unfold hugePageSize
  omega

theorem hugeVaMask (hi : i ≤ 16384) :
    hugeVaAt i &&& 0xffffffffffe00000 = hugeVaAt i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,hugeVaNat hi]
  have decomp (a : Nat) : a &&& 0xffffffffffe00000 = (a / 2^21 % 2^43) * 2^21 := by
    have top := Nat.and_div_two_pow (a := a) (b := 0xffffffffffe00000) (n := 21)
    have bot := Nat.and_mod_two_pow (a := a) (b := 0xffffffffffe00000) (n := 21)
    change _ = _ &&& (2^43-1) at top
    change _ = _ &&& 0 at bot
    rw [Nat.and_two_pow_sub_one_eq_mod] at top
    rw [Nat.and_zero] at bot
    omega
  change (hugeVaBase + i * hugePageSize) &&& 0xffffffffffe00000 = _
  rw [decomp]
  unfold hugeVaBase hugePageSize
  omega

theorem hugeVaAlign (hi : i ≤ 16384) :
    (hugeVaAt i).setWidth 32 &&& 0x1fffff = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_setWidth,hugeVaNat hi]
  change (hugeVaBase + i * hugePageSize) % 2^32 &&& (2^21-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold hugeVaBase hugePageSize
  omega

theorem hugeVaOffset (hi : i ≤ 16384) :
    hugeVaAt i + 0xfffffffe00000000 = BitVec.ofNat 64 (i * hugePageSize) ∧
    (hugeVaAt i + 0xfffffffe00000000) >>> 18 = BitVec.ofNat 64 (8*i) ∧
    (hugeVaAt i + 0xfffffffe00000000) >>> 21 = BitVec.ofNat 64 i := by
  have e : (hugeVaAt i + 0xfffffffe00000000).toNat = i * hugePageSize := by
    rw [BitVec.toNat_add,hugeVaNat hi]
    change (0x200000000 + i * hugePageSize + 0xfffffffe00000000) % 2^64 = _
    unfold hugePageSize
    omega
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq
  · rw [e,BitVec.toNat_ofNat]
    unfold hugePageSize
    omega
  · rw [BitVec.toNat_ushiftRight,e,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    unfold hugePageSize
    omega
  · rw [BitVec.toNat_ushiftRight,e,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    unfold hugePageSize
    omega

theorem hugePhysOffset (s : Fin 16) (hi : i ≤ 16384) :
    c6iMetalLayout.slotBase s + (hugeVaAt i + 0xfffffffe00000000) + 0x4000000 = hugePhys s i := by
  rw [(hugeVaOffset hi).1,BitVec.add_assoc]
  change _ + (BitVec.ofNat 64 _ + BitVec.ofNat 64 userWindowSize) = _
  rw [←BitVec.ofNat_add,Nat.add_comm]
  rfl

def hugeCursor (j : Nat) := BitVec.ofNat 64 (4096*j) - 4096

theorem hugeCursorNext (j : Nat) : hugeCursor j + 4096 = hugeCursor (j+1) := by
  unfold hugeCursor
  rw [BitVec.sub_add_cancel, Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]
  exact (BitVec.add_sub_cancel _ _).symm

theorem hugeCursorPtr (a : BitVec 64) (j : Nat) :
    a + hugeCursor j + 4096 = a + BitVec.ofNat 64 (4096*j) := by
  rw [BitVec.add_assoc,hugeCursor,BitVec.sub_add_cancel]

theorem hugeCursorTest (j : Nat) (lt : j < 512) :
    (hugeCursor (j+1)).toNat < 0x1ff000 ↔ j+1 < 512 := by
  rw [←hugeCursorNext,hugeCursor,BitVec.sub_add_cancel,BitVec.toNat_ofNat]
  omega

end JobChannel.HTTPS.Agent.Low.VmClock
