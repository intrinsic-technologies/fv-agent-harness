import Kernel.Proofs.Memory
import X86Proofs.Core.Bits

namespace Kernel.Proofs.Direct.Allocation
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def bits (i j : Nat) : Addr :=
  BitVec.ofNat 64 (2 ^ min 64 (i - 64*j) - 1)

variable {i j k : Nat}

theorem bits_get (i j : Nat) (hk : k < 64) :
    (bits i j).getLsbD k = decide (64*j+k < i) := by
  rw [bits, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp only [hk, decide_true, Bool.true_and, decide_eq_decide]
  omega

theorem bits_present (i j : Nat) (hk : k < 64) :
    (bits i j).getLsbD k = true ↔ 64*j+k < i := by
  rw [bits_get i j hk, decide_eq_true_eq]

theorem bits_empty (h : i ≤ 64*j) : bits i j = 0 := by
  rw [bits, Nat.sub_eq_zero_of_le h]
  rfl

theorem bits_zero (j : Nat) : bits 0 j = 0 :=
  bits_empty (Nat.zero_le _)

theorem bits_other (h : j ≠ i / 64) : bits (i+1) j = bits i j := by
  unfold bits
  rw [show min 64 (i+1-64*j) = min 64 (i-64*j) by omega]

theorem bits_next (i : Nat) :
    bits i (i/64) ||| (1#64 <<< (i%64)) = bits (i+1) (i/64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_or, BitVec.shiftLeft_eq_mul_twoPow, BitVec.one_mul,
    bits_get _ _ hk, bits_get _ _ hk, BitVec.getLsbD_twoPow]
  rw [Bool.eq_iff_iff]
  simp [Bool.or_eq_true] <;> omega

end Kernel.Proofs.Direct.Allocation
