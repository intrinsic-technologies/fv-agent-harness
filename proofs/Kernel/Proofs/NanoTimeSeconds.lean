import X86Proofs.Arith.DivConst
import Kernel.Proofs.Memory

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false

theorem seconds (x : Addr) :
    (mulResult (x >>> 9) 0x44b82fa09b5a53).2 >>> 11 = x / 1000000000 := by
  have bound : x.toNat / 2^9 < 2^55 :=
    Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
  have quotient := div_eq_mul_div_pow (N := 55) (s := 20) (m := 0x44b82fa09b5a53)
    (d := 1953125) bound (by decide) (by decide)
  rw [Nat.div_div_eq_div_mul x.toNat] at quotient
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,mulResult_snd_toNat,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,BitVec.toNat_udiv]
  exact quotient

theorem subSeconds (x : Addr) :
    x - (x / 1000000000) * 1000000000 = x % 1000000000 := by
  have bound : x.toNat / 1000000000 * 1000000000 ≤ x.toNat := Nat.div_mul_le_self _ _
  have prod : ((x / 1000000000) * 1000000000).toNat =
      x.toNat / 1000000000 * 1000000000 := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound x.isLt)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [prod]; exact bound)),prod,
    BitVec.toNat_umod,Nat.mod_eq_sub_mul_div,Nat.mul_comm]
  rfl

end Kernel.Proofs.Direct.NanoTime
