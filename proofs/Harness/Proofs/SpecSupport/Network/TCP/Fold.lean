import Harness.Proofs.SpecSupport.Network.TCP.Words

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

def carry (x : Nat) := x % 65536 + x / 65536

private theorem half (x : UInt32) :
    ((x &&& (65535 : UInt32)) + (x >>> (16 : UInt32))).toNat = carry x.toNat := by
  simp only [UInt32.toNat_add,UInt32.toNat_and,UInt32.toNat_shiftRight]
  change ((x.toNat &&& (2^16 - 1)) + (x.toNat >>> 16)) % 4294967296 = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have hx : x.toNat < 4294967296 := x.toNat_lt
  unfold carry
  omega

theorem folded (x : UInt32) :
    (csumFold x).toNat = 65535 - carry (carry x.toNat) := by
  simp only [csumFold,UInt16.toNat_not,UInt32.toNat_toUInt16,half]
  change 65535 - carry (carry x.toNat) % 65536 = _
  have hx : x.toNat < 4294967296 := x.toNat_lt
  unfold carry
  omega

theorem cleared (x : Nat) (size : x ≤ 1514 * 65535) :
    csumFold (x + (csumFold x.toUInt32).toNat).toUInt32 = 0 := by
  apply UInt16.toNat_inj.mp
  rw [folded,folded]
  change 65535 - carry (carry ((x + (65535 - carry (carry (x % 4294967296)))) % 4294967296)) = 0
  rw [Nat.mod_eq_of_lt (by omega : x < 4294967296)]
  let q := x / 65536 + carry x / 65536
  have low : q ≤ 65535 := by unfold q carry; omega
  have code : x + (65535 - carry (carry x)) = 65535 - q + q * 65536 := by
    unfold q carry
    omega
  have fits : 65535 - q + q * 65536 < 4294967296 := by omega
  have b : 65535 - q < 65536 := by omega
  rw [code,Nat.mod_eq_of_lt fits]
  have sum : carry (65535 - q + q * 65536) = 65535 := by
    rw [carry,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b,
      Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt b]
    omega
  rw [sum]
  decide

end JobChannel.Network.TCP
