import Harness.Spec.Channel.Protocol

set_option autoImplicit false
namespace JobChannel

def le32 (n : Nat) : Bytes :=
  [n.toUInt8, (n/256).toUInt8, (n/65536).toUInt8, (n/16777216).toUInt8]

def read32 (b₀ b₁ b₂ b₃ : UInt8) : Nat :=
  b₀.toNat + b₁.toNat * 256 + b₂.toNat * 65536 + b₃.toNat * 16777216

theorem le32_exact {n : Nat} (h : n < 2^32) :
    read32 n.toUInt8 (n/256).toUInt8 (n/65536).toUInt8 (n/16777216).toUInt8 = n := by
  simp only [read32, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem le32_read32 (a b c d : UInt8) : le32 (read32 a b c d) = [a,b,c,d] := by
  have ha : a.toNat < 256 := a.toNat_lt_size
  have hb : b.toNat < 256 := b.toNat_lt_size
  have hc : c.toNat < 256 := c.toNat_lt_size
  have hd : d.toNat < 256 := d.toNat_lt_size
  simp only [le32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [read32, Nat.toUInt8, UInt8.toNat_ofNat'] <;> omega

end JobChannel
