import Harness.Proofs.SpecSupport.Network.Fixture

set_option autoImplicit false
namespace JobChannel.Network.TCP
open Kernel.Spec.PacketFilter Fixture

def buffer (bs : Bytes) : ByteArray := ⟨bs.toArray⟩

@[simp] theorem buffer_data (bs : Bytes) : (buffer bs).data.toList = bs := by
  simp [buffer]

@[simp] theorem buffer_size (bs : Bytes) : (buffer bs).size = bs.length := by
  change bs.toArray.size = _
  simp

theorem byte (bs : Bytes) (i : Nat) :
    byteAt (buffer bs) i = bs[i]?.getD 0 := by
  unfold byteAt
  split
  · rename_i h
    have hi : i < bs.length := by simpa using h
    rw [List.getElem?_eq_getElem hi]
    change (bs.toArray)[i]'(by simpa) = bs[i]
    simp
  · rename_i h
    have hi : bs.length ≤ i := by simpa using h
    rw [List.getElem?_eq_none hi]
    rfl

theorem first (pre : Bytes) (a : UInt8) (tail : Bytes) :
    byteAt (buffer (pre ++ a :: tail)) pre.length = a := by
  simp [byte]

theorem second (pre : Bytes) (a b : UInt8) (tail : Bytes) :
    byteAt (buffer (pre ++ a :: b :: tail)) (pre.length + 1) = b := by
  rw [byte,List.getElem?_append_right (by omega)]
  simp

def two (a b : UInt8) : UInt16 := a.toUInt16 <<< 8 ||| b.toUInt16

theorem two_nat (a b : UInt8) : (two a b).toNat = a.toNat * 256 + b.toNat := by
  simp only [two,UInt16.toNat_or,UInt16.toNat_shiftLeft,UInt8.toNat_toUInt16]
  change (a.toNat <<< 8 % 65536 ||| b.toNat) = _
  have lt : a.toNat <<< 8 < 65536 := by have := a.toNat_lt; rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt lt,← Nat.shiftLeft_add_eq_or_of_lt (i:=8) b.toNat_lt,Nat.shiftLeft_eq]

theorem read_two (pre : Bytes) (a b : UInt8) (tail : Bytes) :
    loadBe16 (buffer (pre ++ a :: b :: tail)) pre.length = two a b := by
  rw [loadBe16,first,second]
  rfl

theorem read_16 (pre : Bytes) (n : Nat) (tail : Bytes) :
    loadBe16 (buffer (pre ++ be16 n ++ tail)) pre.length = n.toUInt16 := by
  rw [List.append_assoc,be16,List.cons_append,List.cons_append,List.nil_append,read_two]
  apply UInt16.toNat_inj.mp
  rw [two_nat]
  simp
  omega

theorem four_nat (a b c d : UInt8) :
    (a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32).toNat =
      a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
  simp only [UInt32.toNat_or,UInt32.toNat_shiftLeft,UInt8.toNat_toUInt32]
  change ((a.toNat <<< 24 % 4294967296) ||| (b.toNat <<< 16 % 4294967296) |||
    (c.toNat <<< 8 % 4294967296) ||| d.toNat) = _
  have lt (n : UInt8) (i : Nat) (h : i = 24 ∨ i = 16 ∨ i = 8) :
      n.toNat <<< i < 4294967296 := by
    rw [Nat.shiftLeft_eq]
    have := n.toNat_lt
    rcases h with rfl|rfl|rfl <;> omega
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  rw [Nat.mod_eq_of_lt (lt a 24 (by decide)),Nat.mod_eq_of_lt (lt b 16 (by decide)),
    Nat.mod_eq_of_lt (lt c 8 (by decide)), Nat.or_assoc,Nat.or_assoc,
    ← Nat.shiftLeft_add_eq_or_of_lt (i:=8) d.toNat_lt, Nat.shiftLeft_eq c.toNat,
    ← Nat.shiftLeft_add_eq_or_of_lt (i:=16) (by omega : c.toNat * 2^8 + d.toNat < 2^16),
    Nat.shiftLeft_eq b.toNat,
    ← Nat.shiftLeft_add_eq_or_of_lt (i:=24)
      (by omega : b.toNat * 2^16 + (c.toNat * 2^8 + d.toNat) < 2^24),Nat.shiftLeft_eq]
  omega

theorem read_32 (pre : Bytes) (n : Nat) (tail : Bytes) :
    loadBe32 (buffer (pre ++ be32 n ++ tail)) pre.length = n.toUInt32 := by
  rw [List.append_assoc,loadBe32]
  simp only [byte,List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,Nat.sub_self]
  simp only [be32,be16,List.cons_append,List.nil_append,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  apply UInt32.toNat_inj.mp
  rw [four_nat]
  simp
  omega

end JobChannel.Network.TCP
