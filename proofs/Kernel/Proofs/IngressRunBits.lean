import Kernel.Proofs.IngressRunFilter

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Kernel.Proofs.Direct.IngressFilter

open Kernel.Spec.PacketFilter

theorem size_guard (len : BitVec 64) :
    len - 54 ≤ 1460 ↔ 54 ≤ len.toNat ∧ len.toNat ≤ 1514 := by
  rw [BitVec.le_def, BitVec.toNat_sub]
  change (2^64 - 54 + len.toNat) % 2^64 ≤ 1460 ↔ _
  omega

def sign (a b : Nat) : BitVec 32 :=
  (BitVec.ofNat 32 a - BitVec.ofNat 32 b) >>> 31

theorem sign_eq {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    sign a b = if b ≤ a then 0 else 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [sign, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  split
  · change _ = 0
    omega
  · change _ = 1
    omega

theorem masked (x : BitVec 32) {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    x &&& (sign a b - 1) = if b ≤ a then x else 0 := by
  rw [sign_eq ha hb]
  split
  · exact BitVec.and_allOnes
  · exact BitVec.and_zero

theorem clamp (total : UInt16) :
    (total.toBitVec.setWidth 32 - 20) &&& (sign total.toNat 20 - 1) =
      BitVec.ofNat 32 (total.toNat - 20) := by
  have ht := total.toNat_lt
  rw [masked _ (by omega) (by decide)]
  apply BitVec.eq_of_toNat_eq
  split <;> simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt16.toNat_toBitVec, show (20 : BitVec 32).toNat = 20 by rfl,
    show (0 : BitVec 32).toNat = 0 by rfl] <;> omega

theorem length_tests (total : UInt16) (offset : UInt8) {len : Nat} (bound : len ≤ 1514) :
    let t := total.toNat
    let n := t - 20
    let d := (offset >>> 4).toNat
    (sign t 40 = 0 ↔ 40 ≤ t) ∧ (sign len (14+t) = 0 ↔ 14+t ≤ len) ∧
    (sign d 5 = 0 ↔ 5 ≤ d) ∧ (sign n (4*d) = 0 ↔ 4*d ≤ n) := by
  have ht := total.toNat_lt
  have hd := (offset >>> 4).toNat_lt
  have test (a b : Nat) (ha : a < 2^31) (hb : b < 2^31) :
      sign a b = 0 ↔ b ≤ a := by
    rw [sign_eq ha hb]
    split <;> simp_all
  exact ⟨test _ _ (by omega) (by decide), test _ _ (by omega) (by omega),
    test _ _ (by omega) (by decide), test _ _ (by omega) (by omega)⟩

theorem word_bytes (f : ByteArray) (i : Nat) :
    ((byteAt f i).toBitVec.setWidth 32 <<< 8) +
      (byteAt f (i+1)).toBitVec.setWidth 32 = (loadBe16 f i).toUInt32.toBitVec := by
  generalize ha : byteAt f i = a
  generalize hb : byteAt f (i+1) = b
  unfold loadBe16
  rw [ha, hb]
  change _ = ((a.toBitVec.setWidth 16 <<< 8) ||| b.toBitVec.setWidth 16).setWidth 32
  have small (x : UInt8) {w : Nat} (h : 8 ≤ w) : (x.toBitVec.setWidth w).toNat = x.toBitVec.toNat :=
    by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.toBitVec.isLt
      (Nat.pow_le_pow_right (by decide) h))]
  have shift (w : Nat) (h : 16 ≤ w) :
      (a.toBitVec.setWidth w <<< 8).toNat = a.toBitVec.toNat <<< 8 := by
    rw [BitVec.toNat_shiftLeft, small _ (by omega), Nat.mod_eq_of_lt]
    have high : 2^16 ≤ 2^w := Nat.pow_le_pow_right (by decide) h
    rw [Nat.shiftLeft_eq]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, small b (by decide), BitVec.toNat_setWidth, BitVec.toNat_or,
    shift 32 (by decide), shift 16 (by decide), small b (by decide),
    Nat.shiftLeft_add_eq_or_of_lt b.toBitVec.isLt]

def maskedByte (f : ByteArray) (n i k : Nat) : BitVec 32 :=
  let diff := BitVec.ofNat 32 (33+n) - BitVec.ofNat 32 k - BitVec.ofNat 32 i
  (byteAt f (i+k)).toBitVec.setWidth 32 &&& ((diff >>> 31) - 1)

theorem maskedByte_eq (f : ByteArray) {n i k : Nat} (hn : n ≤ 65535) (hi : i+k ≤ 1514) :
    maskedByte f n i k =
      if i+k < 34+n then (byteAt f (i+k)).toBitVec.setWidth 32 else 0 := by
  unfold maskedByte
  rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm k i]
  simp only [show i+k < 34+n ↔ i+k ≤ 33+n by omega]
  exact masked (a := 33+n) (b := i+k) _ (by omega) (by omega)

theorem masked_pair (f : ByteArray) {n i : Nat} (hn : n ≤ 65535) (hi : i+1 < 1514)
    (u : UInt32) :
    u.toBitVec + (maskedByte f n i 0 <<< 8) + maskedByte f n i 1 =
      (addWord f i (34+n-i) u).toBitVec := by
  rw [maskedByte_eq _ hn (by omega), maskedByte_eq _ hn (by omega), Nat.add_zero]
  by_cases pair : i+1 < 34+n
  · rw [ite_eq_left (by omega), ite_eq_left pair, BitVec.add_assoc, word_bytes,
      show 34+n-i = (34+n-i-2)+2 by omega, addWord]
    rfl
  · rw [ite_eq_right pair, show ∀ x : BitVec 32, x + 0 = x from fun x => BitVec.add_zero x]
    split
    · rw [show 34+n-i = 1 by omega, addWord]
      rfl
    · rw [show 34+n-i = 0 by omega, addWord]
      exact BitVec.add_zero _

theorem masked_last (f : ByteArray) {n i : Nat} (hn : n ≤ 65535) (hi : i < 1514)
    (u : UInt32) :
    u.toBitVec + (maskedByte f n i 0 <<< 8) =
      (addWord f i (min (34+n-i) 1) u).toBitVec := by
  rw [maskedByte_eq _ hn (by omega), Nat.add_zero]
  split
  · rw [show min (34+n-i) 1 = 1 by omega, addWord]
    rfl
  · rw [show min (34+n-i) 1 = 0 by omega, addWord]
    exact BitVec.add_zero _

def bitsLoop (f : ByteArray) (n i : Nat) : Nat → BitVec 32 → BitVec 32
  | 0, acc => acc
  | 1, acc => acc + (maskedByte f n i 0 <<< 8)
  | fuel+2, acc =>
    bitsLoop f n (i+2) fuel (acc + (maskedByte f n i 0 <<< 8) + maskedByte f n i 1)

theorem bitsLoop_eq (f : ByteArray) {n : Nat} (hn : n ≤ 65535) (i fuel : Nat)
    (u : UInt32) (bound : i + fuel ≤ 1514) :
    bitsLoop f n i fuel u.toBitVec = (loop f i (34+n-i) fuel u).1.toBitVec := by
  induction fuel using Nat.strongRecOn generalizing i u with
  | ind fuel ih =>
    match fuel with
    | 0 => rfl
    | 1 => exact masked_last _ hn (by omega) _
    | j+2 =>
      simp only [bitsLoop, loop]
      rw [masked_pair _ hn (by omega), ih j (by omega) (i+2) _ (by omega),
        show 34+n-(i+2) = 34+n-i-2 by omega]

end Kernel.Proofs.Direct.IngressFilter
