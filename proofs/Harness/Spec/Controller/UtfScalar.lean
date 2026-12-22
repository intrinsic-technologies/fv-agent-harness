import Harness.Spec.Channel.Harness.Batch
import Init.Data.ByteArray.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
namespace JobChannel.Controller.UTF8

def widthAfter (b : UInt8) : Nat :=
  if b.toNat < 0xe0 then 1 else if b.toNat < 0xf0 then 2 else 3

def Continuation (b : UInt8) := 0x80 ≤ b.toNat ∧ b.toNat < 0xc0

structure Scalar (x y : UInt8) (ys : Bytes) : Prop where
  low : 0xc2 ≤ x.toNat
  high : x.toNat ≤ 0xf4
  count : (y :: ys).length = widthAfter x
  checked : ∀ z ∈ y :: ys, Continuation z
  shortest3 : x.toNat = 0xe0 → 0xa0 ≤ y.toNat
  scalar3 : x.toNat = 0xed → y.toNat < 0xa0
  shortest4 : x.toNat = 0xf0 → 0x90 ≤ y.toNat
  scalar4 : x.toNat = 0xf4 → y.toNat < 0x90

/-- The controller excludes U+0000 even though it is a Unicode scalar. -/
inductive Units : Bytes → Prop where
  | nil : Units []
  | ascii {x : UInt8} {tail : Bytes} (lo : x ≠ 0) (hi : x.toNat < 128)
      (next : Units tail) : Units (x :: tail)
  | more {x y : UInt8} {ys tail : Bytes} (first : Scalar x y ys) (next : Units tail) :
      Units (x :: ((y :: ys) ++ tail))

private theorem one (c : Char) (tail : Bytes)
    (zero : 0 ∉ String.utf8EncodeChar c) (ok : Units tail) :
    Units (String.utf8EncodeChar c ++ tail) := by
  have value : c.toNat = c.val.toNat := rfl
  have valid := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at valid
  unfold String.utf8EncodeChar at zero ⊢
  dsimp only at zero ⊢
  split
  · rename_i h
    simp only [ite_eq_left h, List.mem_singleton] at zero
    exact .ascii (Ne.symm zero) (by simp only [UInt8.toNat_ofNat']; omega) ok
  split
  · refine .more (ys := []) ?_ ok
    constructor <;> simp [widthAfter, Continuation] <;> (try split) <;> omega
  split
  · refine .more (ys := [UInt8.ofNat (c.val.toNat % 64 + 128)]) ?_ ok
    constructor <;> simp [widthAfter, Continuation] <;> (try split) <;> (try split) <;> omega
  · refine .more (ys := [UInt8.ofNat (c.val.toNat / 64 % 64 + 128),
        UInt8.ofNat (c.val.toNat % 64 + 128)]) ?_ ok
    constructor <;> simp [widthAfter, Continuation] <;> (try split) <;> (try split) <;> omega

theorem units {b : Bytes} (ok : Harness.text b = true) : Units b := by
  simp [Harness.text] at ok
  obtain ⟨zero,decoded⟩ := ok
  unfold String.fromUTF8? at decoded
  split at decoded
  · rename_i h
    obtain ⟨l,e⟩ := h
    have eq : b = l.flatMap String.utf8EncodeChar := by
      simpa only [List.utf8Encode, List.data_toByteArray, List.toList_toArray] using congrArg (fun x => x.data.toList) e
    rw [eq] at zero ⊢
    clear decoded e eq
    induction l with
    | nil => exact .nil
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.mem_append, not_or] at zero
      exact one c _ zero.1 (ih zero.2)
  · contradiction

end JobChannel.Controller.UTF8
