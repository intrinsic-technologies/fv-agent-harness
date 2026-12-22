import Kernel.Proofs.PrepParamsDigits
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepParams
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem low_byte (v : BitVec 8) (x : Addr) : (mergeGPR 8 v x).setWidth 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change ((X86.Runtime.setSlice x 0 8 v).setWidth 8).getLsbD k = _
  rw [BitVec.getLsbD_setWidth,getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [hk]

theorem cmp_ja {n : Nat} (x y : BitVec n) :
    condHolds 7 (cmpSpec x y) = decide (y.toNat < x.toNat) := by
  rw [condHolds_7,cmpSpec_ZF]
  change (!(decide (x.toNat < y.toNat) || (x == y))) = _
  by_cases eq : x = y
  · simp [eq]
  · have ne : x.toNat ≠ y.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.mpr eq, Bool.or_false]
    by_cases lt : x.toNat < y.toNat
    · simp [lt, Nat.not_lt.mpr (Nat.le_of_lt lt)]
    · simp [lt, show y.toNat < x.toNat by omega]

theorem cmp_jbe {n : Nat} (x y : BitVec n) :
    condHolds 6 (cmpSpec x y) = decide (x.toNat ≤ y.toNat) := by
  have ja := cmp_ja x y
  rw [condHolds_7] at ja
  rw [condHolds_6, ← Bool.not_not ((cmpSpec x y).CF || (cmpSpec x y).ZF), ja]
  simp [← decide_not, Nat.not_lt]

theorem cmp_jb {n : Nat} (x y : BitVec n) :
    condHolds 2 (cmpSpec x y) = decide (x.toNat < y.toNat) := rfl

theorem cmp_jae {n : Nat} (x y : BitVec n) :
    condHolds 3 (cmpSpec x y) = decide (y.toNat ≤ x.toNat) := by
  change (!decide (x.toNat < y.toNat)) = _
  simp [← decide_not, Nat.not_lt]

theorem cmp_je {n : Nat} (x y : BitVec n) :
    condHolds 4 (cmpSpec x y) = (x == y) := cmpSpec_ZF x y

theorem test_je {n : Nat} (af : Bool) (x : BitVec n) :
    condHolds 4 (testSpec af x x) = (x == 0) := by
  change (x &&& x == 0) = _
  rw [BitVec.and_self]

theorem decimal_value {d : Nat} (hd : d < 10) :
    (digit d).toBitVec + 0xd0 = BitVec.ofNat 8 d ∧
      condHolds 7 (cmpSpec (BitVec.ofNat 8 d) 9) = false := by
  have small : ∀ i : Fin 10, (digit i.val).toBitVec + 0xd0 = BitVec.ofNat 8 i.val ∧
      condHolds 7 (cmpSpec (BitVec.ofNat 8 i.val) 9) = false := by decide +kernel
  exact small ⟨d,hd⟩

theorem decimal_overflow {k d : Nat} (hd : d < 10) (ok : Fits k d) :
    let f := cmpSpec (bump k) 0x1999999999999999
    condHolds 7 f = false ∧
    (condHolds 5 f = false → condHolds 7 (cmpSpec (BitVec.ofNat 8 d) 5) = false) := by
  obtain ⟨le,last⟩ := ok
  have num : (bump k).toNat = k := addr_nat (by omega)
  dsimp only
  rw [cmp_ja,num,neq_branch,cmp_ja]
  simp only [BitVec.reduceToNat,BitVec.toNat_ofNat, Bool.not_eq_false', beq_iff_eq, decide_eq_false_iff_not]
  constructor
  · omega
  · intro eq
    have same := congrArg BitVec.toNat eq
    rw [num] at same
    change k = 0x1999999999999999 at same
    have := last same
    omega

theorem epoch_lea (k d : Nat) :
    bump d + ((bump k + (bump k <<< 2)) <<< 1) = bump (k * 10 + d) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 d + ((BitVec.ofNat 64 k + BitVec.ofNat 64 k * BitVec.ofNat 64 4) *
    BitVec.ofNat 64 2) = BitVec.ofNat 64 (k * 10 + d)
  rw [← BitVec.ofNat_mul,← BitVec.ofNat_add,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  congr 1
  omega

def HexCase (b : UInt8) (d : Nat) : Prop :=
  let c := b.toBitVec.setWidth 32
  let number := condHolds 2 (cmpSpec ((c + 0xffffffd0).setWidth 8) 10)
  (number = true ∧ 0xffffffd0 + c = BitVec.ofNat 32 d) ∨
  (number = false ∧ condHolds 6 (cmpSpec ((c + 0xffffff9f).setWidth 8) 5) = true ∧
    0xffffffa9 + c = BitVec.ofNat 32 d)

instance (b : UInt8) (d : Nat) : Decidable (HexCase b d) := by
  unfold HexCase
  infer_instance

theorem hex_case {d : Nat} (hd : d < 16) : HexCase (hex d) d := by
  have small : ∀ i : Fin 16, HexCase (hex i.val) i.val := by decide +kernel
  exact small ⟨d,hd⟩

theorem pair_cases (b : UInt8) :
    HexCase (hex (b.toNat / 16)) (b.toNat / 16) ∧
    HexCase (hex (b.toNat % 16)) (b.toNat % 16) := by
  have := b.toNat_lt
  exact ⟨hex_case (by omega),hex_case (by omega)⟩

end Kernel.Proofs.Direct.PrepParams
