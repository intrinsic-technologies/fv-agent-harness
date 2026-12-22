import Harness.Proofs.ServiceLaunchLayout

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace JobChannel.HTTPS.Agent.ServiceElf.Launch
open Kernel.Spec.Elf Kernel.Spec.PacketFilter Kernel.Spec.Guarantees.Definitions

def token (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) ||
    b == 45 || b == 46 || b == 95

def tokenTest (b : UInt8) : Bool :=
  let index := b.toUInt32 + 0xffffffd3
  (b - 0x30 < 10) || ((b &&& 0xdf) + 0xbf < 26) ||
    ((index ≤ 50) && Nat.testBit 0x4000000000003 index.toNat)

theorem tokenTest_eq (b : UInt8) : tokenTest b = token b := by
  have all : ∀ i : Fin 256, tokenTest (UInt8.ofNat i.val) = token (UInt8.ofNat i.val) := by
    decide +kernel
  simpa only [UInt8.ofNat_toNat] using all ⟨b.toNat,b.toNat_lt⟩

def orBytes (p : ByteArray) (start : Nat) : Nat → UInt8
  | 0 => 0
  | n+1 => orBytes p start n ||| baByte p (start+n)

theorem or_zero (x y : UInt8) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← UInt8.toBitVec_inj,UInt8.toBitVec_or,← UInt8.toBitVec_inj (a := x),
    ← UInt8.toBitVec_inj (a := y)]
  exact BitVec.or_eq_zero_iff

theorem orBytes_ne (p : ByteArray) (start n : Nat) :
    orBytes p start n ≠ 0 ↔ ∃ i, i < n ∧ baByte p (start+i) ≠ 0 := by
  induction n with
  | zero => simp [orBytes]
  | succ n ih =>
    rw [orBytes,ne_eq,or_zero,Decidable.not_and_iff_or_not]; rw [ne_eq] at ih; rw [ih]
    constructor
    · rintro (⟨i,hi,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      by_cases eq : i=n
      · subst i; exact .inr h
      · exact .inl ⟨i,by omega,h⟩

theorem mac_ne (p : ByteArray) : orBytes p 1056 6 ≠ 0 ↔ Page.card p ≠ zeroMac := by
  simp only [ne_eq,orBytes,or_zero,eq_self,Page.card,zeroMac,MacAddr.mk.injEq,true_and,and_assoc]

def check (f : Nat → Bool) (init : Bool) : Nat → Bool
  | 0 => init
  | n+1 => if f n then check f init n else false

theorem check_true (f : Nat → Bool) (init : Bool) (n : Nat) :
    check f init n = true ↔ init = true ∧ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [check]
  | succ n ih =>
    rw [check]
    split
    · rename_i yes
      rw [ih]
      exact and_congr_right fun _ => ⟨fun h i lt => by
        by_cases hi : i=n
        · subst i; exact yes
        · exact h i (by omega), fun h i lt => h i (by omega)⟩
    · rename_i no
      exact ⟨by intro bad; contradiction,fun h => (no (h.2 n (by omega))).elim⟩

def macOK (p : ByteArray) : Bool :=
  orBytes p 1056 6 != 0 && baByte p 1056 &&& 1 == 0

theorem mac_eq (p : ByteArray) : macOK p = (Page.card p).isValidUnicast := by
  apply Bool.eq_iff_iff.mpr
  simp only [macOK,MacAddr.isValidUnicast,Bool.and_eq_true,bne_iff_ne,mac_ne]
  rfl

theorem tail_all (p : ByteArray) :
    (∀ i, i < 3034 → baByte p (1062+i) = 0) ↔
     (∀ i, 1062 ≤ i → i < 4096 → baByte p i = 0) := by
  constructor
  · intro all i lo hi
    simpa only [Nat.add_sub_of_le lo] using all (i-1062) (by omega)
  · exact fun all i hi => all _ (by omega) (by omega)

end JobChannel.HTTPS.Agent.ServiceElf.Launch
