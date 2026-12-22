import Kernel.Spec.GrubBoot.Loader

namespace Kernel.Proofs.Direct.PrepParams
open Kernel.Spec.Platform Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def digit (d : Nat) : UInt8 := (48 + d).toUInt8

def Fits (k d : Nat) : Prop :=
  k ≤ 0x1999999999999999 ∧ (k = 0x1999999999999999 → d ≤ 5)

theorem fits_iff {k d : Nat} (hd : d < 10) : Fits k d ↔ k * 10 + d < 2^64 := by
  unfold Fits
  omega

inductive Decimal : List UInt8 → Nat → Prop
  | first {d : Nat} (hd : d < 10) : Decimal [digit d] d
  | step {xs : List UInt8} {k d : Nat} (prev : Decimal xs k) (nz : k ≠ 0)
      (hd : d < 10) (ok : Fits k d) : Decimal (xs ++ [digit d]) (k * 10 + d)

private theorem repr_digit {d : Nat} (hd : d < 10) :
    d.repr.toUTF8.data.toList = [digit d] := by
  have small : ∀ i : Fin 10, i.val.repr.toUTF8.data.toList = [digit i.val] := by
    decide +kernel
  exact small ⟨d,hd⟩

private theorem bytes_append (s t : String) :
    (s ++ t).toUTF8.data.toList = s.toUTF8.data.toList ++ t.toUTF8.data.toList :=
  ByteArray.toList_data_append

theorem decimal_repr (n : Nat) (hn : n < 2^64) : Decimal n.repr.toUTF8.data.toList n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < 10
    · rw [repr_digit small]
      exact .first small
    · have hd : n % 10 < 10 := by omega
      rw [Nat.repr_eq_repr_append_repr (by omega : 10 ≤ n), bytes_append, repr_digit hd]
      have prev := ih (n / 10) (by omega) (by omega)
      have next := Decimal.step prev (by omega) hd ((fits_iff hd).mpr (by omega))
      rw [show n / 10 * 10 + n % 10 = n by omega] at next
      exact next

theorem digit_value {d : Nat} (hd : d < 10) : (digit d).toNat = 48 + d := by
  simp only [digit, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem Decimal.canonical {xs : List UInt8} {n : Nat} (h : Decimal xs n) :
    0 < xs.length ∧ (n ≠ 0 → xs[0]? ≠ some 48) ∧ (1 < xs.length → xs[0]? ≠ some 48) := by
  induction h with
  | @first d hd =>
    refine ⟨by simp, fun ne eq => ?_, by simp⟩
    have val := congrArg UInt8.toNat (Option.some.inj (show some (digit d) = some 48 from eq))
    rw [digit_value hd] at val
    change 48 + d = 48 at val
    omega
  | @step xs k d _ nz _ _ ih =>
    have head := ih.2.1 nz
    rw [List.getElem?_append_left ih.1]
    exact ⟨by simp,fun _ => head,fun _ => head⟩

theorem Decimal.nonzero {xs : List UInt8} {n : Nat} (h : Decimal xs n) : 0 ∉ xs := by
  have digit_ne {d : Nat} (hd : d < 10) : digit d ≠ 0 := by
    intro eq
    have val := digit_value hd
    rw [eq] at val
    change 0 = 48 + d at val
    omega
  induction h with
  | first hd => simp [Ne.symm (digit_ne hd)]
  | step _ _ hd _ ih => simp [ih,Ne.symm (digit_ne hd)]

def hex (d : Nat) : UInt8 := (if d < 10 then 48 + d else 87 + d).toUInt8

def pair (b : UInt8) : List UInt8 := [hex (b.toNat / 16), hex (b.toNat % 16)]

theorem hex_value {d : Nat} (hd : d < 16) :
    let c := (hex d).toNat
    c ≠ 0 ∧ (((c + 208) % 256 < 10 ∧ (c + 0xffffffd0) % 2^32 = d) ∨
      (10 ≤ (c + 208) % 256 ∧ (c + 159) % 256 ≤ 5 ∧ (c + 0xffffffa9) % 2^32 = d)) := by
  simp only [hex, Nat.toUInt8, UInt8.toNat_ofNat']
  split <;> omega

theorem pair_nonzero (b : UInt8) : 0 ∉ pair b := by
  have nz {d : Nat} (hd : d < 16) : 0 ≠ hex d := by
    intro eq
    exact (hex_value hd).1 (by rw [← eq]; rfl)
  have lim := b.toNat_lt
  simp [pair, nz (d := b.toNat / 16) (by omega), nz (d := b.toNat % 16) (by omega)]

theorem pair_decode (b : UInt8) :
    let hi := BitVec.ofNat 32 (b.toNat / 16)
    let lo := BitVec.ofNat 32 (b.toNat % 16)
    ((hi <<< 4) ||| lo).setWidth 8 = b.toBitVec := by
  have eq : ∀ i : Fin 256,
      (((BitVec.ofNat 32 (i.val / 16)) <<< 4) ||| BitVec.ofNat 32 (i.val % 16)).setWidth 8 =
      BitVec.ofNat 8 i.val := by decide +kernel
  have e : BitVec.ofNat 8 b.toNat = b.toBitVec := by
    change BitVec.ofNat 8 b.toBitVec.toNat = b.toBitVec
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (eq ⟨b.toNat,b.toNat_lt⟩).trans e

theorem seed_bytes (env : PlatformEnv) :
    (seedCmdToken env).data.toList = "seed=".toUTF8.data.toList ++
      env.bootSeed.data.toList.flatMap pair := by
  unfold seedCmdToken
  rw [ByteArray.toList_data_append]
  rfl

theorem pairs_length (xs : List UInt8) : (xs.flatMap pair).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 2 + _ = _
    omega

theorem seed_size {env : PlatformEnv} (h : env.bootSeed.size = 32) :
    (seedCmdToken env).data.toList.length = 69 := by
  rw [seed_bytes, List.length_append, pairs_length, Array.length_toList]
  change 5 + 2 * env.bootSeed.size = 69
  rw [h]

theorem seed_nonzero (env : PlatformEnv) : 0 ∉ (seedCmdToken env).data.toList := by
  rw [seed_bytes, List.mem_append, List.mem_flatMap]
  rintro (head | ⟨b,_,tail⟩)
  · exact (by decide +kernel : 0 ∉ "seed=".toUTF8.data.toList) head
  · exact pair_nonzero b tail

end Kernel.Proofs.Direct.PrepParams
