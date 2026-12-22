import Kernel.Proofs.Read
import Kernel.Proofs.Write
import X86Proofs.Core.BvKernel.Tactic

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec.Platform
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def octet (x : Addr) (i : Nat) : UInt8 := ⟨x.extractLsb' (8*i) 8⟩

def WordAt (m : Ram) (a x : Addr) : Prop :=
  ∀ i, i < 8 → peek m (a + BitVec.ofNat 64 i) = some (octet x i)

theorem pack_octets (x : Addr) : word8 (octet x) = x := by
  have eq (u : UInt32) : BitVec.ofNat 32 u.toNat = u.toBitVec := by simp
  unfold word8 word4 octet
  simp only [eq,UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_ofNat]
  bv_kernel

variable {m r : Ram} {a x : Addr} {P : Addr → Prop}

theorem WordAt.value (h : WordAt m a x) : ramReadU64 m a = x :=
  (read_word8_of_peek m a (octet x) h).trans (pack_octets x)

theorem WordAt.frame (h : WordAt m a x) (hr : Frame P m r)
    (sub : ∀ i, i < 8 → P (a + BitVec.ofNat 64 i)) : WordAt r a x :=
  fun i hi => (hr _ (sub i hi)).trans (h i hi)

theorem WordAt.unique {y : Addr} (h : WordAt m a x) (h' : WordAt m a y) : x = y :=
  h.value.symm.trans h'.value

theorem written_word (m : Ram) (a x : Addr) : WordAt (ramWriteU64 m a x) a x := by
  intro i hi
  have hl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  unfold ramWriteU64 ramWriteU32 ramWriteU16
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [peek_write,BitVec.add_assoc,BitVec.reduceAdd,BitVec.add_right_inj,
      BitVec.add_right_eq_self,BitVec.ofNat_eq_ofNat,BitVec.reduceEq,BitVec.add_zero,
      ↓reduceIte,Option.some.injEq,octet] <;>
    apply UInt8.toBitVec_inj.mp <;>
    simp only [UInt16.toBitVec_toUInt8,UInt32.toBitVec_toUInt16,
      UInt16.toBitVec_and,UInt32.toBitVec_and,UInt16.toBitVec_shiftRight,
      UInt32.toBitVec_shiftRight,UInt16.toBitVec_ofNat,UInt32.toBitVec_ofNat,
      UInt32.toBitVec_ofNat',BitVec.ofNat_toNat] <;>
    bv_kernel

def storeWords (m : Ram) (a : Addr) (n : Nat) (f : Nat → Addr) : Ram :=
  Nat.fold n (fun i _ r => ramWriteU64 r (a + BitVec.ofNat 64 (8*i)) (f i)) m

theorem storeWords_succ (m : Ram) (a : Addr) (n : Nat) (f : Nat → Addr) :
    storeWords m a (n+1) f = ramWriteU64 (storeWords m a n f)
      (a + BitVec.ofNat 64 (8*n)) (f n) := by
  unfold storeWords
  rw [Nat.fold_succ]

theorem stored_word (m : Ram) (a : Addr) (n : Nat) (f : Nat → Addr)
    (bound : a.toNat + 8*n ≤ 2^64) (i : Nat) (hi : i < n) :
    WordAt (storeWords m a n f) (a + BitVec.ofNat 64 (8*i)) (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [storeWords_succ]
    by_cases h : i=n
    · subst i; exact written_word _ _ _
    · have ha := addr_sum a (8*n) (by omega)
      have hb := addr_sum a (8*i) (by omega)
      have hf := Frame.u64 (P := fun p => p.toNat < a.toNat + 8*n) (storeWords m a n f)
        (a := a + BitVec.ofNat 64 (8*n)) (f n)
        ⟨by omega,by intro p hp; exact .inl (by omega)⟩
      apply (ih (by omega) (by omega)).frame hf
      intro j hj
      rw [addr_sum _ _ (by omega)]
      omega

end Kernel.Proofs.Direct
