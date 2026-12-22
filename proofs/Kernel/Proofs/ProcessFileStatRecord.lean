import Kernel.Proofs.ProcessFilesPermissions
import Kernel.Proofs.FamilyFilesStatTransfer

namespace Kernel.Proofs.Direct.ProcessFiles.StatRecord
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Elf (littleEndianBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def field {k : Nat} (v : BitVec k) := (littleEndianBytes v.toNat (k/8)).data.toList

def header (m : Ram) (n : Nat) : List UInt8 :=
  ((field (1 : Addr) ++ field (inoId m n)) ++ field (inoMode m n)) ++ field (inoUid m n)

def record (m : Ram) (n : Nat) := header m n ++ field (inoSize m n)

def OnStack (m : Ram) (xs : List UInt8) : Prop :=
  ∀ j (hj : j < xs.length), peek m (0x123fed8 + bump j) = some xs[j]

variable {m t : Ram} {n k : Nat} {xs : List UInt8} {a : Addr}

theorem field_length (v : BitVec k) : (field v).length = k/8 := by
  simp [field,littleEndianBytes]

theorem header_length (m : Ram) (n : Nat) : (header m n).length = 24 := by
  simp [header,field_length]

theorem record_length (m : Ram) (n : Nat) : (record m n).length = 32 := by
  simp [record,header_length,field_length]

theorem field_byte (v : BitVec k) (j : Nat) (h : j < (field v).length) :
    (field v)[j] = storedByte v j := by
  simp only [field,littleEndianBytes,List.toList_toArray,List.getElem_map,List.getElem_range]
  <;> rfl

theorem OnStack.frame (h : OnStack m xs) (len : xs.length ≤ 32) (fr : Frame Inputs m t) :
    OnStack t xs := by
  intro j hj
  have inside : Inside Inputs 0x123fed8 32 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
  exact (fr _ (inside.byte j (by omega))).trans (h j hj)

theorem OnStack.away (h : OnStack m xs) (v : BitVec k)
    (sep : Separate a (k/8) 0x123fed8 xs.length) : OnStack (memStore m a v) xs := by
  intro j hj
  refine Eq.trans ?_ (h j hj)
  apply memStore_getElem?_of_ne
  intro i hi eq
  obtain ⟨_,_,_⟩ := sep
  have z := congrArg BitVec.toNat eq
  unfold bump at z
  rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)] at z
  omega

theorem start (m : Ram) : OnStack (memStore m 0x123fed8 (1 : Addr)) (field (1 : Addr)) := by
  intro j hj
  rw [field_byte]
  rw [field_length] at hj
  exact memStore_getElem?_self_of_le _ _ _ (by decide) _ hj

theorem OnStack.extend (h : OnStack m xs) (v : BitVec k)
    (pos : 0x123fed8 + xs.length = a.toNat)
    (hi : a.toNat + k/8 ≤ 2^64) : OnStack (memStore m a v) (xs ++ field v) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]
    refine h.away v ?_ j lt
    unfold Separate
    change a.toNat + k/8 ≤ 2^64 ∧ 0x123fed8 + xs.length ≤ 2^64 ∧
      (a.toNat + k/8 ≤ 0x123fed8 ∨ 0x123fed8 + xs.length ≤ a.toNat)
    omega
  · rw [List.getElem_append_right (by omega : xs.length ≤ j),field_byte]
    have ea : (0x123fed8 : Addr) + bump j = a + BitVec.ofNat 64 (j-xs.length) := by
      have len := field_length v
      have val : (0x123fed8 : Addr).toNat = 0x123fed8 := rfl
      apply BitVec.eq_of_toNat_eq
      unfold bump
      rw [addr_sum _ _ (by omega),addr_sum _ _ (by omega)]
      omega
    rw [ea]
    rw [field_length] at hj
    exact memStore_getElem?_self_of_le _ _ _ (by omega) _ (by omega)

theorem storeHeader (m : Ram) (n : Nat) :
    OnStack (memStore (memStore (memStore (memStore m 0x123fed8 (1 : Addr))
      0x123fee0 (inoId m n)) 0x123fee8 (inoMode m n)) 0x123feec (inoUid m n)) (header m n) := by
  unfold header
  repeat' first
    | exact start m
    | refine OnStack.extend ?_ _ (by simp [field_length]) (by decide)

theorem OnStack.finish {r : Ram} (h : OnStack m (header r n)) :
    OnStack (memStore (memStore m 0x123fef0 (inoSize r n)) 0x123fec8 (0x204302 : Addr))
      (record r n) := by
  refine OnStack.away ?_ _ (by rw [record_length]; decide)
  exact h.extend _ (by simp [header_length]) (by decide)

theorem record_eq (m : Ram) (u : Inode) :
    record m u.val =
      (littleEndianBytes 1 8).data.toList ++
      (littleEndianBytes (generation m u).toNat 8).data.toList ++
      (littleEndianBytes (mode m u) 4).data.toList ++
      (littleEndianBytes (owner m u) 4).data.toList ++
      (littleEndianBytes (size m u) 8).data.toList := by
  simp only [record,header,field,generation_read,mode_read,owner_read,size_read,List.append_assoc]
  <;> rfl

end Kernel.Proofs.Direct.ProcessFiles.StatRecord
