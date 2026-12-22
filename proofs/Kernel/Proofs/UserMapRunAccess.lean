import Kernel.Proofs.UserMapRunVaPlan
import Kernel.Proofs.UserCopyRunMapping

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {m : Ram} {va pa sp ret : Addr} {x y : View} {wr : Bool}

theorem Small.hole (h : Small va) (tree : Holds m s) (empty : WordAt m (pte s va) 0) :
    walkUserVa m (c6iMetalLayout.slotPml4 s) va.toNat = .ok none := by
  have indices : vaIndices va.toNat = (0,4,dir va,idx va) := by
    unfold Small at h
    simp only [vaIndices,dir,idx,Prod.mk.injEq,Fin.ext_iff]
    change va.toNat / 2^39 % 512 = 0 ∧ va.toNat / 2^30 % 512 = 4 ∧ True
    exact ⟨by omega,by omega,trivial⟩
  unfold walkUserVa
  rw [indices]
  change walkUserIndices m (c6iMetalLayout.slotPml4 s) 0 4 (dir va) (idx va) = _
  have word : SlotMap.entry m s (3+(dir va).val) (idx va) = 0 := empty.value
  rw [tree.walk,lookup,ite_eq_left ⟨rfl,rfl,h.dir_lt⟩,word]
  rfl

theorem Large.hole (h : Large s va) (tree : Holds m s) (empty : WordAt m (pde s va) 0) :
    walkUserVa m (c6iMetalLayout.slotPml4 s) va.toNat = .ok none := by
  let j : Fin 512 := ⟨8+largeDir va,by have := h.dir_lt; omega⟩
  have large : (0 : Fin 512).val = 0 ∧ 8 ≤ j.val ∧ j.val < 40 :=
    ⟨rfl,by simp [j],by simp [j]; have := h.dir_lt; omega⟩
  have small : ¬ ((0 : Fin 512).val = 0 ∧ j.val = 4 ∧ (largeIdx va).val < 32) :=
    fun e => by have := large.2.1; omega
  have k : j.val - 8 = largeDir va := by simp [j]
  have word : SlotMap.entry m s (35+largeDir va) (largeIdx va) = 0 := empty.value
  unfold walkUserVa
  rw [UserCopy.Leaf.large_indices h]
  change walkUserIndices m (c6iMetalLayout.slotPml4 s) 0 j (largeIdx va) (idx va) = _
  rw [tree.walk,lookup,ite_eq_right small,ite_eq_left large,k,word]
  rfl

theorem byte_window (h : userByteAddress m s va.toNat wr pa) : Small va ∨ Large s va := by
  unfold userByteAddress at h
  split at h
  · exact .inl ⟨h.2.1,h.2.2.1⟩
  · have div : ∀ i : Fin 16, hugeBytes i % hugePageSize = 0 := by decide +kernel
    have full := div s
    have range := h.2.1
    refine .inr ⟨range.1,?_⟩
    unfold largeIndex UserImage.hugePages
    unfold hugeVa at range
    unfold hugePageSize at full ⊢
    omega
  · contradiction

theorem translate_byte (tree : UserState.Tree m s) (hit : translatePA m s va ≠ 0) :
    userByteAddress m s va.toNat true (translatePA m s va) := by
  by_cases small : Small va
  · rcases tree.leaf4K (dir va) (idx va) small.dir_lt with empty | word
    · have zero : memLoad m (pte s va) 64 = 0 := empty.read
      exact (hit (by rw [translatePA,ite_eq_left small,ite_eq_left zero])).elim
    · have ok : Mapped m s va := word
      rw [ok.translate small]
      exact ok.byte small tree.holds
  by_cases big : Large s va
  · rcases big.cases tree with empty | word
    · exact (hit (by rw [translatePA,ite_eq_right small,ite_eq_left big,ite_eq_left empty])).elim
    exact UserCopy.Leaf.large_byte big word tree.holds
  exact (hit (by rw [translatePA,ite_eq_right small,ite_eq_right big])).elim

theorem byte_nonzero (tree : UserState.Tree m s) (hit : userByteAddress m s va.toNat wr pa) :
    translatePA m s va ≠ 0 := by
  have high := Nat.le_trans (c6iMetalLayout_slotBounds s).1 (userByteAddress_in_slot hit).1
  have nz : pa ≠ 0 := by intro e; rw [e] at high; contradiction
  rcases byte_window hit with small | big
  · rcases tree.leaf4K (dir va) (idx va) small.dir_lt with empty | word
    · unfold userByteAddress at hit
      rw [small.hole tree.holds empty] at hit
      exact False.elim hit
    · have ok : Mapped m s va := word
      unfold userByteAddress at hit
      rw [ok.walk small tree.holds] at hit
      rw [ok.translate small,small.pa_eq s,← hit.2.2.2.2]
      exact nz
  · rcases tree.leaf2M (largeDir va) (largeIdx va) big.dir_lt with empty | word
    · unfold userByteAddress at hit
      rw [big.hole tree.holds empty] at hit
      exact False.elim hit
    · have ok : LargeMapped m s va := word.2
      unfold userByteAddress at hit
      rw [UserCopy.Leaf.large_walk big ok tree.holds] at hit
      rw [translatePA,ite_eq_right big.not_small,ite_eq_left big,ite_eq_right ok.present]
      exact hit.2.2.2 ▸ nz

theorem translate_iff (tree : UserState.Tree m s) :
    userByteAddress m s va.toNat wr pa ↔
      wr = true ∧ pa = translatePA m s va ∧ pa ≠ 0 := by
  constructor
  · intro h
    have nz := byte_nonzero tree h
    have ok := translate_byte tree nz
    have same : wr = true ∧ pa = translatePA m s va := by
      unfold userByteAddress at h ok
      split at h
      · rename_i eq
        rw [eq] at ok
        exact ⟨h.1.symm.trans ok.1,h.2.2.2.2.trans ok.2.2.2.2.symm⟩
      · rename_i eq
        rw [eq] at ok
        exact ⟨h.1.symm.trans ok.1,h.2.2.2.trans ok.2.2.2.symm⟩
      · contradiction
    exact ⟨same.1,same.2,same.2.symm ▸ nz⟩
  · rintro ⟨rfl,rfl,nz⟩
    exact translate_byte tree nz

end Kernel.Proofs.Direct.UserMap
