import Kernel.Proofs.SlotMap
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.HighCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Elf SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {m : Ram} {slot : Fin 16} {va i : Nat} {w : Bool} {p : Addr}

theorem chunk_indices (hi : i < 4096 - va % 4096) : vaIndices (va+i) = vaIndices va := by
  simp only [vaIndices,Prod.mk.injEq,Fin.ext_iff]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem chunk_byte (atStart : userByteAddress m slot va w p)
    (hi : i < 4096 - va % 4096) : userByteAddress m slot (va+i) w (p+bump i) := by
  have walk : walkUserVa m (c6iMetalLayout.slotPml4 slot) (va+i) =
      walkUserVa m (c6iMetalLayout.slotPml4 slot) va := by
    unfold walkUserVa
    rw [chunk_indices hi]
  unfold userByteAddress at atStart ⊢
  rw [walk]
  generalize walkUserVa m (c6iMetalLayout.slotPml4 slot) va = result at atStart ⊢
  rcases result with err | opt
  · contradiction
  rcases opt with _ | leaf
  · contradiction
  cases leaf
  · obtain ⟨perm,lo,up,inside,rfl⟩ := atStart
    refine ⟨perm,by omega,?_,inside,?_⟩
    · unfold USER_VA_BASE userWindowSize at up ⊢
      omega
    · rw [bump,BitVec.add_assoc,← BitVec.ofNat_add,show (va+i)%4096 = va%4096+i by omega]
  · obtain ⟨perm,⟨lo,up⟩,inside,rfl⟩ := atStart
    refine ⟨perm,⟨by omega,?_⟩,inside,?_⟩
    · have align : ∀ u : Fin 16, (hugeVaBase + hugeBytes u) % 4096 = 0 := by decide
      have := align slot
      omega
    · rw [bump,BitVec.add_assoc,← BitVec.ofNat_add,
        show (va+i)%hugePageSize = va%hugePageSize+i by unfold hugePageSize; omega]
  · contradiction

private theorem huge_offset {j k : Nat} (hj : va / 2^30 % 512 = j)
    (hk : va / 2^21 % 512 = k) (lo : 0x200000000 ≤ va) (hi : va < 0xa00000000) :
    ((j-8)*512+k)*0x200000 + va%0x200000 = va-0x200000000 := by
  have q : va / 2^30 = j := (Nat.mod_eq_of_lt (show va / 2^30 < 512 by omega)).symm.trans hj
  have r := Nat.mod_add_div (va / 2^21) 512
  rw [hk,Nat.div_div_eq_div_mul,show 2^21 * 512 = 2^30 by decide,q] at r
  have bytes := Nat.mod_add_div va (2^21)
  clear hj hk
  omega

theorem position (tree : Holds m slot) (access : userByteAddress m slot va w p) :
    p.toNat = (c6iMetalLayout.slotBase slot).toNat +
      (if va < hugeVaBase then va - USER_VA_BASE else userWindowSize + (va - hugeVaBase)) := by
  unfold userByteAddress walkUserVa at access
  generalize eq : vaIndices va = indices at access
  obtain ⟨i,j,k,l⟩ := indices
  simp only [vaIndices,Prod.mk.injEq,Fin.ext_iff] at eq
  simp only [tree.walk,lookup] at access
  by_cases small : i.val = 0 ∧ j.val = 4 ∧ k.val < 32
  · rw [ite_eq_left small] at access
    by_cases hit : (SlotMap.entry m slot (3+k.val) l &&& 5 == 5) = true
    · rw [ite_eq_left hit] at access
      obtain ⟨_,lo,hi,_,rfl⟩ := access
      obtain ⟨addr,_,below⟩ := base4K_geometry slot small.2.2 l
      simp only [USER_VA_BASE,userWindowSize] at lo hi
      rw [addr_sum _ _ (by omega),addr,ite_eq_left (show va < hugeVaBase by
        unfold hugeVaBase; omega)]
      unfold USER_VA_BASE
      omega
    · rw [ite_eq_right hit] at access
      contradiction
  rw [ite_eq_right small] at access
  by_cases big : i.val = 0 ∧ 8 ≤ j.val ∧ j.val < 40
  · rw [ite_eq_left big] at access
    by_cases hit : (SlotMap.entry m slot (35+(j.val-8)) k &&& 5 == 5) = true
    · rw [ite_eq_left hit] at access
      obtain ⟨_,range,_,rfl⟩ := access
      rcases tree.leaf2M (j.val-8) k (by omega) with absent | ⟨fit,_⟩
      · unfold NonUser at absent
        rw [absent] at hit
        contradiction
      obtain ⟨addr,_,below⟩ := base2M_geometry slot fit
      rw [addr_sum _ _ (by unfold hugePageSize; omega),addr,
        ite_eq_right (Nat.not_lt.mpr range.1)]
      have lim : va < 0xa00000000 := Nat.lt_of_lt_of_le range.2
        (Nat.add_le_add_left (Nat.min_le_left (32 * 2^30)
          (c6iMetalLayout.slotSize slot - userWindowSize)) hugeVaBase)
      rw [Nat.add_assoc,Nat.add_assoc,offset2M,hugePageSize,hugeVaBase,
        huge_offset eq.2.1 eq.2.2.1 range.1 lim]
    · rw [ite_eq_right hit] at access
      contradiction
  rw [ite_eq_right big] at access
  contradiction

end Kernel.Proofs.Direct.HighCopy
