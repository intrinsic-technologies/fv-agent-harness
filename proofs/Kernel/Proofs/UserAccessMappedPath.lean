import Kernel.Proofs.UserAccessRoute

namespace Kernel.Proofs.Direct.UserAccess
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Walk SlotMap
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.maxSteps 350

variable {i : Fin 16} {m : Ram} {v p : Addr} {w : Bool}

private theorem offset4K (b v : Addr) (aligned : b.toNat % 4096 = 0)
    (bound : b.toNat < 2^52) :
    target (b ||| 0x67#64) v = b + BitVec.ofNat 64 (v.toNat % 4096) := by
  have low : b.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb',aligned]
  have flags : (b ||| 0x67#64).toNat = b.toNat + 0x67 := by
    rw [show b ||| 0x67#64 = b + BitVec.ofNat 64 0x67 by bv_kernel,addr_sum _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [target_eq _ _ (by rw [flags]; omega),flags,BitVec.toNat_ofNat,addr_sum _ _ (by omega)]
  omega

private theorem offsetHuge (b v : Addr) (aligned : b.toNat % 2097152 = 0)
    (bound : b.toNat < 2^52) :
    hugeTarget (b ||| 0xe7#64) v = b + BitVec.ofNat 64 (v.toNat % hugePageSize) := by
  have low : b.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb',BitVec.toNat_ofNat,BitVec.reduceToNat,Nat.shiftRight_eq_div_pow]
    omega
  have flags : (b ||| 0xe7#64).toNat = b.toNat + 0xe7 := by
    rw [show b ||| 0xe7#64 = b + BitVec.ofNat 64 0xe7 by bv_kernel,addr_sum _ _ (by omega)]
  unfold hugePageSize
  apply BitVec.eq_of_toNat_eq
  rw [hugeTarget_eq _ _ (by rw [flags]; omega),flags,BitVec.toNat_ofNat,addr_sum _ _ (by omega)]
  omega

private theorem mappedRoot (tree : UserState.Tree m i) (lo : (ix v 39).val = 0) :
    TableRead m (c6iMetalLayout.slotPml4 i) v 39 (link i 1) := by
  apply rootRead
  rw [show ix v 39 = 0 by exact Fin.ext lo]
  exact tree.supervisor.root

private theorem mappedSmall (tree : UserState.Tree m i)
    (a : (ix v 39).val = 0) (b : (ix v 30).val = 4) (c : (ix v 21).val < 32)
    (present : (SlotMap.entry m i (3+(ix v 21).val) (ix v 12) &&& 5 == 5) = true) :
    Mapped m (c6iMetalLayout.slotPml4 i) v
      (base4K i (ix v 21).val (ix v 12) + BitVec.ofNat 64 (v.toNat % 4096)) := by
  have hp : 3 + (ix v 21).val < 67 := by omega
  have hb : TableRead m (link i 1) v 30 (link i 2) := by
    apply linkRead v 30 (by decide)
    rw [show ix v 30 = 4 by exact Fin.ext b]
    exact tree.head (p := 1) (by decide) 4
  have hc : TableRead m (link i 2) v 21 (link i (3+(ix v 21).val)) := by
    apply linkRead v 21 (by decide)
    simpa [UserState.header,initialWord,nextPage,c] using tree.head (p := 2) (by decide) (ix v 21)
  rcases tree.leaf4K (ix v 21) (ix v 12) c with hole | word
  · unfold SlotMap.entry at present
    rw [hole.value] at present
    contradiction
  obtain ⟨_,inside,bound⟩ := base4K_geometry i c (ix v 12)
  exact ⟨rootAligned _,_,_,_,mappedRoot tree a,(linkValue i (by decide : 1 < 67)).1,
    hb,(linkValue i (by decide : 2 < 67)).1,hc,.inl ⟨(linkValue i hp).1,_,
      linkRead v 12 hp word,(small i v c (ix v 12)).1,offset4K _ _ inside.1 bound⟩⟩

private theorem mappedHuge (tree : UserState.Tree m i)
    (a : (ix v 39).val = 0) (b : 8 ≤ (ix v 30).val ∧ (ix v 30).val < 40)
    (present : (SlotMap.entry m i (35+((ix v 30).val-8)) (ix v 21) &&& 5 == 5) = true) :
    Mapped m (c6iMetalLayout.slotPml4 i) v
      (base2M i ((ix v 30).val-8) (ix v 21) + BitVec.ofNat 64 (v.toNat % hugePageSize)) := by
  have hp : 35 + ((ix v 30).val-8) < 67 := by omega
  have hb : TableRead m (link i 1) v 30 (link i (35+((ix v 30).val-8))) := by
    apply linkRead v 30 (by decide)
    simpa [UserState.header,initialWord,nextPage,b.1,b.2,show (ix v 30).val ≠ 4 by omega]
      using tree.head (p := 1) (by decide) (ix v 30)
  rcases tree.leaf2M ((ix v 30).val-8) (ix v 21) (by omega) with hole | ⟨fit,word⟩
  · unfold SlotMap.entry at present
    rw [hole.value] at present
    contradiction
  obtain ⟨_,inside,bound⟩ := base2M_geometry i fit
  exact ⟨rootAligned _,_,_,_,mappedRoot tree a,(linkValue i (by decide : 1 < 67)).1,
    hb,(linkValue i hp).1,linkRead v 21 hp word,
    .inr ⟨(huge i v fit).1,offsetHuge _ _ inside.1 bound⟩⟩

theorem mappedPath (tree : UserState.Tree m i) (hit : userByteAddress m i v.toNat w p) :
    Mapped m (c6iMetalLayout.slotPml4 i) v p := by
  have indices : vaIndices v.toNat = (ix v 39,ix v 30,ix v 21,ix v 12) := by
    simp [vaIndices,Fin.ext_iff,ix_eq]
  have walk : walkUserVa m (c6iMetalLayout.slotPml4 i) v.toNat =
      .ok (lookup m i (ix v 39) (ix v 30) (ix v 21) (ix v 12)) := by
    unfold walkUserVa
    rw [indices]
    exact tree.holds.walk _ _ _ _
  rw [userByteAddress,walk,lookup] at hit
  by_cases sm : (ix v 39).val = 0 ∧ (ix v 30).val = 4 ∧ (ix v 21).val < 32
  · rw [ite_eq_left sm] at hit
    by_cases yes : (SlotMap.entry m i (3+(ix v 21).val) (ix v 12) &&& 5 == 5) = true
    · rw [ite_eq_left yes] at hit
      rw [hit.2.2.2.2]
      exact mappedSmall tree sm.1 sm.2.1 sm.2.2 yes
    · rw [ite_eq_right yes] at hit
      exact False.elim hit
  rw [ite_eq_right sm] at hit
  by_cases big : (ix v 39).val = 0 ∧ 8 ≤ (ix v 30).val ∧ (ix v 30).val < 40
  · rw [ite_eq_left big] at hit
    by_cases yes : (SlotMap.entry m i (35+((ix v 30).val-8)) (ix v 21) &&& 5 == 5) = true
    · rw [ite_eq_left yes] at hit
      rw [hit.2.2.2]
      exact mappedHuge tree big.1 big.2 yes
    · rw [ite_eq_right yes] at hit
      exact False.elim hit
  rw [ite_eq_right big] at hit
  exact False.elim hit

end Kernel.Proofs.Direct.UserAccess
