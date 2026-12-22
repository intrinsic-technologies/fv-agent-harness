import Kernel.Proofs.UserImageRunCopyLeaves

namespace Kernel.Proofs.Direct.UserImage
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable SlotMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s d : Fin 16} {m r : Ram} {q : Nat}

theorem row_index (q : Nat) (j : Fin 512) :
    (q * 512 + j.val) / 512 = q ∧ col (q * 512 + j.val) = j := by
  constructor
  · omega
  · apply Fin.ext
    unfold col
    dsimp only
    omega

theorem Cloned.pt (h : Cloned s d m r) (hq : q < 32) (j : Fin 512) :
    (SlotMap.entry m s (3+q) j = 0 ∧ SlotMap.entry r d (3+q) j = 0) ∨
    (SlotMap.entry m s (3+q) j = base4K s q j ||| 0x67 ∧
     SlotMap.entry r d (3+q) j = base4K d q j ||| 0x67 ∧
     Copied (base4K s q j) (base4K d q j) 4096 m r) := by
  have step := h.leaves ⟨false,q * 512 + j.val,by omega⟩
  obtain ⟨row,idx⟩ := row_index q j
  simp only [Mirrored,LeafPos.addr,LeafPos.root,LeafPos.value,LeafPos.pa,LeafPos.size,
    Bool.false_eq_true,↓reduceIte,flat_cell,small_base,row,idx] at step
  rcases step with ⟨a,b⟩ | ⟨a,b,c⟩
  · exact .inl ⟨a.value,b.value⟩
  · exact .inr ⟨a.value,b.value,c⟩

theorem Cloned.pd (h : Cloned s d m r) (hq : q < 32) (j : Fin 512) :
    (SlotMap.entry m s (35+q) j = 0 ∧ SlotMap.entry r d (35+q) j = 0) ∨
    (SlotMap.entry m s (35+q) j = base2M s q j ||| 0xe7 ∧
     SlotMap.entry r d (35+q) j = base2M d q j ||| 0xe7 ∧
     Copied (base2M s q j) (base2M d q j) hugePageSize m r) := by
  have step := h.leaves ⟨true,q * 512 + j.val,by omega⟩
  obtain ⟨row,idx⟩ := row_index q j
  simp only [Mirrored,LeafPos.addr,LeafPos.root,LeafPos.value,LeafPos.pa,LeafPos.size,
    ↓reduceIte,flat_cell,large_base,row,idx] at step
  rcases step with ⟨a,b⟩ | ⟨a,b,c⟩
  · exact .inl ⟨a.value,b.value⟩
  · exact .inr ⟨a.value,b.value,c⟩

theorem present_fit (tree : UserState.Tree m s) (hq : q < 32) (j : Fin 512)
    (set : SlotMap.entry m s (35+q) j = base2M s q j ||| 0xe7) :
    offset2M q j + hugePageSize ≤ hugeBytes s := by
  rcases tree.leaf2M q j hq with blank | found
  · have bad : base2M s q j ||| 0xe7#64 = 0#64 := set.symm.trans blank.value
    generalize base2M s q j = b at bad
    exfalso
    bv_kernel
  · exact found.1

theorem flag4K (b : Addr) : ((b ||| 0x67) &&& 5 == 5) = true := by bv_kernel
theorem flag2M (b : Addr) : ((b ||| 0xe7) &&& 5 == 5) = true := by bv_kernel

theorem Cloned.walk (h : Cloned s d m r) (tree : UserState.Tree m s) (i j k l : Fin 512) :
    let a := walkUserIndices m (c6iMetalLayout.slotPml4 s) i j k l
    let b := walkUserIndices r (c6iMetalLayout.slotPml4 d) i j k l
    (a = .ok none ∧ b = .ok none) ∨
    (a = .ok (some (.page4K (base4K s k.val l) true)) ∧
     b = .ok (some (.page4K (base4K d k.val l) true)) ∧ k.val < 32 ∧
     Copied (base4K s k.val l) (base4K d k.val l) 4096 m r) ∨
    (a = .ok (some (.page2M (base2M s (j.val-8) k) true)) ∧
     b = .ok (some (.page2M (base2M d (j.val-8) k) true)) ∧
     offset2M (j.val-8) k + hugePageSize ≤ hugeBytes s ∧
     offset2M (j.val-8) k + hugePageSize ≤ hugeBytes d ∧
     Copied (base2M s (j.val-8) k) (base2M d (j.val-8) k) hugePageSize m r) := by
  dsimp only
  rw [tree.holds.walk,h.tree.holds.walk,lookup,lookup]
  by_cases lo : i.val = 0 ∧ j.val = 4 ∧ k.val < 32
  · rw [ite_eq_left lo,ite_eq_left lo]
    rcases h.pt lo.2.2 l with ⟨src,dst⟩ | ⟨src,dst,bytes⟩
    · rw [src,dst]
      exact .inl ⟨rfl,rfl⟩
    · rw [src,dst,flag4K,flag4K]
      exact .inr (.inl ⟨rfl,rfl,lo.2.2,bytes⟩)
  rw [ite_eq_right lo,ite_eq_right lo]
  by_cases hi : i.val = 0 ∧ 8 ≤ j.val ∧ j.val < 40
  · rw [ite_eq_left hi,ite_eq_left hi]
    have bound : j.val - 8 < 32 := by omega
    rcases h.pd bound k with ⟨src,dst⟩ | ⟨src,dst,bytes⟩
    · rw [src,dst]
      exact .inl ⟨rfl,rfl⟩
    · rw [src,dst,flag2M,flag2M]
      exact .inr (.inr ⟨rfl,rfl,present_fit tree bound k src,present_fit h.tree bound k dst,bytes⟩)
  · rw [ite_eq_right hi,ite_eq_right hi]
    exact .inl ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.UserImage
