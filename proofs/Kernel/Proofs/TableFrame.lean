import Kernel.Proofs.BootPTInstall

namespace Kernel.Proofs.Direct.BootPT
open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxHeartbeats 1500000

def used (p : Addr) : Prop :=
  (0x1a00000 ≤ p.toNat ∧ p.toNat < 0x1a00008) ∨
  (0x1a00800 ≤ p.toNat ∧ p.toNat < 0x1a00808) ∨
  (0x1a01000 ≤ p.toNat ∧ p.toNat < 0x1a01008) ∨
  (0x1a02020 ≤ p.toNat ∧ p.toNat < 0x1a02800) ∨
  (0x1a04000 ≤ p.toNat ∧ p.toNat < 0x1a05000) ∨
  (0x1a10000 ≤ p.toNat ∧ p.toNat < 0x1c10000) ∨
  (0x2104000 ≤ p.toNat ∧ p.toNat < 0x21a00000)

variable {p a b : Addr} {m n : Ram}

theorem used.area (h : used p) : area p := by
  unfold used at h
  unfold BootPT.area
  omega

theorem table_used {t : Table} (ht : t ∈ tables) (hp : t.region.contains p) : used p := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact .inl hp
  · exact .inr (.inr (.inl hp))
  · exact .inr (.inr (.inr (.inr (.inl hp))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
  · exact .inr (.inl hp)
  · exact .inr (.inr (.inr (.inl hp)))
  · change 0x2104000 ≤ p.toNat ∧ p.toNat < 0x2200000 at hp
    unfold used
    omega
  · change 0x2200000 ≤ p.toNat ∧ p.toNat < 0x21a00000 at hp
    unfold used
    omega

theorem Ready.keep (h : Ready m) (hf : Frame used m n) : Ready n :=
  fun t ht => (h t ht).frame (bounded t ht) (hf.mono fun _ => table_used ht)

inductive UcWord : Addr → Prop where
  | nic0 : UcWord 0x1a03000
  | nic1 : UcWord 0x1a03008
  | uart0 : UcWord 0x1a08000
  | nicDir : UcWord 0x1a06a00
  | uartDir : UcWord 0x1a07a98
  | nicPtr : UcWord 0x1a01010
  | uartPtr : UcWord 0x1a01018

def ucUsed (p : Addr) : Prop :=
  ∃ a, UcWord a ∧ ∃ i < 8, p = a + BitVec.ofNat 64 i

theorem UcWord.byte (h : UcWord a) (i : Nat) (hi : i < 8) :
    ucUsed (a + BitVec.ofNat 64 i) := ⟨a, h, i, hi, rfl⟩

theorem UcWord.bounds (h : UcWord a) :
    0x1a01010 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1a08008 := by
  cases h <;> decide

theorem UcWord.apart (h : UcWord a) : Apart used a 8 := by
  cases h <;> refine ⟨by decide, ?_⟩
  all_goals
    intro p hp
    unfold used at hp
    simp only [BitVec.reduceToNat]
    omega

theorem ucUsed.not_used (h : ucUsed p) : ¬ used p := by
  obtain ⟨a, ha, i, hi, rfl⟩ := h
  exact (ha.apart.sub i 1 (by decide) hi).not_mem (by decide)

theorem ucUsed.bounds (h : ucUsed p) : 0x1a01010 ≤ p.toNat ∧ p.toNat < 0x1a08008 := by
  obtain ⟨a, ha, i, hi, rfl⟩ := h
  have := ha.bounds
  rw [addr_sum _ _ (by omega)]
  omega

theorem ucUsed.area (h : ucUsed p) : area p := by
  have := h.bounds
  unfold BootPT.area
  omega

theorem slot_bounds (i : Fin 16) :
    0x1c10000 ≤ (c6iMetalLayout.slotPml4 i).toNat ∧
    (c6iMetalLayout.slotPml4 i).toNat + slotPtStride ≤ 0x2090000 := by
  refine ⟨?_, (c6iMetalLayout_slotTables.2.2.2.2.1 i).2⟩
  change 0x1c10000 ≤ (BitVec.ofNat 64 (0x1c10000 + i.val * 0x48000)).toNat
  rw [addr_nat (by omega)]
  omega

theorem slot_apart (i : Fin 16) : Apart used (c6iMetalLayout.slotPml4 i) slotPtStride := by
  obtain ⟨lo, hi⟩ := slot_bounds i
  refine ⟨by omega, ?_⟩
  intro p hp
  unfold used at hp
  omega

theorem slot_uc_apart (i : Fin 16) : Apart ucUsed (c6iMetalLayout.slotPml4 i) slotPtStride := by
  obtain ⟨lo, hi⟩ := slot_bounds i
  exact ⟨by omega, fun _ hp => .inl (Nat.lt_of_lt_of_le hp.bounds.2 (by omega))⟩

theorem slot_disjoint (i : Fin 16) (hp : (c6iMetalLayout.slotTables i).contains p) :
    ¬ used p ∧ ¬ ucUsed p := by
  change (c6iMetalLayout.slotPml4 i).toNat ≤ p.toNat ∧
    p.toNat < (c6iMetalLayout.slotPml4 i).toNat + slotPtStride at hp
  constructor
  · intro h
    have := (slot_apart i).2 p h
    omega
  · intro h
    have := (slot_uc_apart i).2 p h
    omega

end Kernel.Proofs.Direct.BootPT
