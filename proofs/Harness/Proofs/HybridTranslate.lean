import Kernel.Spec.PageTable

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Hybrid

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf

variable {slot : Fin 16} {m m' : Ram} {va i : Nat} {pa : BitVec 64}

def hugePages (slot : Fin 16) : Nat :=
  min 16384 ((c6iMetalLayout.slotSize slot - userWindowSize) / hugePageSize)

theorem user_huge_bytes (slot : Fin 16) :
    hugePages slot * hugePageSize = hugeBytes slot ∧
    hugePages slot = (if 1 ≤ slot.val ∧ slot.val < 6 then 16384 else 2016) := by
  revert slot
  decide

theorem hugePages_le (slot : Fin 16) : hugePages slot ≤ 16384 := Nat.min_le_left _ _

theorem huge_index :
    hugeVa slot va ↔ hugeVaBase ≤ va ∧ (va - hugeVaBase) / hugePageSize < hugePages slot := by
  rw [hugeVa, ← (user_huge_bytes slot).1]
  unfold hugePageSize
  omega

def baseWindow (va : Nat) : Prop := USER_VA_BASE ≤ va ∧ va < USER_VA_BASE + userWindowSize

def window (slot : Fin 16) (va : Nat) : Prop := baseWindow va ∨ hugeVa slot va

instance (va : Nat) : Decidable (baseWindow va) := by unfold baseWindow; infer_instance
instance (slot : Fin 16) (va : Nat) : Decidable (window slot va) := by
  unfold window hugeVa
  infer_instance

theorem huge_not_base (h : hugeVa slot va) : ¬ baseWindow va := by
  have lo := h.1
  unfold baseWindow USER_VA_BASE userWindowSize
  unfold hugeVaBase at lo
  omega

def entryAddr (slot : Fin 16) (va : Nat) : BitVec 64 :=
  if baseWindow va then
    c6iMetalLayout.slotPml4 slot + BitVec.ofNat 64 0x3000 + BitVec.ofNat 64 (8 * ((va - USER_VA_BASE) / 4096))
  else
    c6iMetalLayout.slotPml4 slot + BitVec.ofNat 64 0x23000 + BitVec.ofNat 64 (8 * ((va - hugeVaBase) / hugePageSize))

theorem addrNat (slot : Fin 16) (i : Nat) (h : i ≤ 0x48000) :
    (c6iMetalLayout.slotPml4 slot + BitVec.ofNat 64 i).toNat =
      (c6iMetalLayout.slotPml4 slot).toNat + i := by
  have lim := (c6iMetalLayout_slotTables.2.2.2.2.1 slot).2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem entryAddr_slot (h : window slot va) :
    (c6iMetalLayout.slotPml4 slot).toNat + 0x3000 ≤ (entryAddr slot va).toNat ∧
    (entryAddr slot va).toNat + 8 ≤ (c6iMetalLayout.slotPml4 slot).toNat + 0x43000 := by
  rcases h with h|h
  · rw [entryAddr, ite_eq_left h, BitVec.add_assoc, ← BitVec.ofNat_add]
    have pos : (va - USER_VA_BASE) / 4096 < 16384 := by
      unfold baseWindow USER_VA_BASE userWindowSize at h
      unfold USER_VA_BASE
      omega
    rw [addrNat slot _ (by omega)]
    omega
  · rw [entryAddr, ite_eq_right (huge_not_base h), BitVec.add_assoc, ← BitVec.ofNat_add]
    have idx := Nat.lt_of_lt_of_le (huge_index.mp h).2 (hugePages_le slot)
    rw [addrNat slot _ (by omega)]
    omega

theorem entryAddr_bounds (h : window slot va) :
    0x1a00000 ≤ (entryAddr slot va).toNat ∧ (entryAddr slot va).toNat + 8 ≤ 0x21a00000 := by
  have lo : 0x1a00000 ≤ (c6iMetalLayout.slotPml4 slot).toNat :=
    (c6iMetalLayout_slotTables.2.2.2.2.1 slot).1
  have hi := (c6iMetalLayout_slotTables.2.2.2.2.1 slot).2
  unfold slotPtStride at hi
  have := entryAddr_slot h
  omega

theorem frameNat (e : BitVec 64) :
    (cr3PhysAddr e).toNat = e.toNat / 4096 % 2^40 * 4096 := by
  rw [cr3PhysAddr, BitVec.toNat_and]
  have hi := Nat.and_div_two_pow (a := e.toNat) (b := 0x000ffffffffff000) (n := 12)
  have lo := Nat.and_mod_two_pow (a := e.toNat) (b := 0x000ffffffffff000) (n := 12)
  rw [show 0x000ffffffffff000 / 2^12 = 2^40 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hi
  rw [show 0x000ffffffffff000 % 2^12 = 0 by decide, Nat.and_zero] at lo
  change e.toNat &&& 0x000ffffffffff000 = _
  omega

def user (e : BitVec 64) : Bool := e &&& 5 == 5
def large (e : BitVec 64) : Bool := e &&& 128 != 0
def writable (e : BitVec 64) : Bool := e &&& 2 == 2

def permitted (va : Nat) (e : BitVec 64) : Prop :=
  user e = true ∧ (¬ baseWindow va → large e = true)

instance (va : Nat) (e : BitVec 64) : Decidable (permitted va e) := by
  unfold permitted
  infer_instance

def frameOK (slot : Fin 16) (va : Nat) (base : BitVec 64) : Prop :=
  let r := c6iMetalLayout.slotRange slot
  if baseWindow va then
    r.base.toNat ≤ base.toNat ∧ base.toNat < r.base.toNat + r.size
  else
    base.toNat % hugePageSize = 0 ∧ r.base.toNat + userWindowSize ≤ base.toNat ∧
      base.toNat + hugePageSize ≤ r.base.toNat + r.size

instance (s : Fin 16) (v : Nat) (b : BitVec 64) : Decidable (frameOK s v b) := by
  unfold frameOK
  dsimp only
  split <;> infer_instance

theorem frameOK_base (h : baseWindow va) (e : BitVec 64) :
    frameOK slot va (cr3PhysAddr e) ↔ pageInside (c6iMetalLayout.slotRange slot) (cr3PhysAddr e) := by
  have aligned := (c6iMetalLayout_slotBounds slot).2.2
  simp only [frameOK, h, ↓reduceIte, pageInside, frameNat]
  omega

theorem frameOK_huge (h : hugeVa slot va) (base : BitVec 64) :
    frameOK slot va base ↔ hugePageInside slot base := by
  simp only [frameOK, huge_not_base h, ↓reduceIte, hugePageInside]

def offset (va : Nat) : Nat := if baseWindow va then va % 4096 else va % hugePageSize

def translate_leaf (m : Ram) (slot : Fin 16) (va : Nat) : Option (BitVec 64) :=
  if window slot va then
    let e := ramReadU64 m (entryAddr slot va)
    let base := cr3PhysAddr e
    if permitted va e ∧ frameOK slot va base then
      some (base + BitVec.ofNat 64 (offset va))
    else none
  else none

theorem translate_leaf_congr
    (h : window slot va → ramReadU64 m' (entryAddr slot va) = ramReadU64 m (entryAddr slot va)) :
    translate_leaf m' slot va = translate_leaf m slot va := by
  unfold translate_leaf
  by_cases hw : window slot va
  · rw [h hw]
  · rw [ite_eq_right hw, ite_eq_right hw]

theorem translate_leaf_iff :
    translate_leaf m slot va = some pa ↔
      let e := ramReadU64 m (entryAddr slot va)
      window slot va ∧ permitted va e ∧ frameOK slot va (cr3PhysAddr e) ∧
        pa = cr3PhysAddr e + BitVec.ofNat 64 (offset va) := by
  unfold translate_leaf
  dsimp only
  split
  · rename_i w
    split
    · rename_i h
      simp only [w, h.1, h.2, true_and, Option.some.injEq]
      exact eq_comm
    · rename_i bad
      simp only [reduceCtorEq, false_iff]
      exact fun h => bad ⟨h.2.1, h.2.2.1⟩
  · rename_i bad
    simp only [bad, false_and, reduceCtorEq]

theorem translate_leaf_in_slot (h : translate_leaf m slot va = some pa) :
    (c6iMetalLayout.slotRange slot).contains pa := by
  obtain ⟨hw, _, fr, rfl⟩ := translate_leaf_iff.mp h
  have lim := (c6iMetalLayout_slotBounds slot).2.1
  unfold PhysRange.contains
  rcases hw with hb | hh
  · obtain ⟨_, lo, hi⟩ := (frameOK_base hb _).mp fr
    simp only [offset, hb, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · obtain ⟨_, lo, hi⟩ := (frameOK_huge hh _).mp fr
    simp only [offset, huge_not_base hh, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
      hugePageSize] at hi ⊢
    omega

theorem translate_leaf_nonzero (h : translate_leaf m slot va = some pa) : pa ≠ 0 := by
  have lo := (translate_leaf_in_slot h).1
  have := (c6iMetalLayout_slotBounds slot).1
  intro e
  rw [e] at lo
  change _ ≤ 0 at lo
  omega

end JobChannel.HTTPS.Agent.Low.Hybrid
