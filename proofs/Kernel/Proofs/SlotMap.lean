import Kernel.Proofs.SlotMapGeometry
import Kernel.Proofs.Words

namespace Kernel.Proofs.Direct.SlotMap

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {m n : Ram} {s : PlatformState} {slot : Fin 16} {p q : Nat} {a : Addr}

private structure Decoded (x base : Addr) (large : Bool) : Prop where
  user : (x &&& 5 == 5) = true
  ps : (x &&& 128 != 0) = large
  writable : (x &&& 2 == 2) = true
  target : cr3PhysAddr x = base

private theorem decode {b flags : Addr} {large : Bool}
    (aligned : b.toNat % 4096 = 0) (below : b.toNat < 2^52)
    (small : flags.toNat < 4096) (us : flags &&& 5 = 5) (rw : flags &&& 2 = 2)
    (ps : (flags &&& 128 != 0) = large) : Decoded (b ||| flags) b large := by
  have low : b.extractLsb' 0 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', aligned]
  have high : b.extractLsb' 52 12 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt below]
  have fh : flags.extractLsb' 12 52 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt small]
  constructor
  · bv_kernel
  · bv_kernel
  · bv_kernel
  · unfold cr3PhysAddr
    bv_kernel

private theorem root (slot : Fin 16) :
    cr3PhysAddr (c6iMetalLayout.slotPml4 slot) = table slot 0 := by
  have eq : ∀ t : Fin 16, cr3PhysAddr (c6iMetalLayout.slotPml4 t) = table t 0 := by decide
  exact eq slot

private theorem read (m : Ram) (atPage : cr3PhysAddr a = table slot p) (i : Fin 512) :
    ptEntry m a i = entry m slot p i := by
  unfold ptEntry
  rw [atPage]
  rfl

private theorem Holds.follow (h : Holds m slot) (atPage : cr3PhysAddr a = table slot p)
    (hp : p < 3) (i : Fin 512) (next : nextPage p i = some q) (hq : q < 67) :
    Decoded (ptEntry m a i) (table slot q) false := by
  have e := h p (by omega) i
  rw [Allowed, ite_eq_left hp, next] at e
  change entry m slot p i = link slot q at e
  rw [read m atPage, e]
  obtain ⟨_, ha, hb⟩ := table_geometry slot hq
  exact decode (flags := 0x27) ha (by omega) (by decide) rfl rfl rfl

private theorem Holds.stop (h : Holds m slot) (atPage : cr3PhysAddr a = table slot p)
    (hp : p < 3) (i : Fin 512) (next : nextPage p i = none) :
    NonUser (ptEntry m a i) := by
  have e := h p (by omega) i
  rw [Allowed, ite_eq_left hp, next] at e
  rw [read m atPage]
  exact e

theorem Holds.leaf4K (h : Holds m slot) (k l : Fin 512) (hk : k.val < 32) :
    NonUser (entry m slot (3 + k.val) l) ∨
    entry m slot (3 + k.val) l = base4K slot k.val l ||| 0x67 := by
  have e := h (3 + k.val) (by omega) l
  rw [Allowed, ite_eq_right (by omega), Leaf, ite_eq_left (by omega), Nat.add_sub_cancel_left] at e
  exact e

theorem Holds.leaf2M (h : Holds m slot) (d : Nat) (k : Fin 512) (hd : d < 32) :
    NonUser (entry m slot (35 + d) k) ∨
    offset2M d k + hugePageSize ≤ hugeBytes slot ∧
    entry m slot (35 + d) k = base2M slot d k ||| 0xe7 := by
  have e := h (35 + d) (by omega) k
  rw [Allowed, ite_eq_right (by omega), Leaf, ite_eq_right (by omega), Nat.add_sub_cancel_left] at e
  exact e

private theorem slot_bounds (slot : Fin 16) :
    (c6iMetalLayout.slotBase slot).toNat % 0x200000 = 0 ∧
    userWindowSize ≤ c6iMetalLayout.slotSize slot ∧
    (c6iMetalLayout.slotBase slot).toNat + c6iMetalLayout.slotSize slot ≤ 2^38 := by
  have h := c6iMetalLayout_slotBounds slot
  have size : ∀ t : Fin 16, userWindowSize ≤ c6iMetalLayout.slotSize t := by decide
  exact ⟨h.2.2.1, size slot, h.2.1⟩

theorem base4K_geometry (slot : Fin 16) {k : Nat} (hk : k < 32) (l : Fin 512) :
    (base4K slot k l).toNat = (c6iMetalLayout.slotBase slot).toNat + (k * 512 + l.val) * 4096 ∧
    pageInside (c6iMetalLayout.slotRange slot) (base4K slot k l) ∧
    (base4K slot k l).toNat < 2^52 := by
  obtain ⟨ha, size, hi⟩ := slot_bounds slot
  unfold userWindowSize at size
  unfold base4K pageInside LayoutConfig.slotRange
  dsimp only
  rw [addr_sum _ _ (by omega)]
  omega

theorem base2M_geometry (slot : Fin 16) {d : Nat} {k : Fin 512}
    (fit : offset2M d k + hugePageSize ≤ hugeBytes slot) :
    (base2M slot d k).toNat =
      (c6iMetalLayout.slotBase slot).toNat + (userWindowSize + offset2M d k) ∧
    hugePageInside slot (base2M slot d k) ∧ (base2M slot d k).toNat < 2^52 := by
  obtain ⟨ha, size, hi⟩ := slot_bounds slot
  have room := Nat.le_trans fit (Nat.min_le_right (32 * 2^30)
    (c6iMetalLayout.slotSize slot - userWindowSize))
  unfold base2M hugePageInside LayoutConfig.slotRange
  dsimp only
  simp only [offset2M, hugePageSize, userWindowSize] at room size ⊢
  rw [addr_sum _ _ (by omega)]
  omega

private theorem decode4K (slot : Fin 16) {k : Nat} (hk : k < 32) (l : Fin 512) :
    Decoded (base4K slot k l ||| 0x67) (base4K slot k l) false := by
  obtain ⟨_, inside, hi⟩ := base4K_geometry slot hk l
  exact decode inside.1 hi (by decide) rfl rfl rfl

private theorem decode2M (slot : Fin 16) {d : Nat} {k : Fin 512}
    (fit : offset2M d k + hugePageSize ≤ hugeBytes slot) :
    Decoded (base2M slot d k ||| 0xe7) (base2M slot d k) true := by
  obtain ⟨_, inside, hi⟩ := base2M_geometry slot fit
  have ha : (base2M slot d k).toNat % 0x200000 = 0 := inside.1
  exact decode (by omega) hi (by decide) rfl rfl rfl

def lookup (m : Ram) (slot : Fin 16) (i j k l : Fin 512) : Option UserLeaf :=
  if i.val = 0 ∧ j.val = 4 ∧ k.val < 32 then
    if entry m slot (3 + k.val) l &&& 5 == 5 then some (.page4K (base4K slot k.val l) true)
    else none
  else if i.val = 0 ∧ 8 ≤ j.val ∧ j.val < 40 then
    if entry m slot (35 + (j.val - 8)) k &&& 5 == 5 then
      some (.page2M (base2M slot (j.val - 8) k) true)
    else none
  else none

theorem Holds.walk (h : Holds m slot) (i j k l : Fin 512) :
    walkUserIndices m (c6iMetalLayout.slotPml4 slot) i j k l = .ok (lookup m slot i j k l) := by
  dsimp only [walkUserIndices, lookup]
  by_cases hi : i.val = 0
  · have r := h.follow (root slot) (by decide) i (q := 1) (by simp [nextPage, hi]) (by decide)
    simp only [r.user, r.ps, r.writable, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val = 4
    · have b := h.follow r.target (by decide) j (q := 2) (by simp [nextPage, hj]) (by decide)
      rw [ite_eq_right (show ¬(i.val = 0 ∧ 8 ≤ j.val ∧ j.val < 40) by omega)]
      simp only [b.user, b.ps, b.writable, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k.val < 32
      · have c := h.follow b.target (by decide) k (q := 3 + k.val)
          (by simp [nextPage, hk]) (by omega)
        rw [ite_eq_left (And.intro hi (And.intro hj hk))]
        simp only [c.user, c.ps, c.writable, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          read m c.target]
        rcases h.leaf4K k l hk with e | e
        · unfold NonUser at e
          rw [e]
          rfl
        · have f := decode4K slot hk l
          rw [e, f.user, f.writable, f.target]
          rfl
      · have stop := h.stop b.target (by decide) k (by simp [nextPage, hk])
        unfold NonUser at stop
        rw [ite_eq_right (show ¬(i.val = 0 ∧ j.val = 4 ∧ k.val < 32) by omega), stop]
        rfl
    · rw [ite_eq_right (show ¬(i.val = 0 ∧ j.val = 4 ∧ k.val < 32) by omega)]
      by_cases hd : 8 ≤ j.val ∧ j.val < 40
      · have b := h.follow r.target (by decide) j (q := 35 + (j.val - 8))
          (by simp [nextPage, hj, hd]) (by omega)
        rw [ite_eq_left (And.intro hi hd)]
        simp only [b.user, b.ps, b.writable, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          read m b.target]
        rcases h.leaf2M (j.val - 8) k (by omega) with e | ⟨fit, e⟩
        · unfold NonUser at e
          rw [e]
          rfl
        · have f := decode2M slot fit
          rw [e, f.user, f.ps, f.writable, f.target]
          rfl
      · have stop := h.stop r.target (by decide) j (by simp [nextPage, hj, hd])
        unfold NonUser at stop
        rw [ite_eq_right (show ¬(i.val = 0 ∧ 8 ≤ j.val ∧ j.val < 40) by omega), stop]
        rfl
  · have stop := h.stop (root slot) (by decide) i (by simp [nextPage, hi])
    unfold NonUser at stop
    simp only [hi, false_and, ↓reduceIte, stop]
    rfl

theorem Holds.walk_frame (h : Holds m slot)
    (hf : Frame (c6iMetalLayout.slotTables slot).contains m n) :
    ∀ i j k l, walkUserIndices n (c6iMetalLayout.slotPml4 slot) i j k l =
      walkUserIndices m (c6iMetalLayout.slotPml4 slot) i j k l := by
  intro i j k l
  rw [(h.frame hf).walk, h.walk]
  unfold lookup
  split
  · rw [entry_frame hf (show 3 + k.val < 67 by omega)]
  · split
    · rw [entry_frame hf (show 35 + (j.val - 8) < 67 by omega)]
    · rfl

private theorem private_only {i j k l : Fin 512}
    (hi : i.val = 0) (hj : j.val = 4) (hk : k.val < 32)
    (eq : base4K slot k.val l = privatePage.base) :
    slot = 0 ∧ (((i.val * 512 + j.val) * 512 + k.val) * 512 + l.val) * 4096 = privateVA := by
  obtain ⟨e, inside, _⟩ := base4K_geometry slot hk l
  rw [eq] at e inside
  by_cases hz : slot = 0
  · subst slot
    have private_base : privatePage.base.toNat = (c6iMetalLayout.slotBase 0).toNat + 0x3ef0000 :=
      by decide
    unfold privateVA
    exact ⟨rfl, by omega⟩
  · have hd := privatePage_layout.2.2.2 slot hz
    unfold PhysRange.disjoint at hd
    have size : privatePage.size = 4096 := rfl
    unfold pageInside at inside
    omega

theorem Holds.confined (h : Holds s.cpu.external slot) : userMappingsConfined s slot := by
  intro i j k l
  rw [h.walk]
  unfold lookup
  by_cases small : i.val = 0 ∧ j.val = 4 ∧ k.val < 32
  · rw [ite_eq_left small]
    by_cases u : (entry s.cpu.external slot (3 + k.val) l &&& 5 == 5) = true
    · rw [ite_eq_left u]
      exact ⟨(base4K_geometry slot small.2.2 l).2.1, private_only small.1 small.2.1 small.2.2⟩
    · rw [ite_eq_right u]
      trivial
  · rw [ite_eq_right small]
    by_cases big : i.val = 0 ∧ 8 ≤ j.val ∧ j.val < 40
    · rw [ite_eq_left big]
      by_cases u : (entry s.cpu.external slot (35 + (j.val - 8)) k &&& 5 == 5) = true
      · rw [ite_eq_left u]
        rcases h.leaf2M (j.val - 8) k (by omega) with e | ⟨fit, _⟩
        · unfold NonUser at e
          rw [e] at u
          contradiction
        · refine ⟨(base2M_geometry slot fit).2.1, ?_⟩
          unfold hugeVa hugeVaBase
          simp only [offset2M, hugePageSize] at fit ⊢
          omega
      · rw [ite_eq_right u]
        trivial
    · rw [ite_eq_right big]
      trivial

theorem Holds.serviceStart_iff (h : Holds s.cpu.external 0) :
    serviceStartPageMapped s ↔ ramReadU64 s.cpu.external 0x1c32780 = 0xbc3ef0067 := by
  change (walkUserIndices s.cpu.external (c6iMetalLayout.slotPml4 0) 0 4 31 240 =
    .ok (some (.page4K privatePage.base true))) ↔
    entry s.cpu.external 0 (3 + (31 : Fin 512).val) 240 = 0xbc3ef0067
  rw [h.walk, lookup, ite_eq_left (by decide)]
  constructor
  · intro walk
    rcases h.leaf4K 31 240 (by decide) with absent | mapped
    · unfold NonUser at absent
      rw [absent] at walk
      cases walk
    · exact mapped
  · intro e
    rw [e]
    rfl

theorem Holds.serviceStart (h : Holds s.cpu.external 0)
    (word : WordAt s.cpu.external 0x1c32780 0xbc3ef0067) : serviceStartPageMapped s :=
  h.serviceStart_iff.mpr word.value

end Kernel.Proofs.Direct.SlotMap
