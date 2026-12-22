import Harness.Proofs.HybridWalk

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Hybrid

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf

variable {slot : Fin 16} {m : Ram} {va len stop : Nat} {write : Bool}

def need (big write : Bool) : BitVec 64 :=
  (if big then 0x85 else 5) ||| (if write then 2 else 0)

theorem need_iff (e : BitVec 64) (big write : Bool) :
    e &&& need big write = need big write ↔
      user e = true ∧ (big = true → large e = true) ∧
      (write = true → writable e = true) := by
  have bit : e &&& 128 ≠ 0 ↔ e &&& 128 = 128 := by
    have h : e &&& 128 = 0 ∨ e &&& 128 = 128 := by
      have hi := Nat.and_div_two_pow (a := e.toNat) (b := 128) (n := 7)
      have lo := Nat.and_mod_two_pow (a := e.toNat) (b := 128) (n := 7)
      rw [show 128 / 2^7 = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod] at hi
      rw [show 128 % 2^7 = 0 by decide, Nat.and_zero] at lo
      simp only [← BitVec.toNat_inj, BitVec.toNat_and]
      change e.toNat &&& 128 = 0 ∨ e.toNat &&& 128 = 128
      omega
    exact ⟨fun ne => h.resolve_left ne, fun eq => eq.symm ▸ (by decide : (128#64) ≠ 0)⟩
  have splitMask (x y : BitVec 64) :
      e &&& (x ||| y) = x ||| y ↔ e &&& x = x ∧ e &&& y = y := by
    constructor
    · intro h
      have l : (x ||| y) &&& x = x := by
        rw [BitVec.and_comm]
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
      have r : (x ||| y) &&& y = y := by
        rw [BitVec.or_comm, BitVec.and_comm]
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
      exact ⟨by simpa only [BitVec.and_assoc, l] using congrArg (· &&& x) h,
        by simpa only [BitVec.and_assoc, r] using congrArg (· &&& y) h⟩
    · rintro ⟨hx, hy⟩
      have dist : e &&& (x ||| y) = (e &&& x) ||| (e &&& y) := by
        apply BitVec.eq_of_getLsbD_eq
        intro i _
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
        cases e.getLsbD i <;> rfl
      rw [dist, hx, hy]
  have extra : e &&& 0x85 = 0x85 ↔ e &&& 5 = 5 ∧ e &&& 128 = 128 :=
    splitMask 5 128
  cases big <;> cases write <;>
    simp only [need, splitMask, Bool.false_eq_true, ↓reduceIte, user, large, writable,
      extra, bne_iff_ne, bit, beq_iff_eq, show e &&& (0 : BitVec 64) = 0 from BitVec.and_zero, true_and, and_true, true_implies, false_implies,
      and_assoc]

def allowed (m : Ram) (slot : Fin 16) (write : Bool) (va : Nat) : Prop :=
  let e := ramReadU64 m (entryAddr slot va)
  window slot va ∧ permitted va e ∧ (write = true → writable e = true)

def tests (m : Ram) (slot : Fin 16) (write big : Bool) (va stop : Nat) : Prop :=
  let stride := if big then hugePageSize else 4096
  ∀ i, va / stride ≤ i → i * stride < stop →
    ramReadU64 m (entryAddr slot (i * stride)) &&& need big write = need big write

def check_leaves (m : Ram) (slot : Fin 16) (write : Bool) (va stop : Nat) : Prop :=
  (USER_VA_BASE ≤ va ∧ stop ≤ USER_VA_BASE + userWindowSize ∧ tests m slot write false va stop) ∨
  (hugeVaBase ≤ va ∧ stop ≤ hugeVaBase + hugeBytes slot ∧ tests m slot write true va stop)

def uaccess_ok (m : Ram) (slot : Fin 16) (write : Bool) (va len : Nat) : Prop :=
  len = 0 ∨ (va + len < 2^64 ∧ check_leaves m slot write va (va + len))

private theorem base_allowed (h : baseWindow va) (write : Bool) :
    allowed m slot write va ↔
      ramReadU64 m (entryAddr slot (va / 4096 * 4096)) &&& need false write = need false write := by
  have hw : window slot va := .inl h
  have eq : entryAddr slot (va / 4096 * 4096) = entryAddr slot va := by
    have b := h
    unfold baseWindow USER_VA_BASE userWindowSize at b
    have hb : baseWindow (va / 4096 * 4096) := by
      unfold baseWindow USER_VA_BASE userWindowSize
      omega
    rw [entryAddr, ite_eq_left hb, entryAddr, ite_eq_left h,
      show (va / 4096 * 4096 - USER_VA_BASE) / 4096 = (va - USER_VA_BASE) / 4096 by
        unfold USER_VA_BASE; omega]
  rw [eq, need_iff]
  simp [allowed, hw, permitted, h]

private theorem huge_allowed (h : hugeVa slot va) (write : Bool) :
    allowed m slot write va ↔
      ramReadU64 m (entryAddr slot (va / hugePageSize * hugePageSize)) &&& need true write =
        need true write := by
  have hw : window slot va := .inr h
  have eq : entryAddr slot (va / hugePageSize * hugePageSize) = entryAddr slot va := by
    have b := h
    unfold hugeVa hugeVaBase at b
    have hb : hugeVa slot (va / hugePageSize * hugePageSize) := by
      unfold hugeVa hugeVaBase hugePageSize
      omega
    rw [entryAddr, ite_eq_right (huge_not_base hb), entryAddr, ite_eq_right (huge_not_base h),
      show (va / hugePageSize * hugePageSize - hugeVaBase) / hugePageSize =
        (va - hugeVaBase) / hugePageSize by unfold hugePageSize hugeVaBase; omega]
  rw [eq, need_iff]
  simp [allowed, hw, permitted, huge_not_base h, and_assoc]

theorem check_leaves_iff (pos : va < stop) :
    check_leaves m slot write va stop ↔ ∀ x, va ≤ x → x < stop → allowed m slot write x := by
  constructor
  · rintro (⟨lo, hi, guard⟩|⟨lo, hi, guard⟩) x hx ht
    · apply (base_allowed ⟨by omega, by omega⟩ write).mpr
      exact guard (x / 4096) (by change va / 4096 ≤ _; omega)
        (by change x / 4096 * 4096 < stop; omega)
    · apply (huge_allowed ⟨by omega, by omega⟩ write).mpr
      exact guard (x / hugePageSize) (by change va / hugePageSize ≤ _; unfold hugePageSize; omega)
        (by change x / hugePageSize * hugePageSize < stop; unfold hugePageSize; omega)
  · intro all
    rcases (all va (Nat.le_refl _) pos).1 with hb|hh
    · have high : stop ≤ USER_VA_BASE + userWindowSize := by
        apply Classical.byContradiction
        intro bad
        have h := (all (USER_VA_BASE + userWindowSize) (Nat.le_of_lt hb.2)
          (Nat.lt_of_not_ge bad)).1
        unfold window baseWindow hugeVa USER_VA_BASE userWindowSize hugeVaBase at h
        omega
      refine .inl ⟨hb.1, high, ?_⟩
      intro i lo hi
      change va / 4096 ≤ i at lo
      change i * 4096 < stop at hi
      let x := max va (i * 4096)
      have hx : va ≤ x := Nat.le_max_left _ _
      have ht : x < stop := by unfold x; omega
      have a := (base_allowed (slot := slot) (va := x) (m := m)
        ⟨Nat.le_trans hb.1 hx, by omega⟩ write).mp (all x hx ht)
      rw [show x / 4096 = i by unfold x; omega] at a
      exact a
    · have last := (all (stop-1) (by omega) (by omega)).1
      have high : stop ≤ hugeVaBase + hugeBytes slot := by
        have low := hh.1
        unfold window baseWindow hugeVa USER_VA_BASE userWindowSize hugeVaBase at last
        unfold hugeVaBase at low ⊢
        omega
      refine .inr ⟨hh.1, high, ?_⟩
      intro i lo hi
      change va / hugePageSize ≤ i at lo
      change i * hugePageSize < stop at hi
      let x := max va (i * hugePageSize)
      have hx : va ≤ x := Nat.le_max_left _ _
      have ht : x < stop := by unfold x; omega
      have a := (huge_allowed (slot := slot) (va := x) (m := m)
        ⟨Nat.le_trans hh.1 hx, by omega⟩ write).mp (all x hx ht)
      rw [show x / hugePageSize = i by unfold x; unfold hugePageSize at lo ⊢; omega] at a
      exact a

theorem uaccess_ok_iff :
    uaccess_ok m slot write va len ↔ ∀ i < len, allowed m slot write (va + i) := by
  by_cases z : len = 0
  · simp [uaccess_ok, z]
  rw [uaccess_ok, or_iff_right z, check_leaves_iff (by omega)]
  constructor
  · exact fun h i hi => h.2 _ (by omega) (by omega)
  · intro h
    have last := (h (len-1) (by omega)).1
    have lim : hugeBytes slot ≤ 32 * 2^30 := Nat.min_le_left _ _
    constructor
    · unfold window baseWindow hugeVa USER_VA_BASE userWindowSize hugeVaBase at last
      omega
    · intro x hx ht
      have a := h (x-va) (by omega)
      rwa [Nat.add_sub_of_le hx] at a

end JobChannel.HTTPS.Agent.Low.Hybrid
