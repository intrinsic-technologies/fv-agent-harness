import Kernel.Proofs.FsRecoveryFlags
import Kernel.Proofs.TableFrameStore

namespace Kernel.Proofs.Direct.FsRecovery
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

local notation "lm" => KernelLinkMap.pinned

def entry (m : Ram) (p : Fin 16) (d : Fin 32) : BitVec 32 :=
  memLoad m (fdAddr lm p d) 32

def inherited (v : BitVec 32) : BitVec 32 :=
  if v.extractLsb' 16 8 &&& 2 = 0 then v else 0

def number (v : BitVec 32) : Nat := (v.extractLsb' 0 16).toNat

def bump (m : Ram) (n : Nat) : Ram :=
  if n = 0 then m else
    let a := openFileAddr lm (n-1)
    memStore m a (memLoad m a 32 + 1)

def forkStep (m : Ram) (p c : Fin 16) (d : Fin 32) : Ram :=
  let v := inherited (entry m p d)
  bump (memStore m (fdAddr lm c d) v) (number v)

def forkPrefix (m : Ram) (p c : Fin 16) : Nat → Ram
  | 0 => m
  | n+1 =>
    let t := forkPrefix m p c n
    if h : n < 32 then forkStep t p c ⟨n,h⟩ else t

def ForkFixed (c : Fin 16) (x : Addr) : Prop :=
  (x.toNat < 0x20d210 + 912*c.val + 776 ∨ 0x20d210 + 912*c.val + 904 ≤ x.toNat) ∧
  ∀ j < 128, x.toNat < 0x211d60 + 24*j ∨ 0x211d60 + 24*j + 4 ≤ x.toNat

def Bounded (m : Ram) (p : Fin 16) : Prop :=
  ∀ d, number (entry m p d) ≤ 128

variable {m : Ram} {p c : Fin 16} {d : Fin 32}

theorem entry_number (m : Ram) (p : Fin 16) (d : Fin 32) :
    number (entry m p d) = (ramReadU16 m (fdAddr lm p d)).toNat := by
  have e := extractLsb'_memLoad m (fdAddr lm p d) (n := 32) 0 16
    (by decide) (by decide) (by decide)
  change _ = memLoad m (fdAddr lm p d + 0) 16 at e
  rw [show fdAddr lm p d + (0 : Addr) = fdAddr lm p d from BitVec.add_zero _,
    (descriptor_reads m p d).1] at e
  unfold number entry
  rw [e]
  rfl

theorem entry_flag (m : Ram) (p : Fin 16) (d : Fin 32) :
    (entry m p d).extractLsb' 16 8 = memLoad m (fdAddr lm p d + 2) 8 :=
  extractLsb'_memLoad m (fdAddr lm p d) (n := 32) 16 8 (by decide) (by decide) (by decide)

theorem inherited_bound {v : BitVec 32} (h : number v ≤ 128) :
    number (inherited v) ≤ 128 := by
  unfold inherited
  split
  · exact h
  · decide

theorem reference_nat {j : Nat} (hj : j < 128) :
    (openFileAddr lm j).toNat = 0x211d60 + 24*j := by
  change (BitVec.ofNat 64 (0x211d60 + 24*j)).toNat = _
  exact addr_nat (by omega)

theorem bump_frame (m : Ram) (c : Fin 16) {n : Nat} (hn : n ≤ 128) :
    Frame (ForkFixed c) m (bump m n) := by
  unfold bump
  split
  · exact Frame.refl _
  · have hi : n-1 < 128 := by omega
    apply BootPT.store_frame
    rw [Apart, reference_nat hi]
    exact ⟨by omega, fun x hx => hx.2 _ hi⟩

theorem bump_entry (m : Ram) (i : Fin 16) (fd : Fin 32) {n : Nat} (hn : n ≤ 128) :
    entry (bump m n) i fd = entry m i fd := by
  unfold entry bump
  split
  · rfl
  · have hi : n-1 < 128 := by omega
    apply memLoad_memStore_of_rangeApart
    have := i.isLt
    have := fd.isLt
    apply RangeApart.of_toNat <;> simp only [reference_nat hi, descriptor_nat] <;> omega

theorem store_entry (m : Ram) (c i : Fin 16) (d fd : Fin 32) (v : BitVec 32) :
    entry (memStore m (fdAddr lm c d) v) i fd =
      if i = c ∧ fd = d then v else entry m i fd := by
  unfold entry
  split
  next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact memLoad_memStore_same _ _ _ (by decide) (by decide)
  next h =>
      have ne : i.val ≠ c.val ∨ fd.val ≠ d.val := by
        by_cases e : i.val = c.val
        · exact .inr fun f => h ⟨Fin.ext e, Fin.ext f⟩
        · exact .inl e
      have := c.isLt
      have := i.isLt
      have := d.isLt
      have := fd.isLt
      apply memLoad_memStore_of_rangeApart
      apply RangeApart.of_toNat <;> simp only [descriptor_nat] <;> omega

theorem forkStep_frame (m : Ram) (p c : Fin 16) (d : Fin 32)
    (h : number (entry m p d) ≤ 128) :
    Frame (ForkFixed c) m (forkStep m p c d) := by
  unfold forkStep
  refine Frame.trans ?_ (bump_frame _ c (inherited_bound h))
  apply BootPT.store_frame
  have := c.isLt
  have := d.isLt
  rw [Apart, descriptor_nat]
  refine ⟨by omega, fun x hx => ?_⟩
  have := hx.1
  omega

theorem forkStep_entry (m : Ram) (p c i : Fin 16) (d fd : Fin 32)
    (h : number (entry m p d) ≤ 128) :
    entry (forkStep m p c d) i fd =
      if i = c ∧ fd = d then inherited (entry m p d) else entry m i fd := by
  unfold forkStep
  rw [bump_entry _ _ _ (inherited_bound h), store_entry]

theorem fork_prefix (diff : p ≠ c) (bound : Bounded m p) (n : Nat) (hn : n ≤ 32) :
    Frame (ForkFixed c) m (forkPrefix m p c n) ∧
    ∀ i fd, entry (forkPrefix m p c n) i fd =
      if i = c ∧ fd.val < n then inherited (entry m p fd) else entry m i fd := by
  induction n with
  | zero =>
    refine ⟨Frame.refl _, fun i fd => ?_⟩
    rw [ite_eq_right (by omega)]
    rfl
  | succ n ih =>
    obtain ⟨frame, slots⟩ := ih (by omega)
    have lt : n < 32 := by omega
    let d : Fin 32 := ⟨n,lt⟩
    have src : entry (forkPrefix m p c n) p d = entry m p d := by
      rw [slots, ite_eq_right (fun h => diff h.1)]
    have h : number (entry (forkPrefix m p c n) p d) ≤ 128 := by rw [src]; exact bound d
    rw [forkPrefix, dite_eq_left lt]
    refine ⟨frame.trans (forkStep_frame _ _ _ d h), fun i fd => ?_⟩
    rw [forkStep_entry _ _ _ _ d _ h, src, slots]
    have hd : d.val = n := rfl
    by_cases ic : i = c
    · by_cases eq : fd = d
      · subst fd
        simp [ic, hd]
      · have ne : fd.val ≠ n := fun e => eq (Fin.ext (e.trans hd.symm))
        have cut : fd.val < n+1 ↔ fd.val < n := by omega
        simp [ic, eq, cut]
    · simp [ic]

theorem fork_copy (diff : p ≠ c) (bound : Bounded m p) :
    Frame (ForkFixed c) m (forkPrefix m p c 32) ∧
    ∀ fd, entry (forkPrefix m p c 32) c fd = inherited (entry m p fd) := by
  obtain ⟨frame, slots⟩ := fork_prefix diff bound 32 (by decide)
  exact ⟨frame, fun fd => (slots c fd).trans (ite_eq_left ⟨rfl, fd.isLt⟩)⟩

theorem fixed_low (c : Fin 16) {x : Addr} (h : x.toNat < 0x20d210) :
    ForkFixed c x := ⟨.inl (by omega), fun _ _ => .inl (by omega)⟩

theorem fixed_high (c : Fin 16) {x : Addr} (h : 0x212960 ≤ x.toNat) :
    ForkFixed c x := by
  have := c.isLt
  exact ⟨.inr (by omega), fun _ _ => .inr (by omega)⟩

end Kernel.Proofs.Direct.FsRecovery
