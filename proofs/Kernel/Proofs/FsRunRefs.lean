import Kernel.Proofs.FsRunChannels

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def points (m : Ram) (idx : Fin 128) (i : Fin 16) (fd : Fin 32) : Nat :=
  if (ramReadU16 m (fdAddr lm i fd)).toNat = idx.val + 1 then 1 else 0

private def count (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + f n

private def role (q : Nat) : Fin 16 := ⟨q/32%16, by omega⟩
private def cell (q : Nat) : Fin 32 := ⟨q%32, by omega⟩

def aliases (m : Ram) (idx : Fin 128) : Nat :=
  count (fun q => points m idx (role q) (cell q)) 512

def Balanced (m : Ram) : Prop :=
  ∀ idx : Fin 128, (ramReadU32 m (openFileAddr lm idx.val)).toNat = aliases m idx

variable {m r : Ram}

private theorem count_bound (f : Nat → Nat) (le : ∀ q, f q ≤ 1) (n : Nat) : count f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [count]; exact Nat.add_le_add ih (le n)

private theorem count_mem (f : Nat → Nat) (q n : Nat) (lt : q < n) : f q ≤ count f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases eq : q = n
    · rw [eq]; omega
    · have := ih (by omega)
      omega

private theorem count_replace (f g : Nat → Nat) (q : Nat)
    (same : ∀ u < 512, u ≠ q → f u = g u) (n : Nat) (bound : n ≤ 512) :
    count g n + (if q < n then f q else 0) =
    count f n + (if q < n then g q else 0) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, count]
    have prev := ih (by omega)
    by_cases eq : n = q
    · subst q
      simp only [Nat.lt_succ_self, ↓reduceIte, Nat.lt_irrefl] at prev ⊢
      omega
    · have := same n (by omega) eq
      simp only [show q < n+1 ↔ q < n by omega]
      omega

private theorem at_position (i : Fin 16) (fd : Fin 32) :
    role (32*i.val + fd.val) = i ∧ cell (32*i.val + fd.val) = fd := by
  unfold role cell
  constructor <;> apply Fin.ext <;> dsimp only <;> omega

theorem Balanced.bound (h : Balanced m) (idx : Fin 128) :
    (ramReadU32 m (openFileAddr lm idx.val)).toNat ≤ 512 := by
  rw [h idx]
  exact count_bound _ (fun _ => by unfold points; split <;> decide) _

theorem Balanced.holds (h : Balanced m) (i : Fin 16) (fd : Fin 32) (idx : Fin 128)
    (slot : (ramReadU16 m (fdAddr lm i fd)).toNat = idx.val + 1) :
    ramReadU32 m (openFileAddr lm idx.val) ≠ 0 := by
  have hit := count_mem (fun q => points m idx (role q) (cell q))
    (32*i.val + fd.val) 512 (by omega)
  rw [(at_position i fd).1,(at_position i fd).2,points,ite_eq_left slot] at hit
  change 1 ≤ aliases m idx at hit
  rw [← h idx] at hit
  intro zero
  rw [zero] at hit
  exact absurd hit (by decide)

theorem Balanced.replace (h : Balanced m) (i : Fin 16) (fd : Fin 32)
    (same : ∀ j d, j ≠ i ∨ d ≠ fd →
      ramReadU16 m (fdAddr lm j d) = ramReadU16 r (fdAddr lm j d))
    (refs : ∀ idx : Fin 128,
      (ramReadU32 r (openFileAddr lm idx.val)).toNat + points m idx i fd =
      (ramReadU32 m (openFileAddr lm idx.val)).toNat + points r idx i fd) :
    Balanced r := by
  intro idx
  have d := count_replace (fun q => points m idx (role q) (cell q))
    (fun q => points r idx (role q) (cell q)) (32*i.val + fd.val) (by
      intro q hq ne
      have sep : role q ≠ i ∨ cell q ≠ fd := by
        by_cases eq : role q = i
        · right
          intro ec
          apply ne
          rw [← eq, ← ec]
          change q = 32 * (q/32%16) + q%32
          omega
        · exact .inl eq
      unfold points
      rw [same _ _ sep]) 512 (Nat.le_refl _)
  have validPos : 32*i.val + fd.val < 512 := by omega
  rw [ite_eq_left validPos, ite_eq_left validPos,
    (at_position i fd).1,(at_position i fd).2] at d
  change aliases r idx + points m idx i fd = aliases m idx + points r idx i fd at d
  have update := refs idx
  rw [h idx, ← d] at update
  exact Nat.add_right_cancel update

theorem Balanced.frame (h : Balanced m)
    (slots : ∀ i d, ramReadU16 m (fdAddr lm i d) = ramReadU16 r (fdAddr lm i d))
    (refs : ∀ idx : Fin 128,
      ramReadU32 m (openFileAddr lm idx.val) = ramReadU32 r (openFileAddr lm idx.val)) :
    Balanced r := by
  apply h.replace 0 0 (fun i d _ => slots i d)
  intro idx
  rw [refs idx, points, points, slots]

end Kernel.Proofs.Direct.FsRun
