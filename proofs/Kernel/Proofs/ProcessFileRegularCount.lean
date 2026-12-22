import Kernel.Proofs.ProcessFileRegularOccupied
import Kernel.Proofs.ProcessFileRegularVisits
import Kernel.Proofs.ProcessRunDrop
import Kernel.Proofs.RegistryFileTables

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def fold {d : Nat} (f : Fin d → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => fold f i + (if lt : i < d then f ⟨i,lt⟩ else 0)

private theorem step {d : Nat} (f : Fin d → Nat) (i : Nat) (lt : i < d) :
    fold f (i+1) = fold f i + f ⟨i,lt⟩ := by
  change fold f i + (if h : i < d then f ⟨i,h⟩ else 0) = _
  rw [dite_eq_left lt]

theorem member {d : Nat} (f : Fin d → Nat) (j : Fin d) (n : Nat)
    (lo : j.val < n) (hi : n ≤ d) : f j ≤ fold f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lt : n < d := by omega
    rw [step f n lt]
    by_cases eq : n = j.val
    · rw [show (⟨n,lt⟩ : Fin d) = j by exact Fin.ext eq]
      omega
    · have := ih (by omega) (by omega)
      omega

theorem upper {d : Nat} (f : Fin d → Nat) (b : Nat)
    (small : ∀ k, f k ≤ b) (n : Nat) (hi : n ≤ d) : fold f n ≤ n*b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have lt : n < d := by omega
    rw [step f n lt, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (small _)

theorem exchange {d : Nat} (f g : Fin d → Nat) (j : Fin d)
    (same : ∀ k, k ≠ j → f k = g k) :
    fold g d + f j = fold f d + g j := by
  have partialEq (n : Nat) (hi : n ≤ d) :
      fold g n + (if j.val < n then f j else 0) =
      fold f n + (if j.val < n then g j else 0) := by
    induction n with
    | zero =>
      simp only [Nat.not_lt_zero,↓reduceIte,fold]
    | succ n ih =>
      have lt : n < d := by omega
      have before := ih (by omega)
      rw [step g n lt,step f n lt]
      by_cases eq : j.val = n
      · have ix : (⟨n,lt⟩ : Fin d) = j := Fin.ext eq.symm
        rw [ix,ite_eq_left (show j.val < n+1 by omega),
          ite_eq_left (show j.val < n+1 by omega)]
        simp only [show ¬ j.val < n by omega,↓reduceIte] at before
        omega
      · have e := same ⟨n,lt⟩ (fun s => eq (congrArg Fin.val s.symm))
        simp only [show j.val < n+1 ↔ j.val < n by omega]
        omega
  have eq := partialEq d (Nat.le_refl _)
  rw [ite_eq_left j.isLt,ite_eq_left j.isLt] at eq
  exact eq

def desc (m : Ram) (u : Inode) (k : Description) : Nat :=
  if (openFile m k).refs ≠ 0 ∧ (ofKind m k.val = 1 ∨ ofKind m k.val = 2) ∧
      (ofObj m k.val).toNat = u.val then 1 else 0

def dir (m : Ram) (u : Inode) (i : Fin 16) : Nat :=
  if (SlotModel.Schedule.stateWord m i = 1 ∨ SlotModel.Schedule.stateWord m i = 2) ∧
      (SlotModel.ProcessRun.cwd m i).toNat = u.val then 1 else 0

def count (m : Ram) (u : Inode) := fold (desc m u) 128 + fold (dir m u) 16

def account (m : Ram) := inoId m 0 ≠ 0 ∧ ∀ u : Inode, 4 ≤ u.val →
  (inoId m u.val ≠ 0 → (inoRefs m u.val).toNat = count m u) ∧
  (0 < count m u → inoId m u.val ≠ 0)

theorem bound (m : Ram) (u : Inode) : count m u ≤ 144 :=
  Nat.add_le_add
    (upper (desc m u) 1 (fun k => by unfold desc; split <;> decide) 128 (Nat.le_refl _))
    (upper (dir m u) 1 (fun i => by unfold dir; split <;> decide) 16 (Nat.le_refl _))

theorem occupiedOf [Kernel.Proofs.NetworkConfig] (all : AtUser account) : AtUser Occupied := by
  intro w e sig b j boot cov user
  have h := all boot cov user
  refine ⟨h.1,?_⟩
  intro k refs kind u obj
  by_cases hi : 4 ≤ u.val
  · apply (h.2 u hi).2
    let m := (traceWith e sig b j).cpu.external
    have one : desc m u k = 1 := by
      unfold desc
      exact ite_eq_left ⟨refs,kind,obj⟩
    have pos := member (desc m u) k 128 k.isLt (Nat.le_refl _)
    rw [one] at pos
    exact Nat.le_trans pos (Nat.le_add_right _ _)
  rcases (ProcessBoundary.family.work.physical.user boot cov user).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · have rt := src.resources.tables
    rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 by omega) with
      eq | eq | eq | eq
    · rw [eq]; exact h.1
    · rw [eq, rt.boot.key.dir_id]; decide
    · rw [eq, rt.boot.key.key_id]; decide
    · rw [eq, rt.dir.id]; decide
  · exact absurd (priv.symm.trans user) (by decide)

theorem acquire {m r : Ram} (old : account m) (target : Nat)
    (id : ∀ i, i < 256 → inoId r i = inoId m i)
    (valid : ∀ u : Inode, 4 ≤ u.val → u.val = target → inoId m u.val ≠ 0)
    (inc : ∀ u : Inode, 4 ≤ u.val → u.val = target →
      inoRefs r u.val = inoRefs m u.val + 1 ∧ count r u = count m u + 1)
    (other : ∀ u : Inode, 4 ≤ u.val → u.val ≠ target →
      inoRefs r u.val = inoRefs m u.val ∧ count r u = count m u) : account r := by
  refine ⟨?_,?_⟩
  · rw [id 0 (by decide)]; exact old.1
  intro u hi
  rw [id u.val u.isLt]
  by_cases eq : u.val = target
  · have live := valid u hi eq
    have bal := (old.2 u hi).1 live
    have small := bound m u
    obtain ⟨refs,more⟩ := inc u hi eq
    refine ⟨fun _ => ?_,fun _ => live⟩
    rw [refs,more,BitVec.toNat_add,bal]
    change (count m u + 1) % 2^32 = count m u + 1
    exact Nat.mod_eq_of_lt (by omega)
  · obtain ⟨refs,same⟩ := other u hi eq
    rw [refs,same]
    exact old.2 u hi

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
