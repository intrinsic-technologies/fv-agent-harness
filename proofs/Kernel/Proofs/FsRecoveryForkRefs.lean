import Kernel.Proofs.FsRecoveryForkRead
import Kernel.Proofs.FsRunRefs
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.FsRecovery
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open FsRun

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {m : Ram} {p c : Fin 16} {d : Fin 32}

theorem reference_read (m : Ram) (j : Fin 128) :
    memLoad m (openFileAddr lm j.val) 32 =
      (ramReadU32 m (openFileAddr lm j.val)).toBitVec := by
  let b : Uart.Bus := ⟨m, 0, [], []⟩
  have low : (openFileAddr lm j.val).toNat + 4 ≤ 2^30 := by
    rw [reference_nat j.isLt]
    omega
  exact (BusMemory.load_ram b _ 32 low).symm.trans (BusMemory.load_dword b _ low)

theorem reference_count (m : Ram) (j : Fin 128) :
    (memLoad m (openFileAddr lm j.val) 32).toNat =
      (ramReadU32 m (openFileAddr lm j.val)).toNat := by
  rw [reference_read]
  rfl

theorem store_entry_refs (m : Ram) (c : Fin 16) (d : Fin 32) (v : BitVec 32)
    (j : Fin 128) :
    memLoad (memStore m (fdAddr lm c d) v) (openFileAddr lm j.val) 32 =
      memLoad m (openFileAddr lm j.val) 32 := by
  apply read_past
  rw [Separate, descriptor_nat, reference_nat j.isLt]
  omega

theorem bump_refs (m : Ram) {n : Nat} (hn : n ≤ 128) (j : Fin 128)
    (bound : (memLoad m (openFileAddr lm j.val) 32).toNat ≤ 512) :
    (memLoad (bump m n) (openFileAddr lm j.val) 32).toNat =
      (memLoad m (openFileAddr lm j.val) 32).toNat + if n = j.val+1 then 1 else 0 := by
  unfold bump
  by_cases zero : n = 0
  · simp [zero]
  rw [ite_eq_right zero]
  by_cases hit : n = j.val + 1
  · rw [ite_eq_left hit, show n - 1 = j.val by omega,
      memLoad_memStore_same _ _ _ (by decide) (by decide), BitVec.toNat_add]
    change ((memLoad m (openFileAddr lm j.val) 32).toNat + 1) % 2^32 = (memLoad m (openFileAddr lm j.val) 32).toNat + 1
    apply Nat.mod_eq_of_lt
    omega
  · rw [ite_eq_right hit, Nat.add_zero, read_past]
    rw [Separate, reference_nat (show n-1 < 128 by omega), reference_nat j.isLt]
    omega

theorem forkStep_refs (bal : Balanced m) (c : Fin 16) (h : number (entry m p d) ≤ 128)
    (j : Fin 128) :
    (ramReadU32 (forkStep m p c d) (openFileAddr lm j.val)).toNat =
      (ramReadU32 m (openFileAddr lm j.val)).toNat + points (forkStep m p c d) j c d := by
  rw [points, ← entry_number, forkStep_entry _ _ _ _ _ _ h, ite_eq_left (show c = c ∧ d = d from ⟨rfl,rfl⟩),
    ← reference_count, ← reference_count, forkStep]
  rw [bump_refs _ (inherited_bound h) j, store_entry_refs]
  rw [store_entry_refs, reference_count]
  exact bal.bound j

theorem forkStep_balanced (bal : Balanced m) (empty : number (entry m c d) = 0)
    (h : number (entry m p d) ≤ 128) :
    Balanced (forkStep m p c d) := by
  apply bal.replace c d
  · intro i f sep
    symm
    refine (same_entry ?_).1
    rw [forkStep_entry _ _ _ _ _ _ h, ite_eq_right]
    exact fun e => sep.elim (· e.1) (· e.2)
  · intro j
    have no : points m j c d = 0 := by simp [points, ← entry_number, empty]
    rw [no, Nat.add_zero, forkStep_refs bal c h]

theorem fork_inputs (diff : p ≠ c) (bound : Bounded m p)
    (empty : ∀ f, (ramReadU16 m (fdAddr lm c f)).toNat = 0) (d : Fin 32) :
    number (entry (forkPrefix m p c d.val) c d) = 0 ∧
    number (entry (forkPrefix m p c d.val) p d) ≤ 128 := by
  have slots := (fork_prefix diff bound d.val (by omega)).2
  rw [slots, slots, ite_eq_right (fun h => Nat.lt_irrefl _ h.2),
    ite_eq_right (fun h => diff h.1)]
  exact ⟨(entry_number _ _ _).trans (empty d), bound d⟩

theorem fork_balanced (diff : p ≠ c) (bound : Bounded m p)
    (empty : ∀ f, (ramReadU16 m (fdAddr lm c f)).toNat = 0)
    (bal : Balanced m) (n : Nat) (hn : n ≤ 32) :
    Balanced (forkPrefix m p c n) := by
  induction n with
  | zero => exact bal
  | succ n ih =>
    have lt : n < 32 := by omega
    obtain ⟨dst, src⟩ := fork_inputs diff bound empty ⟨n,lt⟩
    rw [forkPrefix, dite_eq_left lt]
    exact forkStep_balanced (ih (by omega)) dst src

end Kernel.Proofs.Direct.FsRecovery
