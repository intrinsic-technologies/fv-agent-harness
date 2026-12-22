import Kernel.Proofs.FsRecoveryCloseFrame
import Kernel.Proofs.FsRecoveryCloseCell

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_reads entry_flag same_entry)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame saved_high)
open Kernel.Proofs.Direct.FsRun (Balanced Ends)
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {execOnly : Bool} {i q : Fin 16} {d f : Fin 32} {j : Fin 128}
  {s bp bx dest ksz : Addr} {words k nk : Nat}

def sweepMemory (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16) : Nat → Ram
  | 0 => m
  | k+1 =>
    let r := sweepMemory m execOnly s bp i k
    if hk : k < 32 then cellMemory r execOnly s bp i ⟨k,hk⟩ else r

def sweepCost (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16) : Nat → Nat
  | 0 => 0
  | k+1 =>
    sweepCost m execOnly s bp i k +
      if hk : k < 32 then cellCost (sweepMemory m execOnly s bp i k) execOnly s bp i ⟨k,hk⟩ + 3
      else 0

inductive Sweep (m : Ram) (execOnly : Bool) (s bp : Addr) (i : Fin 16) (words : Nat) :
    Nat → Ram → Prop where
  | zero : Sweep m execOnly s bp i words 0 m
  | step {k : Nat} {r n : Ram} (hk : k < 32) (prev : Sweep m execOnly s bp i words k r)
      (effect : CellEffect r execOnly s bp i ⟨k,hk⟩ words n) :
      Sweep m execOnly s bp i words (k+1) n

theorem Sweep.ram (h : Sweep m execOnly s bp i words k n) :
    n = sweepMemory m execOnly s bp i k := by
  induction h with
  | zero => rfl
  | step hk _ effect ih =>
    rw [effect.ram,ih,sweepMemory,dite_eq_left hk]

theorem Sweep.valid (h : Sweep m execOnly s bp i words k n) (st : Room s 48)
    (v : Valid words m) : Valid words n := by
  induction h with
  | zero => exact v
  | step _ _ effect ih => exact effect.valid st ih

theorem Sweep.frame (h : Sweep m execOnly s bp i words k n) (st : Room s 48) :
    Frame (Fixed i s 48) m n := by
  induction h with
  | zero => exact .refl _
  | step _ _ effect ih => exact ih.trans (effect.frame st)

theorem Sweep.survivors (h : Sweep m execOnly s bp i words k n) (st : Room s 48) :
    Survivors m n := by
  induction h with
  | zero => exact .refl _
  | step _ _ effect ih => exact ih.trans (effect.survivors st)

theorem Sweep.workFrame (h : Sweep m execOnly s bp i words k n) (st : Room s 48) :
    WorkFrame m n := by
  induction h with
  | zero => exact .refl _
  | step _ _ effect ih => exact ih.trans (effect.workFrame st)

theorem Sweep.ends (h : Sweep m execOnly s bp i words k n) (st : Room s 48)
    (ends : Ends m) : Ends n := by
  induction h with
  | zero => exact ends
  | step _ _ effect ih => exact effect.ends st ih

theorem Sweep.secret (h : Sweep m execOnly s bp i words k n) (st : Room s 48)
    (sec : SecretInv nk ksz m) : SecretInv nk ksz n := by
  induction h with
  | zero => exact sec
  | step _ _ effect ih => exact effect.secret st ih

theorem Sweep.pending (h : Sweep m execOnly s bp i words k n) (st : Room s 48)
    (other : q ≠ i ∨ k ≤ f.val) :
    Direct.FsRecovery.entry n q f = Direct.FsRecovery.entry m q f := by
  induction h with
  | zero => rfl
  | @step k r n hk _ effect ih =>
    have ne : q ≠ i ∨ f ≠ ⟨k,hk⟩ := by
      rcases other with ne | later
      · exact .inl ne
      · right
        intro eq
        have same : f.val = k := congrArg Fin.val eq
        omega
    exact (effect.other st ne).trans (ih (by omega))

theorem Sweep.outcome (h : Sweep m execOnly s bp i words k n) (st : Room s 48)
    (past : d.val < k) : Outcome m n execOnly i d := by
  induction h with
  | zero => omega
  | @step k r n hk prev effect ih =>
    by_cases eq : d = ⟨k,hk⟩
    · subst d
      exact (effect.outcome st).before (prev.pending st (.inr (Nat.le_refl k)))
    · have ne : d.val ≠ k := fun e => eq (Fin.ext e)
      exact (ih (by omega)).after (effect.other st (.inr eq))

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
