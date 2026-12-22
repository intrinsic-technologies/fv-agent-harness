import Kernel.Proofs.ProcessOutsideCwdStores
import Kernel.Proofs.ProcessFileBytesRegion

namespace Kernel.Proofs.Direct.ProcessFileBytes.Chdir
open X86 X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

private def maskAux (exclude : Nat) : Nat → Ram
  | 0 => ∅
  | n+1 => memStore (maskAux exclude n) (inodeAddr n + 28) (if n = exclude then 0#32 else 1#32)

private theorem linkAux (exclude n u : Nat) (hi : n ≤ 256) (lt : u < n) :
    inoNlink (maskAux exclude n) u = if u = exclude then 0 else 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maskAux]
    by_cases eq : n = u
    · subst n
      exact memLoad_memStore_same32 _ _ _
    have hn : n < 256 := hi
    have hu : u < 256 := by omega
    have apart := inodeAddr_apart hn hu eq
    have boundN := inodeAddr_bounds hn
    have boundU := inodeAddr_bounds hu
    have offN : (inodeAddr n + 28).toNat = (inodeAddr n).toNat + 28 :=
      fieldAddr_toNat hn (c := 28) (by decide)
    have offU : (inodeAddr u + 28).toNat = (inodeAddr u).toNat + 28 :=
      fieldAddr_toNat hu (c := 28) (by decide)
    unfold inoNlink
    rw [KernelObjects.Ramfs.memLoad_memStore_apart _ _ (by omega) (by omega) (by omega)]
    exact ih (by omega) (by omega)

def mask (exclude : Nat) : Ram := maskAux exclude 256

theorem skipped {o : Nat} (ho : o < 256) : inoNlink (mask o) o = 0 := by
  exact (linkAux o 256 o (Nat.le_refl _) ho).trans (ite_eq_left rfl)

theorem region {exclude : Nat} (u : ProcessView.Files.Inode) (ne : u.val ≠ exclude)
    {m r : Ram} (fr : Frame (ProcessOutside.Release.Stable (mask exclude)) m r)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m r) : Frame (Region u) m r := by
  have live : inoNlink (mask exclude) u.val ≠ 0 := by
    rw [mask,linkAux exclude 256 u.val (Nat.le_refl _) u.isLt,ite_eq_right ne]
    decide
  intro p hp
  rcases hp with h|h|h
  · refine fr p ⟨u.val,u.isLt,.inr ⟨.inr live,.inl ?_⟩⟩
    rw [inodeAddr_toNat u.isLt]
    unfold Window at h ⊢
    omega
  · refine fr p ⟨u.val,u.isLt,.inr ⟨.inr live,.inr ?_⟩⟩
    rw [inodeAddr_toNat u.isLt]
    unfold Window at h ⊢
    omega
  exact pool p h

end Kernel.Proofs.Direct.ProcessFileBytes.Chdir
