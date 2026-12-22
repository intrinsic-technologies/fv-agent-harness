import Kernel.Proofs.ProcessFilePoolHeaders
import Kernel.Proofs.FsRecoveryPutFiles

namespace Kernel.Proofs.Direct.ProcessFilePool.ReleaseStep

open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open SlotModel.FsRecovery.Close (decremented untag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {j : Fin 128}

theorem fileStore (m : Ram) (j : Fin 128) (off : Nat) (small : off ≤ 8) (v : BitVec 32) :
    Indices m (memStore m (fileField j off) v) := by
  have := fileField_toNat (i := j.val) (off := off) (by omega)
  apply Slots.indices
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Slots Window at hp
  omega

private theorem apart (m : Ram) (j k : Fin 128) (off field : Nat)
    (low : off ≤ 8) (high : field ≤ 8) (different : j ≠ k ∨ off + 4 ≤ field ∨ field + 4 ≤ off)
    (v : BitVec 32) :
    memLoad (memStore m (fileField j off) v) (fileField k field) 32 =
      memLoad m (fileField k field) 32 := by
  have := fileField_toNat (i := j.val) (off := off) (by omega)
  have := fileField_toNat (i := k.val) (off := field) (by omega)
  have dist : j.val ≠ k.val ∨ off + 4 ≤ field ∨ field + 4 ≤ off :=
    different.imp_left fun ne eq => ne (Fin.ext eq)
  exact load_apart _ (by omega) (by omega) (by omega)

theorem reference (live : (openFile m j).refs ≠ 0) (v : BitVec 32) :
    ReleaseStep m (memStore m (fileField j 0) v) := by
  refine ⟨fileStore m j 0 (by decide) v,?_⟩
  intro k busy
  have tag := apart m j k 0 4 (by decide) (by decide) (.inr (.inl (by decide))) v
  have obj := apart m j k 0 8 (by decide) (by decide) (.inr (.inl (by decide))) v
  refine ⟨?_,?_⟩
  · by_cases eq : j = k
    · exact eq ▸ live
    rw [openFile_eq,apart m j k 0 0 (by decide) (by decide) (.inl eq) v] at busy
    exact busy
  rw [openFile_eq,openFile_eq,tag,obj]
  exact ⟨rfl,rfl⟩

theorem clearKind (empty : (openFile m j).refs = 0) : ReleaseStep m (untag m j) := by
  unfold untag
  refine ⟨fileStore m j 4 (by decide) 0#32,?_⟩
  intro k busy
  have count := apart m j k 4 0 (by decide) (by decide) (.inr (.inr (by decide))) 0#32
  have live : (openFile m k).refs ≠ 0 := by
    rw [openFile_eq,count] at busy
    exact busy
  have other : j ≠ k := fun eq => live (eq ▸ empty)
  have tag := apart m j k 4 4 (by decide) (by decide) (.inl other) 0#32
  have obj := apart m j k 4 8 (by decide) (by decide) (.inl other) 0#32
  refine ⟨live,?_⟩
  rw [openFile_eq,openFile_eq,tag,obj]
  exact ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.ProcessFilePool.ReleaseStep
