import Kernel.Proofs.ProcessFilesRenameFields

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessFiles (generation_read nlink_read)
open Paths.Remove (Change Untouched)
open Paths.Remove (detached)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {m n : Ram} {o t d : Nat}

private theorem changeCounter (ch : Change o 0x123fed8 m n) (ho : o < 256) :
    memLoad n 0x4292e0 64 = memLoad m 0x4292e0 64 := by
  have bound := inodeAddr_bounds ho
  apply ch.frame.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  unfold Untouched Window
  simp only [BitVec.reduceToNat] at lo hi ⊢
  omega

theorem Released.counter (h : Released m t n) :
    memLoad n 0x4292e0 64 = memLoad m 0x4292e0 64 := by
  obtain ⟨_,ht,r,fr,ch,_⟩ := h
  refine (changeCounter ch ht).trans ?_
  rcases fr with rfl | rfl
  · rfl
  apply (callFrame m).load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  unfold Window
  omega

theorem Released.gone (h : Released m t n) (live : inoId n t ≠ 0) :
    inoNlink n t = 0 := by
  obtain ⟨a,_,survive⟩ := h.survive
  rw [← (survive t h.2.1 (.inr live)).links]
  unfold inoNlink detached
  rw [memStore_zero_split, BitVec.add_assoc]
  exact read_back _ _ _ (by decide) (by decide)

theorem Edited.target (edit : Edited m o t d n) (lo : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (ne : t ≠ o) :
    4 ≤ t ∧ memLoad n 0x4292e0 64 = memLoad m 0x4292e0 64 ∧
      ∀ v : Inode, generation n v ≠ 0 → ramReadU32 n (inode v + 28) ≠ 0 → t ≠ v.val := by
  obtain ⟨a,prep,stores⟩ := edit
  have par : Change o 0x123fed8 a (parentRam a o d) :=
    parentChange lo ho ⟨by decide,by decide⟩ (BitVec.ofNat 32 d) (by simp; omega)
  have ch := par.trans (stores.change lo ho)
  rcases prep with ⟨miss,rfl⟩ | h
  · refine ⟨by omega, changeCounter ch ho,?_⟩
    intro v _ _
    omega
  refine ⟨h.1,(changeCounter ch ho).trans h.counter,?_⟩
  intro v live linked eq
  subst t
  have f := changeOther ch ho v.isLt (Ne.symm ne)
  rw [generation_read,← f.id] at live
  have zero : inoNlink n v.val = 0 := f.links.symm.trans (h.gone live)
  exact linked (UInt32.toBitVec_inj.mp ((nlink_read n v).trans zero))

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
