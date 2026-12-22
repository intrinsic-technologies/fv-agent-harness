import Kernel.Proofs.ProcessFileRegularLiveFrameRam
import Kernel.Proofs.ProcessFilesOpenEffectAllocation

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.SysOpen (openModeW)
open OpenResult (Header Rest Allocated)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {u : Inode}

theorem parentsHeaders (old : Parents m) (h : ∀ i, i < 256 → Header m n i) :
    Parents n := by
  refine old.same ?_ (fun v _ => (h v.val v.isLt).id)
    (fun v _ => h v.val v.isLt 24 32 (by decide))
    (fun v _ => h v.val v.isLt 28 32 (by decide))
  intro v
  have mode : inoMode m v.val = inoMode n v.val := h v.val v.isLt 16 32 (by decide)
  unfold DirTag
  rw [mode]

theorem parentsNonDirectory (old : Parents m) (before : ¬ DirTag m u) (after : ¬ DirTag n u)
    (rest : Rest m n u.val) : Parents n := by
  have other (v : Inode) (ne : u ≠ v) : Header m n v.val :=
    Header.ofFields (rest _ v.isLt (fun eq => ne (Fin.ext eq)))
  have keep (v : Inode) (tag : DirTag m v) : Header m n v.val :=
    other v (fun eq => before (eq.symm ▸ tag))
  refine old.same ?_ (fun v tag => (keep v tag).id)
    (fun v tag => keep v tag 24 32 (by decide))
    (fun v tag => keep v tag 28 32 (by decide))
  intro v
  by_cases eq : u = v
  · subst v
    exact iff_of_false before after
  have mode : inoMode m v.val = inoMode n v.val := other v eq 16 32 (by decide)
  unfold DirTag
  rw [mode]

theorem allocatedNotDir {p : Fin 16} {z y a : View} (h : Allocated p z y a u) :
    ¬ DirTag a.ram u := by
  unfold DirTag
  rw [h.mode]
  unfold openModeW
  bv_kernel

theorem parentsAllocated {p : Fin 16} {z y a : View} (old : Parents y.ram)
    (h : Allocated p z y a u) : Parents a.ram :=
  parentsNonDirectory old (fun tag => old.active u tag h.free) (allocatedNotDir h) h.other

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
