import Kernel.Proofs.ProcessFileRegularLiveFrameStores
import Kernel.Proofs.ProcessFileRegularCountMode

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open Direct.FsRecovery.Inode (Stack saved saved_frame header_frame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {i : Nat} {s : Addr}

theorem Parents.clearAt (old : Parents m) (u : Inode)
    (unlinked : inoNlink m u.val = 0) (cleared : ¬ DirTag n u)
    (other : ∀ v : Inode, v ≠ u → Fields m n v.val) : Parents n := by
  have rest (v : Inode) (h : DirTag n v) : Fields m n v.val :=
    other v (fun eq => cleared (eq ▸ h))
  refine old.retain ?_ ?_ (fun v h => (rest v h).id)
    (fun v h => rest v h 24 32 (by decide)) (fun v h => (rest v h).links)
  · intro v h
    have eq : inoMode m v.val = inoMode n v.val := rest v h 16 32 (by decide)
    unfold DirTag
    rw [eq]
    exact h
  intro v h positive
  have ne : v ≠ u := by
    intro eq
    subst v
    exact positive unlinked
  have eq : inoMode m v.val = inoMode n v.val := other v ne 16 32 (by decide)
  unfold DirTag
  rw [← eq]
  exact h

theorem clearedTag (m : Ram) (hi : i < 256) : ¬ DirTag (clearSlot m i) ⟨i,hi⟩ := by
  intro tag
  change inoMode (clearSlot m i) i &&& 0xf000 = 0x4000 at tag
  rw [clearType m hi] at tag
  exact (by decide : (0 : BitVec 32) ≠ 0x4000) tag

theorem saveParents (old : Parents m) (st : Stack s) (dest : Addr) :
    Parents (saved m s dest) := by
  have := st.prev
  unfold Stack at st
  exact old.outside (saved_frame st m dest) (.inr (by omega))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
