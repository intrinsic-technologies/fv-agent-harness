import Kernel.Proofs.ProcessFileRegularLiveReleaseInode

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open SlotModel.FsRecovery.Close
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {s bp bx : Addr} {words i : Nat}

theorem Parents.inodeEntry (old : Parents m) (hi : i < 256) (st : Room s 16) :
    Parents (SlotModel.FsRecovery.Close.inodeEntry m s i) :=
  saveParents (old.decrement hi) (st.inode (by decide)) 0x202274

theorem releasedParents {v o : BitVec 32} (old : Parents m)
    (h : Released m s bp v o words n) (room : Room s 16) : Parents n := by
  cases h with
  | pipe off which hp eq =>
    rw [eq]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact old.outside f (.inl (by omega))
  | inode _ hi ram effect =>
    exact inodePutParents (old.inodeEntry hi room) hi
      ((Room.next (n := 8) room).inode (by decide)) effect ram

theorem putParents {j : Fin 128} (old : Parents m)
    (h : PutEffect m s bp bx j words n) (room : Room s 40) : Parents n := by
  have dec : Parents (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact old.outside (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ _ ram =>
    rw [ram]
    exact dec
  | last _ mid rel ram =>
    rw [ram]
    have pushedRegs : Parents (pushed m s bp bx j) := by
      have := room.three (by decide)
      refine dec.outside (save3_frame room (by decide) _ _ _ _) (.inr ?_)
      unfold Room at room
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact (releasedParents pushedRegs rel room.after3).outside (untag_frame mid j) (.inl (by omega))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
