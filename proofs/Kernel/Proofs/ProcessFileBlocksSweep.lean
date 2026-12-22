import Kernel.Proofs.ProcessFileBlocksClear

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRecovery.Close
open FsRun (poolWords)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

variable {m n : Ram} {s bp bx r14 : Addr} {v o : BitVec 32} {i k : Nat}
  {q : Fin 16} {d : Fin 32} {j : Fin 128} {execOnly : Bool}

theorem CheckedBlocks.inodeEntry (old : CheckedBlocks m) (hi : i < 256) (st : Room s 16) :
    CheckedBlocks (SlotModel.FsRecovery.Close.inodeEntry m s i) := by
  have dec : CheckedBlocks (decInode m i) :=
    old.header hi (memLoad m (inodeRefs i) 32 - 1) (refsOffset hi) (by decide) (by decide)
  exact dec.saved (st.inode (by decide)) 0x202274

theorem CheckedBlocks.released (old : CheckedBlocks m)
    (h : Released m s bp v o poolWords n) (st : Room s 16) : CheckedBlocks n := by
  cases h with
  | pipe off which hp eq =>
    rw [eq]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact old.outside f (.inl (by omega))
  | inode _ hi mem effect =>
    exact (old.inodeEntry hi st).release hi ((Room.next (n := 8) st).inode (by decide)) effect mem

theorem CheckedBlocks.put (old : CheckedBlocks m)
    (h : PutEffect m s bp bx j poolWords n) (st : Room s 40) : CheckedBlocks n := by
  have dec : CheckedBlocks (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact old.outside (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ _ eq => rw [eq]; exact dec
  | last _ mid rel eq =>
    rw [eq]
    have saves : CheckedBlocks (pushed m s bp bx j) := by
      have := st.three (by decide)
      refine dec.outside (save3_frame st (by decide) _ _ _ _) (.inr ?_)
      unfold Room at st
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact (saves.released rel st.after3).outside (untag_frame mid j) (.inl (by omega))

theorem CheckedBlocks.descriptor (old : CheckedBlocks m) (q : Fin 16) (d : Fin 32) :
    CheckedBlocks (SlotModel.FsRecovery.Close.clear m q d) := by
  have := Direct.FsRecovery.descriptor_nat q d
  exact old.outside (clear_frame m q d) (.inl (by omega))

theorem CheckedBlocks.cell (old : CheckedBlocks m)
    (h : CellEffect m execOnly s bp q d poolWords n) (st : Room s 48) : CheckedBlocks n := by
  cases h with
  | kept => exact old
  | empty => exact old.descriptor q d
  | put _ _ effect =>
    have pushed := (old.descriptor q d).saved (st.inode (by decide)) (backPc execOnly)
    exact pushed.put effect (Room.next (n := 40) st)

theorem CheckedBlocks.sweep (old : CheckedBlocks m)
    (h : Sweep m execOnly s bp q poolWords k n) (st : Room s 48) : CheckedBlocks n := by
  induction h with
  | zero => exact old
  | step _ _ effect ih => exact ih.cell effect st

theorem CheckedBlocks.closeAll (old : CheckedBlocks m)
    (h : Result m execOnly s bp r14 bx q poolWords n) (st : Room s 72) : CheckedBlocks n :=
  (old.outside (save3_frame st (by decide) m bp r14 bx)
    (.inr (saved_three_high st))).sweep h.sweep st.loop

theorem CheckedBlocks.close {x y : View} {dest : Addr} (old : CheckedBlocks x.ram)
    (h : SlotModel.FsRecovery.SysClose.Exit x q s dest poolWords y) (st : Room s 56) :
    CheckedBlocks y.ram := by
  have effect := h.effect
  split at effect
  · refine CheckedBlocks.put ?_ effect.put (SlotModel.FsRecovery.SysClose.nested st)
    exact (old.descriptor q _).outside (SlotModel.FsRecovery.SysClose.pair_frame st _ _)
      (.inr (Nat.le_trans (by decide) (SlotModel.FsRecovery.SysClose.nested st).1))
  rw [effect]
  exact old

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
