import Kernel.Proofs.ProcessFilesDomainStores
import Kernel.Proofs.ProcessFilesRelease

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.FsRecovery.Close
open Direct.FsRecovery.Inode (Stack saved_frame Effects Ready)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {m n : Ram} {s bp bx : Addr} {v o : BitVec 32} {words i : Nat} {j : Fin 128}

theorem Domain.saved (old : Domain m) (st : Stack s) (bp : Addr) :
    Domain (Direct.FsRecovery.Inode.saved m s bp) := by
  have := st.prev
  unfold Stack at st
  exact old.outside (saved_frame st m bp) (.inr (by omega))

theorem Domain.release (old : Domain m) (hi : i < 256) (st : Stack s)
    (e : Effects words i m s bp n) (mem : n = SlotModel.FsRecovery.Inode.output m s bp i) :
    Domain n := by
  by_cases ready : Ready (Direct.FsRecovery.Inode.saved m s bp) i
  case neg =>
    rw [e.intact ready]
    exact old.saved st bp
  have keep := Survive.release e hi st mem
  have writes := (saved_frame st m bp).trans_append e.writes
  have room := st.prev
  have bounds := inodeAddr_bounds hi
  unfold Stack at st
  have root : Fields m n 0 := by
    apply Fields.of_slot (i := 0) (by decide)
    intro p hp
    have := inodeAddr_bounds (i := 0) (by decide)
    have := inodeAddr_apart hi (i' := 0) (by decide) ready.1
    unfold Window at hp
    apply writes.outside
    simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
    omega
  have counter : Frame (Window 0x4292e0 8) m n := by
    intro p hp
    unfold Window at hp
    apply writes.outside
    simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
    omega
  refine old.keep (root 24 32 (by decide)) ?_ ?_
  · exact counter.load (a := 0x4292e0) (n := 64) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  intro u live
  rw [generation_read] at live
  exact keep u.val u.isLt (.inr live)

theorem Domain.inodeEntry (old : Domain m) (hi : i < 256) (st : Room s 16) :
    Domain (SlotModel.FsRecovery.Close.inodeEntry m s i) := by
  have dec : Domain (decInode m i) :=
    old.store hi (memLoad m (inodeRefs i) 32 - 1) (refsOffset hi) (by decide)
      (.inr (.inl (by decide)))
  exact dec.saved (st.inode (by decide)) 0x202274

theorem Domain.released (old : Domain m) (h : Released m s bp v o words n) (st : Room s 16) :
    Domain n := by
  cases h with
  | pipe off which hp eq =>
    rw [eq]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact old.outside f (.inl (by omega))
  | inode _ hi mem e =>
    exact (old.inodeEntry hi st).release hi ((Room.next (n := 8) st).inode (by decide)) e mem

theorem Domain.put (old : Domain m) (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    Domain n := by
  have dec : Domain (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact old.outside (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ _ eq => rw [eq]; exact dec
  | last _ mid rel eq =>
    rw [eq]
    have savedRegs : Domain (pushed m s bp bx j) := by
      have := st.three (by decide)
      refine dec.outside (save3_frame st (by decide) _ _ _ _) (.inr ?_)
      unfold Room at st
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact (savedRegs.released rel st.after3).outside (untag_frame mid j) (.inl (by omega))

end Kernel.Proofs.Direct.ProcessFiles
