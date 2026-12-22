import Kernel.Proofs.ProcessFilesSurvive
import Kernel.Proofs.FsRecoveryPutWork
import Kernel.Proofs.FsRecoverySysClosePost

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open SlotModel.FsRecovery.Close
open Direct.FsRecovery.Inode (Stack saved saved_frame Effects)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {m n r : Ram} {words i : Nat} {s bp bx : Addr}

theorem Fields.of_slot (hi : i < 256)
    (f : Frame (Window (inodeAddr i).toNat 8296) m n) : Fields m n i := by
  have b := inodeAddr_bounds hi
  have inside : Inside (Window (inodeAddr i).toNat 8296) (inodeAddr i) 8296 :=
    ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  exact fun c bits bound => (f.load (inside.sub c (bits/8) (by omega))).symm

theorem Survive.of_frame (f : Frame (Window 0x222ae0 0x206800) m n) : Survive m n := by
  intro i hi _
  have b := inodeAddr_bounds hi
  refine Fields.of_slot hi (f.mono ?_)
  intro p hp
  unfold Window at hp ⊢
  omega

theorem Survive.off {a len : Nat} (h : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x4292e0 ≤ a) : Survive m n := by
  apply Survive.of_frame
  intro p hp
  apply h.outside
  simp only [outside_cons,outside_nil]
  unfold Window at hp
  omega

theorem Survive.saved (st : Stack s) (m : Ram) (bp : Addr) :
    Survive m (Direct.FsRecovery.Inode.saved m s bp) := by
  have := st.prev
  unfold Stack at st
  exact Survive.off (saved_frame st m bp) (.inr (by omega))

theorem clearGeneration (hi : i < 256) (m : Ram) : inoId (clearSlot m i) i = 0 := by
  have := inodeAddr_bounds hi
  have md : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 := fieldAddr_toNat hi (c := 16) (by decide)
  have nm : (inodeAddr i + 40).toNat = (inodeAddr i).toNat + 40 := fieldAddr_toNat hi (c := 40) (by decide)
  unfold inoId clearSlot
  rw [read_past _ _ _ _ _ (by unfold Separate; omega),
    read_past _ _ _ _ _ (by unfold Separate; omega),read_back _ _ _ (by decide) (by decide)]

theorem Survive.release (e : Effects words i m s bp n) (hi : i < 256) (st : Stack s)
    (mem : n = SlotModel.FsRecovery.Inode.output m s bp i) : Survive m n := by
  intro j hj used
  have first := Survive.saved st m bp
  by_cases eq : i = j
  · subst j
    have ram : n = Direct.FsRecovery.Inode.saved m s bp := by
      rcases used with link | live
      · exact e.linked hi st link
      simp only [SlotModel.FsRecovery.Inode.output] at mem
      split at mem
      · exact (live (by rw [mem]; exact clearGeneration hi _)).elim
      exact mem
    rw [ram] at used ⊢
    exact first i hi used
  refine Fields.of_slot hj ?_
  intro a ha
  have b := inodeAddr_bounds hj
  have loc := inodeAddr_apart hi hj eq
  have prev := st.prev
  unfold Stack at st
  unfold Window at ha
  apply ((saved_frame st m bp).trans_append e.writes).outside
  simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
  omega

theorem Survive.inodeEntry (hi : i < 256) (st : Room s 16) (m : Ram) :
    Survive m (SlotModel.FsRecovery.Close.inodeEntry m s i) := by
  refine Survive.trans ?_ (Survive.saved (st.inode (by decide)) (decInode m i) 0x202274)
  intro j hj _ c bits range
  have := inodeAddr_bounds hi
  have := inodeAddr_bounds hj
  have := refsOffset hi
  have field := fieldAddr_toNat hj (c := c) (by omega)
  exact (load_store_apart m (memLoad m (inodeRefs i) 32 - 1) (by omega)
    (apart_ino hi hj (refsOffset hi) field (by decide) (l := bits / 8) (by omega) (by omega))
    (by omega) (Nat.le_refl _)).symm

variable {v o : BitVec 32} {j : Fin 128}
theorem Survive.released (h : Released m s bp v o words n) (st : Room s 16) :
    Survive m n := by
  cases h with
  | pipe off which hp eq =>
    rw [eq]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact Survive.off f (.inl (by omega))
  | inode _ hi mem e =>
    exact (Survive.inodeEntry hi st m).trans
      (Survive.release e hi ((Room.next (n := 8) st).inode (by decide)) mem)

theorem Survive.put (h : PutEffect m s bp bx j words n) (st : Room s 40) : Survive m n := by
  have d : Survive m (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact Survive.off (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ _ eq => rw [eq]; exact d
  | last _ mid rel eq =>
    rw [eq]
    have saves : Survive (decremented m j) (pushed m s bp bx j) := by
      have := st.three (by decide)
      apply Survive.off (save3_frame st (by decide) _ _ _ _)
      unfold Room at st
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact ((d.trans saves).trans (Survive.released rel st.after3)).trans
      (Survive.off (untag_frame mid j) (.inl (by omega)))

theorem Survive.clear (m : Ram) (p : Fin 16) (d : Fin 32) :
    Survive m (SlotModel.FsRecovery.Close.clear m p d) := by
  apply Survive.of_frame
  refine (clear_table m p d).mono ?_
  intro a ha
  unfold Window at ha
  exact .inr (by omega)

theorem Survive.close {p : Fin 16} {x y : View} {dest : Addr}
    (h : SlotModel.FsRecovery.SysClose.Exit x p s dest words y) (st : Room s 56) :
    Survive x.ram y.ram := by
  have effect := h.effect
  split at effect
  · apply Survive.trans _ (Survive.put effect.put (SlotModel.FsRecovery.SysClose.nested st))
    apply (Survive.clear _ _ _).trans
    apply Survive.of_frame
    exact (SlotModel.FsRecovery.SysClose.pair_low st _ _).mono fun _ hp => by
      unfold Window at hp; omega
  rw [effect]
  exact Survive.of_frame (.refl _)

end Kernel.Proofs.Direct.ProcessFiles
