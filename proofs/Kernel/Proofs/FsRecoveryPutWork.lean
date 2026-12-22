import Kernel.Proofs.FsRecoveryPutFiles

namespace Kernel.Proofs.Direct
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

variable {m n r : Ram} {words i : Nat} {s bp bx : Addr}

namespace SlotModel.FsRecovery.Close

structure WorkFrame (m n : Ram) : Prop where
  index : Frame (Window 0x4292f0 4) m n
  work : inoNlink m 3 ≠ 0 → Frame (Window 0x228c18 32) m n

theorem WorkFrame.refl (m : Ram) : WorkFrame m m := ⟨.refl _, fun _ => .refl _⟩

theorem WorkFrame.link (h : WorkFrame m n) (links : inoNlink m 3 ≠ 0) :
    inoNlink n 3 ≠ 0 := by
  have same : inoNlink n 3 = inoNlink m 3 := by
    unfold inoNlink
    apply (h.work links).load
    refine ⟨by decide, by decide, fun p lo hi => ?_⟩
    change 0x228c34 ≤ p.toNat at lo
    change p.toNat < 0x228c34 + 4 at hi
    unfold Window
    omega
  rw [same]
  exact links

theorem WorkFrame.trans (h : WorkFrame m n) (g : WorkFrame n r) : WorkFrame m r :=
  ⟨h.index.trans g.index, fun links => (h.work links).trans (g.work (h.link links))⟩

theorem WorkFrame.off {a len : Nat} (h : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x629300 ≤ a) : WorkFrame m n := by
  constructor
  · intro p hp
    apply h.outside
    simp only [outside_cons,outside_nil]
    unfold Window at hp
    omega
  · intro _ p hp
    apply h.outside
    simp only [outside_cons,outside_nil]
    unfold Window at hp
    omega

theorem work_saved (st : Direct.FsRecovery.Inode.Stack s) (m : Ram) (bp : Addr) :
    WorkFrame m (Direct.FsRecovery.Inode.saved m s bp) := by
  have := st.prev
  unfold Direct.FsRecovery.Inode.Stack at st
  exact WorkFrame.off (Direct.FsRecovery.Inode.saved_frame st m bp) (.inr (by omega))

end SlotModel.FsRecovery.Close

namespace FsRecovery.Inode
open SlotModel.FsRecovery.Close (WorkFrame work_saved)

theorem Effects.workFrame (e : Effects words i m s bp n) (hi : i < 256) (st : Stack s) :
    WorkFrame m n := by
  have b := inodeAddr_bounds hi
  have loc := inodeAddr_toNat hi
  have savedWork := work_saved st m bp
  constructor
  · apply savedWork.index.trans
    intro a ha
    apply e.writes.outside
    simp only [outside_cons,outside_nil,blkBitmapRegion]
    unfold Window at ha
    omega
  · intro links
    by_cases eq : i = 3
    · subst i
      rw [e.linked hi st links]
      exact savedWork.work links
    apply (savedWork.work links).trans
    intro a ha
    apply e.writes.outside
    simp only [outside_cons,outside_nil,blkBitmapRegion]
    unfold Window at ha
    omega

end FsRecovery.Inode

namespace SlotModel.FsRecovery.Close
variable {v o : BitVec 32} {j : Fin 128}

theorem inodeEntry_work (hi : i < 256) (st : Room s 16) (m : Ram) :
    WorkFrame m (inodeEntry m s i) := by
  have := refsOffset hi
  have := inodeAddr_toNat hi
  have f : RamWriteFrame m (decInode m i) [⟨(inodeRefs i).toNat,4⟩] :=
    store_frame _ _ _ (by omega)
  refine WorkFrame.trans ?_ (work_saved (st.inode (by decide)) (decInode m i) 0x202274)
  constructor
  · intro a ha
    apply f.outside
    simp only [outside_cons,outside_nil]
    unfold Window at ha
    omega
  · intro _ a ha
    apply f.outside
    simp only [outside_cons,outside_nil]
    unfold Window at ha
    omega

theorem Released.workFrame (h : Released m s bp v o words n) (st : Room s 16) :
    WorkFrame m n := by
  cases h with
  | pipe off which hp eq =>
    rw [eq]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact WorkFrame.off f (.inl (by omega))
  | inode _ hi _ e =>
    exact (inodeEntry_work hi st m).trans
      (e.workFrame hi ((Room.next (n := 8) st).inode (by decide)))

theorem PutEffect.workFrame (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    WorkFrame m n := by
  have d : WorkFrame m (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact WorkFrame.off (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ _ eq => rw [eq]; exact d
  | last _ mid rel eq =>
    rw [eq]
    have saves : WorkFrame (decremented m j) (pushed m s bp bx j) := by
      have := st.three (by decide)
      apply WorkFrame.off (save3_frame st (by decide) _ _ _ _)
      unfold Room at st
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact ((d.trans saves).trans (rel.workFrame st.after3)).trans
      (WorkFrame.off (untag_frame mid j) (.inl (by omega)))

theorem PutEffect.index (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    Frame (Window 0x4292f0 4) m n := (h.workFrame st).index

theorem PutEffect.work (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (linked : inoNlink m 3 ≠ 0) : Frame (Window 0x228c18 32) m n :=
  (h.workFrame st).work linked

end SlotModel.FsRecovery.Close
end Kernel.Proofs.Direct
