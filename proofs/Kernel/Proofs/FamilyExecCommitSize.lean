import Kernel.Proofs.FsRecoveryCloseRuntime
import Kernel.Proofs.Readback

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Direct.FsRecovery (descriptor_nat)
open Kernel.Proofs.Direct.FsRecovery.Inode (saved saved_frame Stack Effects)
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {m n r : Ram} {words i : Nat} {s bp bx : Addr}

def SweepSizes (m n : Ram) : Prop :=
  ∀ k, k < 256 → inoSize m k = inoSize n k ∨ inoSize n k = 0

theorem SweepSizes.refl (m : Ram) : SweepSizes m m := fun _ _ => .inl rfl

theorem SweepSizes.trans (h : SweepSizes m n) (g : SweepSizes n r) : SweepSizes m r := by
  intro k hk
  rcases g k hk with eq | zero
  · rw [← eq]
    exact h k hk
  · exact .inr zero

theorem SweepSizes.off {a len : Nat} (h : RamWriteFrame m n [⟨a,len⟩])
    (sep : a + len ≤ 0x222ae0 ∨ 0x629300 ≤ a) : SweepSizes m n := by
  intro k hk
  have := inodeAddr_bounds hk
  have off : (inodeAddr k + 8).toNat = (inodeAddr k).toNat + 8 :=
    fieldAddr_toNat hk (c := 8) (by decide)
  left
  unfold inoSize
  refine (h.memLoad_eq ?_).symm
  simp only [outside_cons,outside_nil]
  omega

theorem sizes_saved (st : Stack s) (m : Ram) (bp : Addr) : SweepSizes m (saved m s bp) := by
  have := st.prev
  unfold Stack at st
  exact SweepSizes.off (saved_frame st m bp) (.inr (by omega))

theorem sizes_entry (hi : i < 256) (st : Room s 16) (m : Ram) :
    SweepSizes m (inodeEntry m s i) := by
  refine SweepSizes.trans ?_ (sizes_saved (st.inode (by decide)) (decInode m i) 0x202274)
  intro k hk
  have := refsOffset hi
  have := inodeAddr_toNat hi
  have := inodeAddr_toNat hk
  have off : (inodeAddr k + 8).toNat = (inodeAddr k).toNat + 8 :=
    fieldAddr_toNat hk (c := 8) (by decide)
  left
  unfold inoSize decInode
  refine (read_past _ _ _ _ _ ?_).symm
  unfold Separate
  omega

theorem clearSlot_size (m : Ram) (hi : i < 256) : inoSize (clearSlot m i) i = 0 := by
  have := inodeAddr_bounds hi
  have hsz : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have hmd : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
    fieldAddr_toNat hi (c := 16) (by decide)
  have hnm : (inodeAddr i + 40).toNat = (inodeAddr i).toNat + 40 :=
    fieldAddr_toNat hi (c := 40) (by decide)
  unfold inoSize clearSlot
  rw [read_past _ _ _ _ _ (by unfold Separate; omega),
      read_past _ _ _ _ _ (by unfold Separate; omega),
      read_past _ _ _ _ _ (by unfold Separate; omega)]
  exact word64_at _ _ _

theorem sizes_output (e : Effects words i m s bp n) (eq : n = Inode.output m s bp i)
    (hi : i < 256) (st : Stack s) : SweepSizes m n := by
  refine (sizes_saved st m bp).trans ?_
  intro k hk
  by_cases same : k = i
  · subst k
    rw [eq]
    simp only [Inode.output]
    split
    · exact .inr (clearSlot_size _ hi)
    · exact .inl rfl
  have := inodeAddr_apart hk hi same
  have := inodeAddr_bounds hk
  have off : (inodeAddr k + 8).toNat = (inodeAddr k).toNat + 8 :=
    fieldAddr_toNat hk (c := 8) (by decide)
  left
  unfold inoSize
  refine (e.writes.memLoad_eq ?_).symm
  simp only [outside_cons,outside_nil,blkBitmapRegion]
  omega

variable {v o : BitVec 32} {j : Fin 128}

theorem Released.sizes (h : Released m s bp v o words n) (st : Room s 16) : SweepSizes m n := by
  cases h with
  | pipe off which hp eq =>
    rw [eq]
    have f := pipe_frame m hp (off := off) (by rcases which with h | h <;> omega)
    unfold pipeWrites at f
    exact SweepSizes.off f (.inl (by omega))
  | inode _ hi eq e =>
    exact (sizes_entry hi st m).trans
      (sizes_output e eq hi ((Room.next (n := 8) st).inode (by decide)))

theorem PutEffect.sizes (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    SweepSizes m n := by
  have d : SweepSizes m (decremented m j) := by
    have := fileField_toNat (i := j.val) (off := 0) (by omega)
    exact SweepSizes.off (dec_frame m j) (.inl (by omega))
  cases h with
  | shared _ _ eq => rw [eq]; exact d
  | last _ mid rel eq =>
    rw [eq]
    have saves : SweepSizes (decremented m j) (pushed m s bp bx j) := by
      have := st.three (by decide)
      apply SweepSizes.off (save3_frame st (by decide) _ _ _ _)
      unfold Room at st
      omega
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact ((d.trans saves).trans (rel.sizes st.after3)).trans
      (SweepSizes.off (untag_frame mid j) (.inl (by omega)))

variable {execOnly : Bool} {q : Fin 16} {d : Fin 32} {k : Nat} {r14 : Addr}

theorem clear_sizes (m : Ram) (q : Fin 16) (d : Fin 32) : SweepSizes m (clear m q d) := by
  have := descriptor_nat q d
  exact SweepSizes.off (clear_frame m q d) (.inl (by omega))

theorem CellEffect.sizes (h : CellEffect m execOnly s bp q d words n) (st : Room s 48) :
    SweepSizes m n := by
  cases h with
  | kept _ => exact .refl _
  | empty _ _ => exact clear_sizes m q d
  | put _ _ effect =>
    exact ((clear_sizes m q d).trans (sizes_saved (st.inode (by decide)) _ _)).trans
      (effect.sizes (Room.next (n := 40) st))

theorem Sweep.sizes (h : Sweep m execOnly s bp q words k n) (st : Room s 48) :
    SweepSizes m n := by
  induction h with
  | zero => exact .refl _
  | step _ _ effect ih => exact ih.trans (effect.sizes st)

theorem Result.sizes (h : Result m execOnly s bp r14 bx q words n) (st : Room s 72) :
    SweepSizes m n :=
  (SweepSizes.off (save3_frame st (by decide) m bp r14 bx) (.inr (saved_three_high st))).trans
    (h.sweep.sizes st.loop)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
