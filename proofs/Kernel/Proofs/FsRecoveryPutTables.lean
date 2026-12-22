import Kernel.Proofs.FsRecoveryPutFiles
import Kernel.Proofs.KernelTables.RuntimeFdForkTables

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 8192

variable {m n : Ram} {words nk : Nat} {s bp bx ksz : Addr} {j : Fin 128}

theorem dec_tables (live : (openFile m j).refs ≠ 0) : PreservesTables m (decremented m j) :=
  refs_store m j _ (fun _ => live)

theorem pushed_tables (live : (openFile m j).refs ≠ 0) (st : Room s 40) (bp bx : Addr) :
    PreservesTables m (pushed m s bp bx j) := by
  have := st.three (by decide)
  apply PreservesTables.trans (dec_tables live)
  apply tables_high (save3_frame st (by decide) _ _ _ _)
  unfold Room at st
  simp
  omega

theorem last_free (st : Room s 40) (one : refs m j = 1) (rel : LastEffect m s bp bx j words n) :
    (openFile n j).refs = 0 := by
  change (memLoad n (fileField j 0) 32).toNat = 0
  rw [last_count st rel,one]
  rfl

theorem PutEffect.tables (h : PutEffect m s bp bx j words n) (st : Room s 40) :
    PreservesTables m n := by
  have live := h.live
  cases h with
  | shared _ _ eq => rw [eq]; exact dec_tables live
  | last one mid rel eq =>
    rw [eq]
    exact PreservesTables.trans (pushed_tables live st bp bx)
      (PreservesTables.trans (rel.tables st.after3) (kind_store mid j (last_free st one rel)))

theorem PutEffect.inv (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (inv : RamfsInv words m) : RamfsInv words n := by
  cases h with
  | shared _ _ eq => rw [eq]; exact dec_inv inv j
  | last _ mid rel eq =>
    rw [eq]
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact (rel.inv (pushed_inv st inv bp bx j)).frame_off (untag_frame mid j) (by simp; omega)

theorem key_excluded (m : Ram) :
    ExcludesAt 2 m ↔ ∀ k, k < 128 → ¬ (ofKind m k = 1 ∧ ofObj m k = 2) := by
  have kind (k : Fin 128) : (openFile m k).kind = (ofKind m k).toNat := by
    rw [openFile_eq]
    change (memLoad m (fileField k 4) 32).toNat = _
    rw [fileField,ForkTables.file_field_addr]
    rfl
  have object (k : Fin 128) : (openFile m k).obj = (ofObj m k).toNat := by
    rw [openFile_eq]
    change (memLoad m (fileField k 8) 32).toNat = _
    rw [fileField,ForkTables.file_field_addr]
    rfl
  constructor
  · rintro h k hk ⟨a,b⟩
    apply h ⟨k,hk⟩
    · rw [kind]
      exact congrArg BitVec.toNat a
    · rw [object]
      exact congrArg BitVec.toNat b
  · intro h k a b
    rw [kind] at a
    rw [object] at b
    exact h k k.isLt ⟨BitVec.eq_of_toNat_eq a,BitVec.eq_of_toNat_eq b⟩

theorem secret_transport (sec : SecretInv nk ksz m) (tables : PreservesTables m n)
    (agree : AgreeOn ramfsInvSupport m n) : SecretInv nk ksz n := by
  have h : MetaAgree m n := .of_agreeOn agree (by simp [ramfsInvSupport])
  have hb (b : Nat) (lt : b < nk) : bitmapWord m (b/64) = bitmapWord n (b/64) := by
    have bound := bitmapAddr_bounds (show b/64 < 0x40000 by have := sec.key_blocks; omega)
    exact agreeOn_load agree (r := blkBitmapRegion) (by simp [ramfsInvSupport]) bound.1 bound.2
  exact {
    key_blocks := sec.key_blocks
    root_uid := by rw [← h.uid (by decide)]; exact sec.root_uid
    root_mode := by rw [← h.mode (by decide)]; exact sec.root_mode
    dir_id := by rw [← h.id (by decide)]; exact sec.dir_id
    dir_uid := by rw [← h.uid (by decide)]; exact sec.dir_uid
    dir_mode := by rw [← h.mode (by decide)]; exact sec.dir_mode
    dir_parent := by rw [← h.parent (by decide)]; exact sec.dir_parent
    dir_nlink := by rw [← h.nlink (by decide)]; exact sec.dir_nlink
    dir_name := (h.ino 1 (by decide) 40 56 (by decide)).symm.trans sec.dir_name
    key_id := by rw [← h.id (by decide)]; exact sec.key_id
    key_uid := by rw [← h.uid (by decide)]; exact sec.key_uid
    key_mode := by rw [← h.mode (by decide)]; exact sec.key_mode
    key_parent := by rw [← h.parent (by decide)]; exact sec.key_parent
    key_nlink := by rw [← h.nlink (by decide)]; exact sec.key_nlink
    key_size := by rw [← h.size (by decide)]; exact sec.key_size
    key_name := (h.ino 2 (by decide) 40 80 (by decide)).symm.trans sec.key_name
    key_blk j hj := by rw [← h.blk 2 j (by decide) hj]; exact sec.key_blk j hj
    key_used b lt := by unfold BlkUsed; rw [← hb b lt]; exact sec.key_used b lt
    excl i j hi ne hj := by rw [← h.blk i j hi hj]; exact sec.excl i j hi ne hj
    no_fd := (key_excluded n).mp (tables.2 2 (.inl rfl) ((key_excluded m).mpr sec.no_fd)) }

theorem secret_off {ws : List Prelude.MemoryRegion} (sec : SecretInv nk ksz m)
    (tables : PreservesTables m n) (f : RamWriteFrame m n ws)
    (off : ∀ w ∈ ws, w.start + w.size ≤ 0x222ae0 ∨ 0x629300 ≤ w.start) :
    SecretInv nk ksz n :=
  secret_transport sec tables (.of_frame f (readsOutside_of_forall fun _ hr => ramfs_free_of_off off hr))

theorem PutEffect.secret (h : PutEffect m s bp bx j words n) (st : Room s 40)
    (sec : SecretInv nk ksz m) : SecretInv nk ksz n := by
  have live := h.live
  have := fileField_toNat (i := j.val) (off := 0) (by omega)
  have dec := secret_off sec (dec_tables live) (dec_frame m j) (by simp; omega)
  cases h with
  | shared _ _ eq => rw [eq]; exact dec
  | last one mid rel eq =>
    have slots := st.three (by decide)
    have push : SecretInv nk ksz (pushed m s bp bx j) := by
      apply dec.frame_high (save3_frame st (by decide) _ _ _ _)
      unfold Room at st
      simp
      omega
    rw [eq]
    have := fileField_toNat (i := j.val) (off := 4) (by omega)
    exact secret_off (rel.secret st.after3 push) (kind_store mid j (last_free st one rel))
      (untag_frame mid j) (by simp; omega)

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
