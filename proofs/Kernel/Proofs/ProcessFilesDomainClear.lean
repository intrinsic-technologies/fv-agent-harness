import Kernel.Proofs.ProcessFilesDomainRelease
import Kernel.Proofs.ProcessFilesDomainInsert
import Kernel.Proofs.FamilyPathsRemovePut

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe.Linked (store_frame)
open SlotModel.FsRun.Paths.Remove (Change Untouched putRam detached)
open SlotModel.FsRun.Open.Rollback (unlinked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m n : Ram} {j : Nat} {bp : Addr}

theorem Domain.dropLink (old : Domain m) (lo : 4 ≤ j) (hi : j < 256)
    {s : Addr} (room : SlotModel.FsRun.Paths.Remove.Room s)
    (change : Change j s m n) (gone : inoId n j = 0 ∨ inoNlink n j = 0) :
    Domain n := by
  unfold SlotModel.FsRun.Paths.Remove.Room at room
  have other (k : Nat) (hk : k < 256) (ne : j ≠ k) : Fields m n k := by
    have := inodeAddr_bounds hk
    have := inodeAddr_apart hi hk ne
    refine Fields.of_slot hk (change.frame.mono ?_)
    intro p hp
    unfold Untouched Window
    unfold Window at hp
    omega
  have root : inoParent m 0 = inoParent n 0 :=
    other 0 (by decide) (by omega) 24 32 (by decide)
  have next : memLoad n 0x4292e0 64 = memLoad m 0x4292e0 64 := by
    apply change.frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p left right
    have := inodeAddr_bounds hi
    unfold Untouched Window
    simp only [BitVec.reduceToNat] at left right ⊢
    omega
  refine old.transport (root.symm.trans old.links.root) (by rw [next]; exact old.next) ?_
  intro u _ live linked
  refine OldLink.ofFields (other _ u.isLt ?_) live
  intro eq
  rw [eq] at gone
  rcases gone with empty | zero
  · exact live ((generation_read n u).trans empty)
  exact linked (UInt32.toBitVec_inj.mp ((nlink_read n u).trans zero))

theorem Domain.detach (old : Domain m) (lo : 4 ≤ j) (hi : j < 256) :
    Domain (detached m j) := by
  have room : SlotModel.FsRun.Paths.Remove.Room 0x123fef8 := ⟨by decide,by decide⟩
  have gone : inoNlink (detached m j) j = 0 := by
    unfold inoNlink detached
    rw [memStore_zero_split, BitVec.add_assoc]
    exact read_back _ _ _ (by decide) (by decide)
  exact old.dropLink lo hi room (Change.detach m lo hi room) (.inr gone)

theorem Domain.rmdir (lo : 4 ≤ j) (hi : j < 256) (old : Domain m)
    (e : Direct.FsRecovery.Inode.Effects FsRun.poolWords j (putRam m j) 0x123fef8 bp n)
    (eq : n = SlotModel.FsRecovery.Inode.output (putRam m j) 0x123fef8 bp j) : Domain n := by
  have stack : Domain (putRam m j) :=
    (old.detach lo hi).outside (store_frame _ 0x123fef8 0x2048e1#64 (by decide)) (.inr (by decide))
  exact stack.release hi ⟨by decide,by decide⟩ e eq

end Kernel.Proofs.Direct.ProcessFiles
