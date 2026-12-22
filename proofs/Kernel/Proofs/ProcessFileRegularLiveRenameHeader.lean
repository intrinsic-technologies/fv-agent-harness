import Kernel.Proofs.ProcessFileRegularParentSpec
import Kernel.Proofs.ProcessFilesRenameTarget

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.RenameHeader
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open ProcessView.Files (Inode)
open SlotModel.FsRun.Rename (parentRam)
open SlotModel.FsRun.Rename.Trace (NameStores)
open SlotModel.FsRun.Paths (nameOutside)
open SlotModel.FsRun.Paths.Remove (detached)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure Written (m n : Ram) (t : Inode) (len : Nat) : Prop where
  ids : ∀ u : Inode, inoId n u.val = inoId m u.val
  tags : ∀ u : Inode, DirTag n u ↔ DirTag m u
  up : ∀ u : Inode, u ≠ t → inoParent n u.val = inoParent m u.val
  links : ∀ u : Inode, u ≠ t ∨ len ≤ 4 → inoNlink n u.val = inoNlink m u.val

theorem written (m : Ram) (t : Inode) {bits : Nat} (v : BitVec bits) (fit : bits / 8 ≤ 8) :
    Written m (memStore m (inodeAddr t.val + 24) v) t (bits / 8) := by
  have off := fieldAddr_toNat t.isLt (c := 24) (by decide)
  have low := inodeAddr_bounds t.isLt
  have keep (u : Inode) (c width : Nat) (inside : c + width/8 ≤ 32)
      (miss : u ≠ t ∨ 24 + bits/8 ≤ c ∨ c + width/8 ≤ 24) :
      memLoad (memStore m (inodeAddr t.val + BitVec.ofNat 64 24) v)
        (inodeAddr u.val + BitVec.ofNat 64 c) width =
      memLoad m (inodeAddr u.val + BitVec.ofNat 64 c) width := by
    have bound := inodeAddr_bounds u.isLt
    have pos := fieldAddr_toNat u.isLt (c := c) (by omega)
    have dis : t.val ≠ u.val ∨ 24 + bits/8 ≤ c ∨ c + width/8 ≤ 24 :=
      miss.imp_left fun ne eq => ne (Fin.ext eq.symm)
    exact load_store_apart m v (by omega)
      (apart_ino t.isLt u.isLt off pos (by omega) (by omega) dis) (by omega) (Nat.le_refl _)
  refine ⟨?_,?_,fun u h => keep u 24 32 (by decide) (.inl h),?_⟩
  · intro u
    have eq := keep u 0 64 (by decide) (.inr (.inr (by decide)))
    rw [BitVec.add_zero] at eq
    exact eq
  · intro u
    have eq : inoMode (memStore m (inodeAddr t.val + 24) v) u.val = inoMode m u.val :=
      keep u 16 32 (by decide) (.inr (.inr (by decide)))
    unfold DirTag
    rw [eq]
  intro u either
  exact keep u 28 32 (by decide) (either.imp_right (fun _ => .inl (by omega)))

theorem reset (m : Ram) (t : Inode) :
    inoParent (detached m t.val) t.val = 0 ∧ inoNlink (detached m t.val) t.val = 0 := by
  unfold inoParent inoNlink detached
  rw [memStore_zero_split, BitVec.add_assoc]
  refine ⟨?_,read_back _ _ _ (by decide) (by decide)⟩
  have lo : (inodeAddr t.val + 24).toNat = (inodeAddr t.val).toNat + 24 :=
    fieldAddr_toNat t.isLt (c := 24) (by decide)
  have hi : (inodeAddr t.val + (24 + 4)).toNat = (inodeAddr t.val).toNat + 28 :=
    fieldAddr_toNat t.isLt (c := 28) (by decide)
  have b := inodeAddr_bounds t.isLt
  rw [read_past _ (inodeAddr t.val + (24 + 4)) (0#32) (inodeAddr t.val + 24) 32
    (by unfold Separate; omega)]
  exact read_back _ _ _ (by decide) (by decide)

theorem moved {m n : Ram} {o d : Inode}
    (stores : NameStores o.val (parentRam m o.val d.val) 0 n) :
    Written m n o 4 ∧ (inoParent n o.val).toNat = d.val := by
  let r := parentRam m o.val d.val
  have h : Written m r o 4 := written m o (BitVec.ofNat 32 d.val) (by decide)
  have fr : Frame (nameOutside o.val) r n := stores.frame o.isLt
  have area (u : Inode) : Inside (nameOutside o.val) (inodeAddr u.val) 32 := by
    have src := inodeAddr_toNat o.isLt
    have dst := inodeAddr_toNat u.isLt
    refine ⟨by omega,by omega,?_⟩
    intro p a b
    unfold nameOutside Window
    by_cases lt : o.val < u.val <;> omega
  have same (u : Inode) : inoParent n u.val = inoParent r u.val :=
    fr.load (n := 32) ((area u).sub 24 4 (by decide))
  refine ⟨⟨?_,?_,fun u ne => (same u).trans (h.up u ne),?_⟩,?_⟩
  · intro u
    have id := fr.load (n := 64) ((area u).sub 0 8 (by decide))
    rw [BitVec.add_zero] at id
    exact id.trans (h.ids u)
  · intro u
    have mode : inoMode n u.val = inoMode r u.val :=
      fr.load (n := 32) ((area u).sub 16 4 (by decide))
    rw [← h.tags u]
    unfold DirTag
    rw [mode]
  · intro u p
    exact (fr.load (n := 32) ((area u).sub 28 4 (by decide))).trans (h.links u p)
  have up : inoParent r o.val = BitVec.ofNat 32 d.val :=
    read_back m (inodeAddr o.val + 24) (BitVec.ofNat 32 d.val) (by decide) (by decide)
  rw [same,up,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders.RenameHeader
