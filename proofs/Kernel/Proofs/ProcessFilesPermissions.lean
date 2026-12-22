import Kernel.Proofs.ProcessFilesStores
import Kernel.Proofs.FamilyPathsRemoveProtected
import Kernel.Proofs.FamilyPathsMkdirParent

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView.Files
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun
open SlotModel.FsRun.Paths (deniedBits callerUid uidRam)
open SlotModel.FsRun.Paths.Remove (deniedMask denied755)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m : Ram} {w : InitialWorld} {i : Fin 16} {d : Nat}

theorem mode_read (m : Ram) (u : Inode) : mode m u = (inoMode m u.val).toNat :=
  congrArg BitVec.toNat (field32 m u 16 (by decide)).symm

theorem owner_read (m : Ram) (u : Inode) : owner m u = (inoUid m u.val).toNat :=
  congrArg BitVec.toNat (field32 m u 20 (by decide)).symm

theorem permission (m : Ram) (u : Inode) (uid want : BitVec 32) :
    PermOk (inoMode m u.val) (inoUid m u.val) uid want ↔ Can m u uid.toNat want.toNat := by
  have compare (b : BitVec 32) : b = want ↔ b.toNat = want.toNat :=
    ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  have own : uid.toNat = (inoUid m u.val).toNat ↔ uid = inoUid m u.val :=
    ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩
  unfold PermOk Can
  rw [compare,mode_read,owner_read]
  unfold permBits
  by_cases eq : uid = inoUid m u.val
  · simp only [eq,ite_true,BitVec.toNat_and,BitVec.toNat_ushiftRight]
    <;> rfl
  · have ne := mt own.mp eq
    simp only [ne,eq,ite_false,BitVec.toNat_and]
    <;> rfl

private theorem mask (md owner uid : BitVec 32) :
    ((notSpec (if owner = uid then ((md.setWidth 64 >>> 6).setWidth 32) else md)).setWidth 8
      &&& 3 = 0) ↔ PermOk md owner uid 3 := by
  unfold notSpec PermOk permBits
  by_cases eq : owner = uid
  · subst owner
    simp only [ite_true]
    constructor <;> intro h <;> bv_kernel
  · simp only [ite_eq_right eq,ite_eq_right (Ne.symm eq)]
    constructor <;> intro h <;> bv_kernel

theorem canMoveParent (i : Fin 16) (m : Ram) (p : Inode) :
    deniedMask i m p.val &&& 3 = 0 ↔ Can m p (callerUid i m).toNat 3 :=
  (mask _ _ _).trans (permission m p (callerUid i m) 3)

theorem moveBound (key : FsRun.Protected w m) (nz : callerUid i m ≠ 0)
    (pass : deniedMask i m d &&& 3 = 0) : 3 ≤ d := by
  have root := denied755 nz key.root_uid key.root_mode
  have dir := denied755 nz key.dir_uid key.dir_mode
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | rfl | lo
  · exact (root pass).elim
  · exact (dir pass).elim
  · unfold deniedMask Resolve.searchBits at pass
    rw [key.key_uid,ite_eq_right (Ne.symm nz),key.key_mode] at pass
    exact absurd pass (by decide)
  exact lo

theorem mkdirMask (i : Fin 16) (m : Ram) (hi : d < 256) :
    deniedBits i m d = deniedMask i m d := by
  have eq : inoUid (uidRam i m) d = inoUid m d := by
    have bound := inodeAddr_bounds hi
    have off := fieldAddr_toNat hi (c := 20) (by decide)
    unfold inoUid uidRam
    apply read_past
    change Separate 0x123fee4 4 (inodeAddr d + BitVec.ofNat 64 20) 4
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  unfold deniedBits
  rw [eq]
  rfl

theorem mkdirBound (key : FsRun.Protected w m) (nz : callerUid i m ≠ 0)
    (hi : d < 256) (pass : deniedBits i m d &&& 3 = 0) : 3 ≤ d := by
  rw [mkdirMask i m hi] at pass
  exact moveBound key nz pass

end Kernel.Proofs.Direct.ProcessFiles
