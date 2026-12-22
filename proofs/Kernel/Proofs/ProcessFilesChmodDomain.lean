import Kernel.Proofs.ProcessFilesChmodDelta
import Kernel.Proofs.ProcessFilesChmodInstances
import Kernel.Proofs.ProcessFilesChmodPreserved
import Kernel.Proofs.ProcessFilesDomainFrame

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.FamilyFiles (chmodUpdate chmodPosition)
open ProcessView.Files (Inode inode nameAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {i : Nat} {m : Ram}

theorem chmodName (m : Ram) (hi : i < 256) (arg : Addr) (u : Inode) (name : List UInt8) :
    nameAt m u name ↔ nameAt (chmodUpdate m i arg) u name := by
  have same (j : Nat) (hj : j ≤ 60) :
      ramReadByte m (inode u + BitVec.ofNat 64 (40+j)) =
        ramReadByte (chmodUpdate m i arg) (inode u + BitVec.ofNat 64 (40+j)) := by
    have eq := chmodField m hi arg u (40+j) 8 (by omega) (by omega)
    have read (r : Ram) := storedByte_memLoad r (inodeAddr u.val + BitVec.ofNat 64 (40+j))
      (n := 8) 0 (by decide)
    have x := read m
    have y := read (chmodUpdate m i arg)
    rw [eq,BitVec.add_zero] at x
    rw [BitVec.add_zero] at y
    exact x.symm.trans y
  constructor
  · intro h
    exact ⟨h.1,h.2.1,(same _ h.1).symm.trans h.2.2.1,fun j hj =>
      (same j (Nat.le_trans (Nat.le_of_lt hj) h.1)).symm.trans (h.2.2.2 j hj)⟩
  intro h
  exact ⟨h.1,h.2.1,(same _ h.1).trans h.2.2.1,fun j hj =>
    (same j (Nat.le_trans (Nat.le_of_lt hj) h.1)).trans (h.2.2.2 j hj)⟩

theorem chmodDomainUpdate (hi : i < 256) (arg : Addr) (old : Domain m) :
    Domain (chmodUpdate m i arg) := by
  have parent (u : Inode) : inoParent m u.val = inoParent (chmodUpdate m i arg) u.val :=
    chmodField m hi arg u 24 32 (by decide) (.inr (by decide))
  refine old.transport ((parent 0).symm.trans old.links.root) ?_ ?_
  · have pos : 0x222ae0 ≤ (inodeAddr i + 16).toNat ∧
        (inodeAddr i + 16).toNat + 4 ≤ 0x4292e0 := chmodPosition hi
    unfold chmodUpdate
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact old.next
  intro u _ live _
  refine ⟨?_,?_,?_,chmodName m hi arg u⟩
  · rw [generation_read] at live ⊢
    rw [(ChmodData.update (m := m) (arg := arg) hi).id u]
    exact live
  · apply UInt32.toBitVec_inj.mp
    rw [nlink_read,nlink_read]
    exact chmodField m hi arg u 28 32 (by decide) (.inr (by decide))
  rw [parent_read,parent_read,parent u]

variable [Kernel.Proofs.NetworkConfig]

theorem chmodDomain : ChmodDomain := by
  refine chmodPreserved (P := Domain) ?_ ?_
  · intro m n fr old
    exact old.frame (fr.mono fun _ hp => .inl (.inl hp))
  intro m i hi arg old
  exact chmodDomainUpdate hi arg old

end Kernel.Proofs.Direct.ProcessFiles.Regular
