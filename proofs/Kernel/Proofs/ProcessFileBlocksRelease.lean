import Kernel.Proofs.ProcessFileBlocksFrame
import Kernel.Proofs.FamilyExecCommitSize

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine X86Proofs X86Proofs.Refine
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelTables.RuntimeInode.Release
open Direct.FsRecovery.Inode (Stack saved Effects saved_frame)
open FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {m n : Ram} {i words : Nat} {s bp : Addr}

theorem releaseSplit : ReleaseSplit := by
  intro words i m n s bp effect hi st out
  constructor
  · rw [out]
    simp only [SlotModel.FsRecovery.Inode.output]
    split
    · exact .inl (SlotModel.FsRecovery.Close.clearSlot_size _ hi)
    · exact .inr rfl
  · intro a ne ha
    apply Fields.of_slot ha
    intro p hp
    have := inodeAddr_bounds ha
    have := inodeAddr_apart ha hi ne
    have := st.prev
    unfold Stack at st
    unfold Window at hp
    apply ((saved_frame st m bp).trans_append effect.writes).outside
    simp only [outside_append,outside_cons,outside_nil,blkBitmapRegion]
    omega

theorem CheckedBlocks.clear (old : CheckedBlocks m) (hi : i < 256)
    (bits : ReleasedBits poolWords m n i) (holes : ∀ l, l < 2048 → inoBlk n i l = 0)
    (other : ∀ a, a ≠ i → a < 256 → Fields m n a) :
    CheckedBlocks n := by
  apply old.retain
  · intro a k ha hk nz
    have ne : a ≠ i := by rintro rfl; exact nz (holes k hk)
    have fields := other a ne ha
    exact ⟨(fields.block hk).symm,(fields 8 64 (by decide)).symm⟩
  · intro a k ha hk nz bound used
    have ne : a ≠ i := by rintro rfl; exact nz (holes k hk)
    have eq := (other a ne ha).block hk
    have prev : inoBlk m a k ≠ 0 := fun z => nz (eq.symm.trans z)
    have pos : (inoBlk m a k).toNat ≠ 0 := fun z => prev (BitVec.eq_of_toNat_eq z)
    refine (bits _ bound).mpr ⟨used,?_⟩
    rintro ⟨l,hl,seen⟩
    exact ne (old.unique a k i l ha hk hi hl prev (BitVec.eq_of_toNat_eq (by omega))).1

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
