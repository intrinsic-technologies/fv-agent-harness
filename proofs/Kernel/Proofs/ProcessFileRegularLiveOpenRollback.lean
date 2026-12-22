import Kernel.Proofs.ProcessFileRegularLiveOpenFields
import Kernel.Proofs.ProcessFileRegularLiveReleaseInode
import Kernel.Proofs.ProcessFilesOpenEffectRecovery

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.FsRun.Open
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem unlinkedParents {m : Ram} {i : Nat} (hi : i < 256)
    (file : ¬ DirTag m ⟨i,hi⟩) (old : Parents m) :
    Parents (Rollback.unlinked m i) := by
  have := inodeAddr_bounds hi
  have := Rollback.links hi
  refine parentsNonDirectory old file ?_ ?_
  · have addr : (inodeAddr i + 16).toNat = (inodeAddr i).toNat + 16 :=
      fieldAddr_toNat hi (c := 16) (by decide)
    change ¬ (inoMode (Rollback.unlinked m i) i &&& 0xf000 = 0x4000)
    unfold inoMode Rollback.unlinked
    rw [read_past _ _ _ _ _ (by unfold Separate; omega)]
    exact file
  intro j hj ne
  have := inodeAddr_apart hi hj ne
  refine Fields.of_slot hj ?_
  unfold Rollback.unlinked
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro q hit low upper
  unfold Window at hit
  omega

theorem parentsUndo {rs : Direct.ProcessRun.Regs} {u v : View} {i : Nat} (hi : i < 256)
    (file : ¬ DirTag u.ram ⟨i,hi⟩) (failure : Mode.Failed rs u FsRun.poolWords i v)
    (prior : Parents u.ram) : Parents v.ram := by
  obtain ⟨a,b,af,roll,ret⟩ := failure
  rw [ret.ram]
  have same : inoMode u.ram i = inoMode a.ram i :=
    OpenResult.exhausted hi af i hi 16 32 (by decide)
  have tag : ¬ DirTag a.ram ⟨i,hi⟩ := by
    change ¬ (inoMode a.ram i &&& 0xf000 = 0x4000)
    rw [← same]
    exact file
  have unlinked := unlinkedParents hi tag (prior.read (OpenResult.fullReads hi af))
  have stack : Parents (Rollback.entry a.ram i) :=
    unlinked.storeOutside (a := 0x123fec8) 0x203eea#64 (by decide) (.inr (by decide))
  exact inodePutParents stack hi Ofile.stack roll.effects roll.ram

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
