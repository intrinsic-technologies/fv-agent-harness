import Kernel.Proofs.ProcessFileBlocksFrame
import Kernel.Proofs.ProcessFileSparseRows
import Kernel.Proofs.ProcessFileRegularVisits

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem boundAtUser : Regular.AtUser Bound := by
  intro w e sig b j boot cov user
  rcases (ProcessBoundary.family.work.physical.user boot cov user).hit with
    ⟨_,_,src⟩ | ⟨priv,_,_⟩
  · exact src.resources.tables.boot.fs.blk
  · exact absurd (priv.symm.trans user) (by decide)

theorem blocksAtUser (start : BlocksAtStart) (writes : WriteRows)
    (others : NonWriteRows) (faults : FaultRow) : Regular.AtUser CheckedBlocks := by
  refine Regular.atUser ?_ CheckedBlocks.framed ?_ faults
  · intro w e sig b j boot first
    exact ⟨start boot first,boundAtUser boot first.covered first.1⟩
  · intro w e sig b j i n ip l ent call _ cov next old
    by_cases write : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = 1 ∨
        (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = 3
    · exact ⟨writes ent call write cov next old.toBlocks,
        boundAtUser ent.start.boot cov next.user⟩
    exact others ent call ⟨fun h => write (.inl h),fun h => write (.inr h)⟩ cov next old

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem blockAtCall (start : BlocksAtStart) (writes : WriteRows)
    (others : NonWriteRows) (faults : FaultRow) : BlockAtCall w e sig b := by
  intro i j boot cov call
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have covered := cov.mono (Nat.le_succ _)
  have user := call.1
  rw [sim.state covered] at user ⊢
  exact (blocksAtUser start writes others faults boot (sim.covered.mp covered) user).toBlocks

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
