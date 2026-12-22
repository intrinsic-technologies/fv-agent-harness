import Kernel.Proofs.ProcessFileRegularLiveReleaseClear
import Kernel.Proofs.ProcessFilesDomainRelease

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.KernelObjects.FdPipe.Linked (inodeRefs)
open Direct.FsRecovery.Inode (Effects Stack saved)
open SlotModel.FsRecovery.Close (Room decInode refsOffset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {m n : Ram} {s bp : Addr} {i words : Nat}

theorem inodePutParents (old : Parents m) (hi : i < 256) (st : Stack s)
    (effect : Effects words i m s bp n)
    (out : n = SlotModel.FsRecovery.Inode.output m s bp i) : Parents n := by
  have prior := saveParents old st bp
  simp only [SlotModel.FsRecovery.Inode.output] at out
  split at out
  · rename_i ready
    refine prior.clearAt ⟨i,hi⟩ ready.2.2.1 ?_ ?_
    · rw [out]
      exact clearedTag _ hi
    intro v ne
    have apart := inodeAddr_apart v.isLt hi (fun h => ne (Fin.ext h))
    have := inodeAddr_bounds v.isLt
    refine Fields.of_slot v.isLt ?_
    intro p hp
    apply effect.writes.outside
    simp only [outside_cons,outside_nil,blkBitmapRegion]
    unfold Window at hp
    omega
  rw [out]
  exact prior

theorem Parents.decrement (old : Parents m) (hi : i < 256) : Parents (decInode m i) :=
  old.store hi (memLoad m (inodeRefs i) 32 - 1) (refsOffset hi) (by decide)
    (.inr (.inl (by decide)))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
