import Kernel.Proofs.ProcessFileSparseRounds
import Kernel.Proofs.ProcessFileBlocksAllocate

namespace Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
open X86.Machine Kernel.Proofs.KernelObjects.Ramfs
open FsRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {m r : Ram}

theorem Live.change (old : Live m) (fs : RamfsInv poolWords m) (move : Change m r) :
    RamfsInv poolWords r ∧ Live r := by
  cases move with
  | unchanged fr => exact ⟨RamfsInv.of_agreeOn (metadata_agreement fr) fs,old.frame fr⟩
  | ran hi room fit path fr =>
    have bounds : PickBounds := fun fs hi idx pick => fsGetBlock fs hi idx pick
    have other : PickOther := fun fs hi idx pick ha hl ne => getBlockOther fs hi idx pick ha hl ne
    have size : PickSize := fun fs hi idx pick ha => getBlockSize fs hi idx pick ha
    obtain ⟨valid,loop⟩ := InProgress.rounds bounds other size hi room path fs old.start
    obtain ⟨post,live⟩ := InProgress.finish hi (by omega) valid loop
    exact ⟨RamfsInv.of_agreeOn (metadata_agreement fr) post,live.frame fr⟩

theorem Live.moved (old : Live m) (fs : RamfsInv poolWords m) (move : Moved m r) :
    Live r := by
  obtain ⟨_,fr,run⟩ := move
  exact ((old.frame fr).change (RamfsInv.of_agreeOn (metadata_agreement fr) fs) run).2

theorem fsMoved (old : Live m) (fs : RamfsInv poolWords m) (move : Moved m r) :
    RamfsInv poolWords r := by
  obtain ⟨_,fr,run⟩ := move
  exact ((old.frame fr).change (RamfsInv.of_agreeOn (metadata_agreement fr) fs) run).1

end Kernel.Proofs.Direct.ProcessFiles.WriteLeaf
