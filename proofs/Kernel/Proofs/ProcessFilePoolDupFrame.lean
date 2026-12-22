import Kernel.Proofs.ProcessFilePoolDupStores

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem stack {s : Addr} (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 40) (v : Addr) :
    Avoids Registry.PC.ReapJournal.kept (Write.store a v).journal := by
  have old := Reap.avoidStack area low a part v
  have hi := area.1
  have files : Avoids Registry.fileBytes (Write.store a v).journal := by
    refine .store old.1 ?_ (by omega)
    intro q hit fd
    have := Registry.file_bounds fd
    unfold Window at hit
    omega
  refine ⟨old.1,?_⟩
  rintro q b mem ((role | fd) | passive)
  · exact old.2 q b mem (.inl (.inl role))
  · exact files.2 q b mem fd
  exact old.2 q b mem (.inr passive)

copy_replay Kernel.Proofs.PoolDup [
  Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll =>
    Kernel.Proofs.Registry.PC.Journal.kept,
  Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.avoidStack =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool.stack
] in Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.pushes
     Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.pushesWithFramePointer
     Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.loads
     Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.loadsWithFramePointer
     Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.target
     Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.restore

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Pool
