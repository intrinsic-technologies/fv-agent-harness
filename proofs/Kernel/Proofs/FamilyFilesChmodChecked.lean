import Kernel.Proofs.FamilyFilesChmodStore
import Kernel.Proofs.ProcessRunDriverReplay

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Proof := SysTransition.Driver.Checked.Safe.Proof

theorem chmodProtected {n : Nat} (hn : n < 256) (v : BitVec 32) :
    Avoids SysTransition.Driver.Protected (Write.store (inodeAddr n + 16#64) v).journal := by
  have pos := chmodPosition hn
  exact SysTransition.Driver.protectedStore (FamilyFiles.chmodProtected hn v)
    (by omega) (.inl (by omega))

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodCheck
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodCall
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked ChmodExit.finish
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodTest
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodFailed
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodInode
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodMissing
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodOwner
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked chmodStore
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked ChmodResolved.finish

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
