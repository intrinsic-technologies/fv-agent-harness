import Kernel.Proofs.FamilyFilesChmodChecked
import Kernel.Proofs.AssemblyDriverFramedRule

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr)
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Proof := SysTransition.Driver.Framed.Safe.Proof

theorem chmodProtected {n : Nat} (hn : n < 256) (v : BitVec 32) :
    Avoids SysTransition.Driver.Framed.Protected (Write.store (inodeAddr n + 16#64) v).journal := by
  have pos := chmodPosition hn
  exact SysTransition.Driver.Framed.protect (Checked.chmodProtected hn v)
    (by omega) (.inl (by omega))

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodCheck
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodCall
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed ChmodExit.finish
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodTest
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodFailed
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodInode
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodMissing
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodOwner
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed chmodStore
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed ChmodResolved.finish

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed
