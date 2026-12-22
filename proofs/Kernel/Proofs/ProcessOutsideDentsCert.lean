import Kernel.Proofs.ProcessOutsideRule
import Kernel.Proofs.FamilyFilesDentsHandlerFilter
import Kernel.Proofs.UserCopyReplay

namespace Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open _root_.Kernel.Proofs.Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev Framed.Proof := _root_.Kernel.Proofs.Direct.ProcessOutside.Save.Safe.Proof

theorem DentsRange.protected {n : Nat} {a : _root_.Kernel.Proofs.Direct.Addr} (v : BitVec n)
    (h : _root_.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsRange a (n/8)) :
    Avoids _root_.Kernel.Proofs.Direct.ProcessOutside.Save.Protected
      (_root_.Kernel.Proofs.Direct.Write.store a v).journal := by
  have lo := h.1
  have hi := h.2
  exact _root_.Kernel.Proofs.Direct.ProcessOutside.Save.protect (a := a) (v := v)
    (_root_.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.DentsRange.protected v h)
    (by omega) (.inr (by omega))

end Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles Framed.getdentsCheck
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles Framed.getdentsAbove
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles Framed.getdentsSlot
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles Framed.getdentsNotDir
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles Framed.getdentsShort
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles dentsSplit

outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles dentsLookup
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles DentsLookup.start
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles DentsCount.call
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.OutsideDents.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles DentsCount.copy
