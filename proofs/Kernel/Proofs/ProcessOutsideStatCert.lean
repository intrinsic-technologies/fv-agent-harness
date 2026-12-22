import Kernel.Proofs.ProcessOutsideRule
import Kernel.Proofs.VisitFstatRoute
import Kernel.Proofs.VisitStatPathDenied

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Stat.Cert
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

abbrev Framed.Proof := Save.Safe.Proof
abbrev FstatVisit.Framed.Proof := Save.Safe.Proof
abbrev VisitStatPath.Framed.Proof := Save.Safe.Proof

outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatVisit.Framed.fstatAbove
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatVisit.Framed.fstatSlot
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert fstatFound
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatFound.call
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FdContext.fill
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatCleared.kind
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatKind.pipe
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatKind.inode
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatInode.fields
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatMode.size
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatSized.finish
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatMode.built
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatPacked.call
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert FstatBuilt.call
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert Copied32.finishFstat
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert Framed.statCheck
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert VisitStatPath.Framed.statCheck
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert VisitStatPath.Framed.statTail
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert VisitStatPath.statRefusesF
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statCall
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert StatExit.finish
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statTest
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statFailed
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statInode
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statMissing
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statFill
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statSize
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert StatResolved.lookup
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert statCopyCall
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert StatKind.copy
outside_driver_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.ProcessOutside.Stat.Cert Copied32.finishStat

end Kernel.Proofs.Direct.ProcessOutside.Stat.Cert
