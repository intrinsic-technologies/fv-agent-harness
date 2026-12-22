import Kernel.Proofs.ProcessFileStatReplay
import Kernel.Proofs.ProcessFileStatBody

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.FileStatReplay [
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS => Kernel.Proofs.Direct.SlotModel.HighCert.StatTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackS.follow => Kernel.Proofs.Direct.SlotModel.HighCert.statFollow,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.copy32TrackS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.VisitStatPath.statCopyBefore,
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.allocFinishA =>
    Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.allocFinishBefore,
  Kernel.Proofs.Registry.PC.Avoid.followOther =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.NetRun.Pid.Checked =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.FilePC.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.fileLeaf =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.fileLeaf,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.costCarry,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bindVariable,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.CopyTrackS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.FileCopy,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyEntryS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.entryBefore,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyBodyS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyBodyBefore,
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyFollowS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyFollowBefore,
  Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.OpenFill.clearTrackS =>
    Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.clearBefore,
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.bind =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.recount =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData.body
