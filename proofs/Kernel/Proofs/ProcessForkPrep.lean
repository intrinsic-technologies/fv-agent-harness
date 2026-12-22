import Kernel.Proofs.ProcessForkSave
import Kernel.Proofs.FamilyForkLocalPrep

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.ForkPrep [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert,
  Kernel.Proofs.Registry.PC.Avoid.followOther =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.follow,
  Kernel.Proofs.Direct.Schedule.Family.forkSaveRx =>
    Kernel.Proofs.Direct.Schedule.Family.forkSaveBefore,
  Kernel.Proofs.Direct.RunGuardCold.Cost.bindVariable =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bindVariable,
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
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkEntry.search
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkAtTarget.exhausted
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.prepParkTypedL
