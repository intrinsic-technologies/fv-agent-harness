import Kernel.Proofs.ProcessFilesOther
import Kernel.Proofs.VisitDupFilePlan

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.FileDupReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.Prologue.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert
] in Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.sys_dup2V
