import Kernel.Proofs.ProcessFileRegularLiveWalk
import Kernel.Proofs.ProcessPathSemanticsJournal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Kernel.Proofs.Registry.PC
registry_journal SlotModel.FsRun.Resolve.PathWalk.walkLive
leaf_journal SlotModel.FsRun.Resolve.PathWalk.walkLive
end Kernel.Proofs.Registry.PC

copy_replay Kernel.Proofs.FileReplay [
  Kernel.Proofs.Registry.PC.Avoid.OtherSite => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Registry.PC.Avoid.markOther => Kernel.Proofs.Direct.ProcessFiles.Ordinary.markOther,
  Kernel.Proofs.Registry.PC.Avoid.OtherCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherCert,
  Kernel.Proofs.Registry.PC.PhysicalJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Registry.PC.ReapJournal.Cert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.JournalCert,
  Kernel.Proofs.Direct.NetRun.DenialVisit.LeafCert => Kernel.Proofs.Direct.ProcessFiles.Ordinary.LeafCert
] in
  Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Resolve.PathWalk.walkLive
