import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FsSyscallPipe2Lift

namespace Kernel.Proofs.Registry.PC.DescJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev kept := Widen Journal.kept
abbrev Cert := Avoid.OtherCert kept

leaf_replay Kernel.Proofs.Registry.PC.Journal keeping Kernel.Proofs.Registry.PC.Journal.kept for
  empty Cert.silent Cert.done Cert.bind Cert.weaken

leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.FsRun.Count.run
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.FsRun.Count.exhausted
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.FsRun.Create.pipe_found
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.FsRun.Create.no_pipe
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.FsRun.Create.seek_file
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.FsRun.Create.restore
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.WordCompare.Alloc.Inline.Pipe2.scanFirst
leaf_journal_in Kernel.Proofs.Registry.PC.DescJournal SlotModel.WordCompare.Alloc.Inline.Pipe2.scanSecond

end Kernel.Proofs.Registry.PC.DescJournal
