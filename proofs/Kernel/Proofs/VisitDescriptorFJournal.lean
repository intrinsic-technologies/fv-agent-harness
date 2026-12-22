import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.FsSyscallPipe2Lift

namespace Kernel.Proofs.Registry.PC.DescFJournal
open Direct Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev kept := Widen (fun p => Journal.kept p ∨ Window 0x62a9c0 22 p)
abbrev Cert := Avoid.OtherCert kept

leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.FsRun.Count.run
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.FsRun.Count.exhausted
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.FsRun.Create.pipe_found
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.FsRun.Create.no_pipe
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.FsRun.Create.seek_file
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.FsRun.Create.restore
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.WordCompare.Alloc.Inline.Pipe2.scanFirst
leaf_journal_in Kernel.Proofs.Registry.PC.DescFJournal SlotModel.WordCompare.Alloc.Inline.Pipe2.scanSecond

end Kernel.Proofs.Registry.PC.DescFJournal
