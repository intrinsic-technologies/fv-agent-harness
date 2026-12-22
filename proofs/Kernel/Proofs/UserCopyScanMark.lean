import Kernel.Proofs.RunGuardPhysicalJournalRule
import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.UserCopySites

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false

structure ScanMark (pc : Addr) (op : Form) : Prop where
  site : Registry.PC.Site Registry.PC.Mx.Fixed pc op
  other : NoEntry pc

theorem ScanMark.rx {pc : Addr} {op : Form} (s : ScanMark pc op) :
    pc ≠ FsRun.lm.rxCopyEntryPc := s.other.1

theorem scanStamp (pc : Addr) (op : Form) (site : Registry.PC.Site Registry.PC.Mx.Fixed pc op)
    (miss : (pc == 0x205b90 || pc == 0x205970 || pc == 0x205db0) = false) :
    ScanMark pc op := by
  refine ⟨site,?_,?_,?_⟩ <;> intro hit <;> subst pc <;> revert miss <;> decide

abbrev ScanCert := AvoidCert RunGuardCold.ScanLog.kept ScanMark
abbrev ParkInstallCert := AvoidCert (NetRun.DenialVisit.Widen Registry.PC.Journal.kept) ScanMark

def WithNoEntry (P : Check) : Check := fun k a c o => P k a c o ∧ NoEntry a.cpu.RIP

end Kernel.Proofs.Direct.CopyGuard
