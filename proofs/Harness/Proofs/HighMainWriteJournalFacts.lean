import Harness.Proofs.HighMainWriteJournal
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainCert
import Harness.Proofs.HighMainRejectWalk
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTransportHighSys
import Harness.Proofs.ProcessTransportHighSysMove
import Harness.Proofs.ProcessTransportHighSysQuiet
import Harness.Proofs.ProcessTransportHighSysRecord
import Harness.Proofs.ProcessTransportHighSysWrite
import Harness.Proofs.ProcessTransportHighWrites
import Harness.Proofs.Guarantees.OnlineHistorySent

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Proofs.ServiceObservable.OnlineHistory (sentQuiet)

theorem journalWrites : HighSys.Writes :=
  HighSys.writes sentQuiet HighSys.writeRecord HighSys.pendingWrite

theorem Write.inputs (calls : ServiceCalls) : Write.Inputs :=
  ⟨journalWalk (journalStep ServiceTrace.advance),
    HighSys.move HighMain.toSyscall (HighSys.step HighMain.enter HighMain.guard HighMain.count),
    portRequest,calls,HighSys.boundaryCalls,journalWrites,
    HighSys.stoppedQuiet,HighSys.returnedQuiet,HighSys.writeQuiet⟩

theorem failureWriteJournalOfCalls (calls : ServiceCalls) : FailureWriteJournal :=
  failureWriteJournal (Write.inputs calls)

theorem replyWriteJournalOfCalls (calls : ServiceCalls) (clean : JournalCleanup) :
    ReplyWriteJournal :=
  replyWriteJournal (Write.inputs calls) (writeSetup protectedFrame) clean

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
