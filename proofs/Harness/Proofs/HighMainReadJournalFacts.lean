import Harness.Proofs.HighMainReadJournal
import Harness.Proofs.HighMainReadDispatch
import Harness.Proofs.HighMainReadStep
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainCert
import Harness.Proofs.HighMainRejectWalk
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessTransportHighSys
import Harness.Proofs.ProcessTransportHighSysMove
import Harness.Proofs.ProcessTransportHighSysObserve
import Harness.Proofs.ProcessTransportHighSysQuiet
import Harness.Proofs.ProcessTransportHighSysRead
import Harness.Proofs.Guarantees.OnlineHistorySent
import Harness.Proofs.Guarantees.OnlineHistoryTaken

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Proofs.ServiceObservable.OnlineHistory
  (takenQuiet takenRead takenEmpty sentQuiet)

theorem readAtJournal (history : ServiceCalls) (cleanup : JournalCleanup)
    (invalid : JournalInvalid) : ReadJournal := by
  have move : HighSys.Move :=
    HighSys.move HighMain.toSyscall (HighSys.step HighMain.enter HighMain.guard HighMain.count)
  intro r k n t root s loop run hi site hdr buf
  exact readJournal (journalWalk (journalStep ServiceTrace.advance)) history HighSys.boundaryCalls
    HighSys.stoppedQuiet HighSys.returnedQuiet
    (HighSys.readTaken takenQuiet takenRead takenEmpty) (HighSys.readSent sentQuiet)
    takenQuiet sentQuiet (readHeaderStep move portRequest) (readBodyStep move portRequest)
    (readDispatch frame) readStopped cleanup invalid run hi site hdr buf

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
