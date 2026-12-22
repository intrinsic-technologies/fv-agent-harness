import Harness.Proofs.HighMainRejectJournalStep
import Harness.Proofs.HighMainRejectJournal
import Harness.Proofs.HighMainRejectGuest
import Harness.Proofs.HighMainWriteJournalFacts
import Harness.Proofs.ProcessServiceCallsDispatch
import Harness.Proofs.AppWalkTerminal
import Harness.Proofs.Guarantees.OnlineHistorySent

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open _root_.Harness.Proofs.ServiceObservable.OnlineHistory (sentQuiet)

theorem cleanupAtJournal : JournalCleanup :=
  journalCleanup walkAtJournal journalWrites leaveGuest (AppWalk.journalExit ServiceTrace.dispatch sentQuiet)

theorem invalidAtJournal (history : ServiceCalls) : JournalInvalid :=
  journalInvalid walkAtJournal journalWrites invalidGuest (failureWriteJournalOfCalls history)
    failureGuest cleanupAtJournal

theorem rejectedAtJournal (history : ServiceCalls) : JournalRejected :=
  journalRejected stepAtJournal walkAtJournal journalWrites rejectStep failureEntry
    (failureWriteJournalOfCalls history) failureGuest cleanupAtJournal

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
