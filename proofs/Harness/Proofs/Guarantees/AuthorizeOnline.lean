import Harness.Proofs.Guarantees.AuthorizeAssembly
import Harness.Proofs.Guarantees.AuthorizeInitial
import Harness.Proofs.HighMainGuest
import Harness.Proofs.HighMainReadJournalClosed

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Headline

open Harness.Proofs.ServiceObservable.OnlineHistory (PhysicalRun RunsAtCuts physicalStart)
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem physicalKeyed (runs : RunsAtCuts) (history : ServiceCalls) (post : PhysicalRun)
    (deliver : History.Machine.HighDeliver) : ServiceObservable.KeyedPath := by
  have writes : HighMain.ReplyWriteJournal :=
    @HighMain.replyWriteJournalOfCalls history HighMain.cleanupAtJournal
  exact keyedOfMain runs physicalStart (HighMain.readJournalOfCalls history) post HighMain.walkAtJournal
    HighMain.frame (ProtectedAdmitWalk.admitWalk HighMain.admissionGuest) deliver
    writes (HighMain.rejectedAtJournal history) HighMain.cleanupAtJournal

end Harness.Proofs.Headline
