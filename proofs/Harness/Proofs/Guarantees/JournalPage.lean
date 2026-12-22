import Harness.Proofs.Guarantees.SegmentJournal
import Harness.Proofs.ProcessTransportCursorJournalOffline
import Harness.Proofs.ProcessTransportReadDeltaJournalInvoke
import Harness.Proofs.ProcessTransportBioJournalReplay
import Harness.Proofs.Transport.ReceiveRoutineJournal

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Proofs.ProcessScrub (Observed)
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem journalFromSegments (seen : Observed) (receive : Recv.JournalReceive) :
    JournalOfflineCalls ∧ JournalOnlineCalls := by
  have advance : JournalAdvance := SegmentJournal.advance seen
  exact ⟨@journalOfflineCalls advance,
    @journalOnlineCalls advance journalSendBlock (RecvBlock.journal receive)⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
