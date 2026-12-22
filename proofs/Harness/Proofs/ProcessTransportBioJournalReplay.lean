import Harness.Proofs.ProcessTransportBioJournal
import Harness.Proofs.ProcessTransportJournalPush
import Harness.Proofs.ProcessTransportPollJournalTail

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem journalSendBlock : JournalSendBlock := by
  apply JournalSession.send journalPushOnline
  intro r k t cfg p run view dispatch
  obtain ⟨_,online⟩ := Poll.journalCalls (cfg := cfg) p run view dispatch
  intro start n d j s vs z peer link frame access route sock remote phase limit safe target
  exact online (d := d) (j := j) (vs := vs) link frame access route sock remote phase limit safe target

end JobChannel.HTTPS.Agent.ServiceElf.Transport
