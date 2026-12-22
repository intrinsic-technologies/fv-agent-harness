import Harness.Proofs.HighMainReadJournalFacts
import Harness.Proofs.HighMainRejectJournalFacts

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

theorem readJournalOfCalls (history : ServiceCalls) : ReadJournal :=
  readAtJournal history cleanupAtJournal (invalidAtJournal history)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
