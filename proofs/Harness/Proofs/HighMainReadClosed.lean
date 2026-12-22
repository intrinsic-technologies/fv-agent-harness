import Harness.Proofs.HighMainReadFacts
import Harness.Proofs.HighMainReadJournalClosed
import Harness.Proofs.HighMainRejectClosed

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough AccessThrough)

theorem readOfCalls (history : ServiceCalls) : Read :=
  readAtCut history cleanupAtCut (invalidAtCut history)

theorem readOfWalk (walk : ProtectedThrough) (wipe : AccessThrough) : ServiceTrace.Read :=
  readAtTrace walk (cleanupAtTrace walk wipe) (invalidAtTrace walk wipe)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
