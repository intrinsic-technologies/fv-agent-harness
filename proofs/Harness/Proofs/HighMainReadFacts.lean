import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainRead
import Harness.Proofs.HighMainReadIssues
import Harness.Proofs.HighMainReadJournalFacts
import Harness.Proofs.HighMainReadProtected
import Harness.Proofs.HighMainReadTrace
import Harness.Proofs.ProcessTransportHighSys
import Harness.Proofs.ProcessTransportHighSysFacts

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough)

theorem readAtCut (history : ServiceCalls) (cleanup : Cleanup) (invalid : Invalid) : Read :=
  read frame HighSys.portMove portRequest history HighSys.linkedCalls cleanup invalid

theorem readAtTrace (ordinary : ProtectedThrough) (cleanup : ServiceTrace.Cleanup)
    (invalid : ServiceTrace.Invalid) : ServiceTrace.Read :=
  ServiceTrace.read ordinary HighSys.protectedPortMove HighSys.servicePipeStage
    (readIssues portRequest) (protectedReadDispatch protectedFrame) protectedReadStopped
    cleanup invalid

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
