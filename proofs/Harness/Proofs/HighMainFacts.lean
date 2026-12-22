import Harness.Proofs.HighMainGuest
import Harness.Proofs.HighMainHeader
import Harness.Proofs.HighMainProtected
import Harness.Proofs.HighMainEnter
import Harness.Proofs.HighMainTrace
import Harness.Proofs.HighMainBootProtectReturn
import Harness.Proofs.HighMainReadClosed
import Harness.Proofs.HighMainCallsProtected
import Harness.Proofs.ProcessServiceCallsClockProof
import Harness.Proofs.ProcessScrubAccess

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open _root_.Harness.Proofs.ProcessScrub
  (CertQuiet ProtectedThrough AccessThrough protectedThrough accessThrough eraseThrough)
open ServiceTrace (advanceThrough clockThrough)

theorem headerAtCut (history : ServiceCalls) : Header :=
  header (readOfCalls history) clockGuest postGuest (rejectedAtCut history)

theorem requestAtTrace (quiet : CertQuiet) : ServiceTrace.Request :=
  let ordinary : ProtectedThrough := protectedThrough advanceThrough quiet
  let wipe : AccessThrough := accessThrough advanceThrough quiet (eraseThrough advanceThrough quiet)
  requestTrace ordinary clockThrough (protectedRequestClock protectedFrame protectedClock)
    (protectedRequestPost protectedCalls admissionGuest) (postEdge advanceThrough quiet)
    (rejectedAtTrace ordinary wipe)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
