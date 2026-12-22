import Harness.Proofs.AppWalkTraceResume
import Harness.Proofs.HighMainBootAssembly
import Harness.Proofs.HighMainFacts
import Harness.Proofs.HighMainReplyFacts
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.Guarantees.ProcessServiceCallsAssembly
import Harness.Proofs.ProcessServiceCallsAssemblySpec
import Harness.Proofs.ProcessHighDeliverProtectedSpec
import Harness.Proofs.ProcessSlotServiceLaunch

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
open _root_.Harness.Proofs.ProcessScrub
  (ProtectedThrough AccessThrough protectedThrough accessThrough eraseThrough)
open Slot.ProcessLaunch (serviceStartup)

private theorem observedPrior (views : ViewFromPrior) (forms : ServiceForms)
    (quiet : _root_.Harness.Proofs.ProcessScrub.CertQuiet) (token : HighMain.TokenReturn)
    (post : Post) (deliver : History.Machine.ProtectedDeliver) :
    _root_.Harness.Proofs.ProcessScrub.Observed := by
  have walk : ProtectedThrough := protectedThrough advanceThrough quiet
  have wipe : AccessThrough := accessThrough advanceThrough quiet (eraseThrough advanceThrough quiet)
  exact observedFromPrior views serviceStartup forms (bootOfQuiet quiet token)
    (HighMain.readOfWalk walk wipe) (HighMain.requestAtTrace quiet) post
    (AppWalk.traceResume walk (HighMain.rejectedAtTrace walk wipe))
    (HighMain.replyAtTrace walk wipe deliver)

theorem observedOfPostPrior (views : ViewFromPrior) (forms : ServiceForms)
    (post : Post) (deliver : History.Machine.ProtectedDeliver) (token : HighMain.TokenReturn) :
    _root_.Harness.Proofs.ProcessScrub.Observed :=
  observedPrior views forms _root_.Harness.Proofs.ProcessScrub.certQuiet token post deliver

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ServiceTrace
