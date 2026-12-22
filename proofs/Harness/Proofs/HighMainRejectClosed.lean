import Harness.Proofs.HighMainRejectJournalFacts
import Harness.Proofs.HighMainRejectPost
import Harness.Proofs.HighMainRejectRoute
import Harness.Proofs.HighMainRejectTrace
import Harness.Proofs.HighMainWriteFacts
import Harness.Proofs.HighMainCallsProtected
import Harness.Proofs.AppWalkTraceExit

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
open _root_.Harness.Proofs.ProcessScrub (ProtectedThrough AccessThrough)

theorem cleanupAtCut : Cleanup :=
  cleanup leaveGuest

theorem invalidAtCut (history : ServiceCalls) : Invalid :=
  invalid invalidGuest (failureWriteOfCalls history) failureGuest cleanupAtCut

theorem rejectedAtCut (history : ServiceCalls) : Rejected :=
  rejected rejectGuest (failureWriteOfCalls history) failureGuest cleanupAtCut

theorem cleanupAtTrace (walk : ProtectedThrough) (wipe : AccessThrough) : ServiceTrace.Cleanup :=
  traceCleanup walk wipe cleanupPath (AppWalk.traceExit ServiceTrace.dispatch)

theorem invalidAtTrace (walk : ProtectedThrough) (wipe : AccessThrough) : ServiceTrace.Invalid :=
  traceInvalid walk wipe protectedCalls failureEntry (failureWriteOfWalk walk) failureReturn
    (cleanupAtTrace walk wipe)

theorem rejectedAtTrace (walk : ProtectedThrough) (wipe : AccessThrough) : ServiceTrace.Rejected :=
  traceRejected walk wipe protectedCalls failureEntry (failureWriteOfWalk walk) failureReturn
    (cleanupAtTrace walk wipe)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
