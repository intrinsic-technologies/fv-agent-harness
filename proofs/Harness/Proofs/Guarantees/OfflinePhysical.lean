import Harness.Proofs.Guarantees.TokenReturn
import Harness.Proofs.Guarantees.OfflineAssembly
import Harness.Proofs.Headline.ProcessWireJoinSpec
import Harness.Proofs.Headline.ProcessWireJoinSteps
import Harness.Proofs.Guarantees.KernelClauses
import Harness.Proofs.Guarantees.ScheduledCore
import Kernel.Proofs.ClockCall.Physical
import Kernel.Proofs.ProcessBoundary
import Harness.Proofs.ProcessPinned
import Kernel.Proofs.ProcessSwitchScalar
import Kernel.Proofs.ProcessSwitchServiceResume
import Harness.Proofs.HighMainBoot
import Harness.Proofs.HighMainBootPage
import Harness.Proofs.HighMainCalls
import Harness.Proofs.HighMainCert
import Harness.Proofs.HighMainCertArgs
import Harness.Proofs.HighMainClock
import Harness.Proofs.HighMainFrame
import Harness.Proofs.HighMainReadDispatch
import Harness.Proofs.HighMainRejectGuest
import Harness.Proofs.HighPage
import Harness.Proofs.HighPageGuard
import Harness.Proofs.ProcessSlotServiceLaunch
import Harness.Proofs.ProcessTransportColdWalk
import Harness.Proofs.ProcessTransportHighSys
import Harness.Proofs.ProcessTransportHighSysMove

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Headline

open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Kernel.Spec.Guarantees (Booted)

theorem physicalOfflineOfView (views : ServiceTrace.ViewAtTlsCut)
    (sites : ServiceForms) : OfflineAtCuts := by
  have page : HighMain.BootPage :=
    HighMain.bootPage HighMain.frame HighMain.calls HighPage.consume HighPage.guarded
  have boot : HighMain.BootClock := HighMain.bootClock page HighMain.calls
  have move : HighSys.Move := HighSys.move HighMain.toSyscall
    (HighSys.step HighMain.enter HighMain.guard HighMain.count)
  exact offlineAtCutsOfPaths views Slot.ProcessLaunch.serviceStartup sites
    coldGuest boot ServiceTrace.tokenReturnAtBoot HighSys.boundaryCalls move HighMain.portRequest
    (HighMain.readDispatch HighMain.frame) HighMain.readStopped
    (HighMain.requestClock HighMain.frame HighMain.calls)
    HighMain.rejectGuest HighMain.invalidGuest HighMain.failureGuest HighMain.leaveGuest

end Harness.Proofs.Headline
