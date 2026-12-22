import Harness.Proofs.Guarantees.AuthorizeOnline
import Harness.Proofs.Guarantees.AuthorizeRun
import Harness.Proofs.Guarantees.ClosureWriteAuthorization
import Harness.Proofs.Guarantees.ClosureWirePhysical
import Harness.Proofs.Guarantees.ClosurePipeHistory
import Harness.Proofs.Guarantees.OfflinePhysical
import Harness.Proofs.Guarantees.ScheduledCoreProof
import Harness.Proofs.ProcessHighDeliverClosed
import Harness.Proofs.ProcessServiceCallsAssemblySpec
import Kernel.Proofs.ProcessPipeCallJournalBoot
import Kernel.Proofs.ProcessSwitchScalarReturn

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.Headline

open Harness.Proofs.ServiceObservable.OnlineHistory
  (PhysicalRun RunsAtCuts runsAtCutsOfView)
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Kernel.Spec.Guarantees (Booted)
open _root_.Kernel.Proofs.Direct.ProcessSwitch (AnswerReturns)

theorem physicalAuthorizationOfView (views : ServiceTrace.ViewAtTlsCut)
    (history : ServiceCalls) (post : PhysicalRun) : AuthorizedAtCuts ∧ OfflineAtCuts := by
  obtain ⟨_, returns, _⟩ := closeLaunchAtBoot
  have answer : ∀ {w e sig b}, Booted _root_.Kernel.Proofs.Direct.pin w e b →
      AnswerReturns w e sig b := by
    intro w e sig b _
    exact @returns w e sig b
  have runs : RunsAtCuts := @runsAtCutsOfView views (@answer) physicalServiceForms
  have offline : OfflineAtCuts := physicalOfflineOfView views physicalServiceForms
  have final : AuthorizedWritesAndOfflineSilenceAtCuts := closeWriteAuthorizationAndOfflineSilence runs offline
    (physicalKeyed runs history post History.Machine.certDeliver)
  exact ⟨fun r ed pin t cov => (final r ed pin t cov).1,offline⟩

end Harness.Proofs.Headline
