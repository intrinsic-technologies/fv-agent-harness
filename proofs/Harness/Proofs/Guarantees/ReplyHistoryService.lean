import Harness.Proofs.Guarantees.ReplyHistoryAssembly
import Harness.Proofs.Guarantees.AuthorizeRun
import Harness.Proofs.Guarantees.AuthorizeInitial
import Harness.Proofs.Guarantees.ClosureWirePhysical
import Harness.Proofs.Guarantees.ClosurePipeHistory
import Harness.Proofs.Guarantees.ScheduledCoreProof
import Harness.Proofs.HighMainGuest
import Harness.Proofs.HighMainReadJournalClosed
import Harness.Proofs.ProcessHighDeliverClosed
import Kernel.Proofs.ProcessPipeCallJournalBoot
import Kernel.Proofs.ProcessSwitchScalarReturn

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Harness.Proofs.ReplyHistory
open Harness.Spec.Headline
open Harness.Proofs.Headline
  (PinnedSchedule pinnedSchedule closeLaunchAtBoot bootPipeHistory physicalServiceForms)
open Harness.Proofs.ServiceObservable.OnlineHistory
  (PhysicalRun RunsAtCuts runsAtCutsOfView physicalStart)
open JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Kernel.Spec.Guarantees (Booted)
open _root_.Kernel.Proofs.Direct.ProcessSwitch (AnswerReturns)

private theorem historiesOfRuns (runs : RunsAtCuts) (history : ServiceCalls) (post : PhysicalRun)
    (deliver : History.Machine.HighDeliver) (located : History.Machine.HighDeliverLocated) :
    LocatedHistories historyCheck := by
  have writes : HighMain.ReplyWriteJournal :=
    @HighMain.replyWriteJournalOfCalls history HighMain.cleanupAtJournal
  exact ofService runs physicalStart
    (HighMain.readJournalOfCalls history)
    post HighMain.walkAtJournal HighMain.stepAtJournal HighMain.frame
    (ProtectedAdmitWalk.admitWalk HighMain.admissionGuest) deliver located writes
    (HighMain.rejectedAtJournal history) HighMain.cleanupAtJournal

theorem physicalHistoriesOfView (views : ServiceTrace.ViewAtTlsCut)
    (history : ServiceCalls) (post : PhysicalRun) : LocatedHistories historyCheck := by
  obtain ⟨_, returns, _⟩ := closeLaunchAtBoot
  have answer : ∀ {w e sig b}, Booted _root_.Kernel.Proofs.Direct.pin w e b →
      AnswerReturns w e sig b := by
    intro w e sig b _
    exact @returns w e sig b
  exact historiesOfRuns (runsAtCutsOfView views (@answer) physicalServiceForms) history post
    History.Machine.certDeliver History.Machine.certDeliverLocated

end Harness.Proofs.ReplyHistory
