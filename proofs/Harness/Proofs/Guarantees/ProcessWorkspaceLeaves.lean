import Harness.Proofs.Guarantees.ProcessWorkspaceCommands
import Harness.Proofs.Guarantees.WorkListBody
import Harness.Proofs.WorkRead.Complete
import Harness.Proofs.ProcessWorkWrite
import Harness.Proofs.WorkStat
import Harness.Proofs.WorkStatBody
import Harness.Proofs.WorkChmodCalls
import Harness.Proofs.WorkChmodBody
import Harness.Proofs.WorkRename.Command
import Harness.Proofs.WorkRename.Body
import Harness.Proofs.ResultErrorGuard
import Harness.Proofs.ProcessResultsWriteFileFormat
import Harness.Proofs.ProcessResultsStatReply
import Harness.Proofs.ProcessResultsEditGuard

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.ProcessWorkspace
open JobChannel.HTTPS.Agent
open JobChannel.HTTPS.Agent.ProcessResults (GuardedErrorCall ErrorCall)

private theorem listInputs {r : KernelRun} {k n : Nat} (d : CommandInputs r k n) :
    WorkList.Inputs r k n :=
  ⟨Headline.pinned,d.covered,d.history,d.outside,d.kept,d.paths,d.two⟩

private theorem writeInputs {r : KernelRun} {k n : Nat} (d : CommandInputs r k n) :
    Harness.Proofs.ProcessWorkWrite.Inputs r k n :=
  ⟨Kernel.Proofs.Direct.pin_eq_pinned,Headline.pinned,d.covered,d.history,
    d.outside,d.kept,d.paths,d.two⟩

theorem guardedLeaves (inputs : ForPrefix CommandInputs)
    (str : ProcessResults.Overflow.GuardedAppendString)
    (ch : ProcessResults.Overflow.GuardedAppendChar)
    (tail : ProcessResults.Overflow.GuardedTailString)
    (signed : ProcessResults.Decimal.GuardedSigned)
    (unsigned : ProcessResults.Decimal.GuardedUnsigned) :
    ForPrefix fun r k n => ∀ tool, tool ≠ .run → ProcessTools.GuardedBody r k n tool := by
  have err : GuardedErrorCall := ProcessResults.guardedErrorCall str signed ch tail
  have failure : ProcessResults.Stat.GuardedAt207a := ProcessResults.Stat.guardedAt207a err
  intro r ed pin k n first cov prior two tool direct
  have d := inputs r ed pin k n first cov prior two
  intro i f a live j s session selected start entry
  cases tool with
  | listDir =>
    exact ProcessResults.ListDir.visits (listInputs d) str ch err session selected start entry
  | readFile =>
    exact (WorkRead.readFile Headline.pinned d.covered d.paths d.history
      d.outside d.kept d.two err).1 session selected start entry
  | writeFile =>
    exact Harness.Proofs.ProcessWorkWrite.guarded (writeInputs d)
      (ProcessResults.WriteFile.guardedFormat signed ProcessResults.Edit.guardedTail
        (ProcessResults.Stat.guardedAt207d err)) session selected start entry
  | stat =>
    exact WorkStat.body (WorkStat.guardedStat r k n) d.paths d.history
      (ProcessResults.Stat.guardedFormat err unsigned ProcessResults.Edit.guardedTail)
      session selected start entry
  | chmod =>
    exact WorkChmod.guardedBody d.paths d.history
      (ProcessResults.Edit.guardedReject ProcessResults.rejectFormat)
      (ProcessResults.Edit.guardedChmod failure) session selected start entry
  | rename =>
    exact WorkRename.guardedBody d.history d.paths (ProcessResults.Edit.guardedRename failure)
      session selected start entry
  | run => exact (direct rfl).elim

private theorem appendString (safe : ProcessResults.Overflow.GuardedAppendString) :
    ProcessResults.Overflow.AppendString := by
  intro s a src xs bs ret buf room range sep data dst arg call low
  obtain ⟨t,out,_⟩ := safe (ret := ret) (src := src) (bs := bs) buf room range sep data dst arg call low
  exact ⟨t,out⟩

private theorem appendChar (safe : ProcessResults.Overflow.GuardedAppendChar) :
    ProcessResults.Overflow.AppendChar := by
  intro s a xs b ret buf room dst arg call low
  obtain ⟨t,out,_⟩ := safe (ret := ret) (b := b) buf room dst arg call low
  exact ⟨t,out⟩

private theorem plainError (safe : GuardedErrorCall) : ErrorCall := by
  intro s a ret xs path name v call low room depth buf msg arg data bound
  obtain ⟨t,out,_⟩ := safe (ret := ret) (name := name) (path := path) call low room depth buf msg arg data bound
  exact ⟨t,out⟩

theorem directLeaves (inputs : ForPrefix CommandInputs) (visits : ForPrefix DirectVisits)
    (startup : ForPrefix Startup) (rejected : ForPrefix Rejected)
    (str : ProcessResults.Overflow.GuardedAppendString)
    (ch : ProcessResults.Overflow.GuardedAppendChar)
    (tail : ProcessResults.Overflow.GuardedTailString)
    (signed : ProcessResults.Decimal.GuardedSigned)
    (unsigned : ProcessResults.Decimal.GuardedUnsigned) :
    ForPrefix Direct := by
  have err : GuardedErrorCall := ProcessResults.guardedErrorCall str signed ch tail
  have failure : ProcessResults.Stat.FailureAt207a := ProcessResults.Stat.failureAt207a err
  refine directCommands inputs visits startup rejected ?_ ?_ ?_ ?_ ?_ ?_
  · intro r k n d walk
    exact WorkList.command (listInputs d) walk (appendString str) (appendChar ch) (plainError err)
  · intro r k n d walk
    exact (WorkRead.readFile Headline.pinned d.covered d.paths d.history
      d.outside d.kept d.two err).2 walk
  · intro r k n d walk
    exact Harness.Proofs.ProcessWorkWrite.command (writeInputs d) walk
      (ProcessResults.WriteFile.format signed ProcessResults.Edit.guardedTail
        (ProcessResults.Stat.guardedAt207d err))
  · intro r k n d walk
    exact WorkStat.calls walk d.paths d.history
      (ProcessResults.Stat.reply err unsigned ProcessResults.Edit.guardedTail)
  · intro r k n d walk
    exact WorkChmod.calls walk d.paths d.history ProcessResults.Edit.chmodRejected
      (ProcessResults.Edit.chmodReturned failure)
  · intro r k n d walk
    exact WorkRename.command walk d.paths d.history (ProcessResults.Edit.renameReturned failure)

end Harness.Proofs.ProcessWorkspace
