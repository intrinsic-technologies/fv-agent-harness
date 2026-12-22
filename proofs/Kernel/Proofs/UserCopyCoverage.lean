import Kernel.Proofs.UserCopyFamily
import Kernel.Proofs.UserCopyParkTails
import Kernel.Proofs.UserCopyParkReload
import Kernel.Proofs.UserCopyFaultTrap
import Kernel.Proofs.UserCopyNoEntryFork
import Kernel.Proofs.UserCopyCallerQueues
import Kernel.Proofs.UserCopyCallerWaitQueue
import Kernel.Proofs.UserCopyCallerPollQueue
import Kernel.Proofs.UserCopyCallerExecLive
import Kernel.Proofs.UserCopyFsRows
import Kernel.Proofs.UserCopyFsStatQueue
import Kernel.Proofs.UserCopyDescriptorsQueue
import Kernel.Proofs.UserCopyRandomQueue
import Kernel.Proofs.UserCopyClockQueue
import Kernel.Proofs.UserCopyNetRxRow
import Kernel.Proofs.UserCopyNetTxRow
import Kernel.Proofs.UserCopyTokenQueue
import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.VisitTxSendRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem completeRow {test : RowTest} {stop : RowPost}
    (tail : QueueTail stop) (head : QueueRow test stop) : Handles test :=
  fun ent req ok =>
    QueueRow.fromLive reloads (test := test) (stop := stop) head tail ent req ok

private theorem completeMatched {test : RowTest} {stop : RowPost}
    (tail : QueueTail stop) (head : MatchedRow test stop) : Handles test :=
  fun ent req ok =>
    MatchedRow.fromLive reloads (test := test) (stop := stop) head tail ent req ok

theorem freshRows : FreshRows := by
  have answer : QueueTail AnswerStop := QueueTail.answer reloads
  have blocking : QueueTail MayPark := QueueTail.blocking reloads answer
  exact {
    read := completeRow (test := (fun r _ _ _ => r = 0)) (stop := MayPark)
      blocking readQueue
    write := completeRow (test := (fun r _ _ _ => r = 1)) (stop := MayPark)
      blocking writeQueue
    readv := completeRow (test := (fun r _ _ _ => r = 2)) (stop := MayPark)
      blocking readvQueue
    writev := completeRow (test := (fun r _ _ _ => r = 3)) (stop := MayPark)
      blocking writevQueue
    files := completeRow (test := (fun r _ _ _ => r = 4 ∨ 7 ≤ r ∧ r ≤ 11)) (stop := AnswerStop)
      answer (queueFilesOfOpen openQueue)
    close := completeRow (test := (fun r _ _ _ => r = 5)) (stop := AnswerStop)
      answer closeQueue
    seek := completeRow (test := (fun r _ _ _ => r = 6)) (stop := AnswerStop)
      answer seekQueue
    paths := completeRow (test := (fun r _ _ _ => 12 ≤ r ∧ r ≤ 15)) (stop := AnswerStop)
      answer queuePaths
    chdir := completeRow (test := (fun r _ _ _ => r = 16)) (stop := AnswerStop)
      answer chdirQueue
    getcwd := completeRow (test := (fun r _ _ _ => r = 17)) (stop := AnswerStop)
      answer getcwdQueue
    memory := completeRow (test := (fun r _ _ _ => 18 ≤ r ∧ r ≤ 20)) (stop := AnswerStop)
      answer memoryQueueRow
    arch := completeRow (test := (fun r _ _ _ => r = 21)) (stop := AnswerStop)
      answer archQueue
    fork := completeRow (test := (fun r _ _ _ => r = 22)) (stop := AnswerStop)
      answer forkQueue
    denied := completeRow (test := (fun r i s k => r = 23 ∧ ExecClosed i s k)) (stop := AnswerStop)
      answer execDeniedQueue
    exec := completeMatched (test := (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k)) (stop := ExecStop)
      (QueueTail.exec reloads answer) execLive.matched
    wait := completeRow (test := (fun r _ _ _ => r = 24)) (stop := MayPark)
      blocking waitQueue
    exit := completeRow (test := (fun r _ _ _ => r = 25)) (stop := ExitStop)
      (QueueTail.exit reloads) exitQueue
    kill := completeRow (test := (fun r _ _ _ => r = 26)) (stop := AnswerStop)
      answer killQueueAll
    descriptors := completeRow (test := (fun r _ _ _ => 27 ≤ r ∧ r ≤ 29)) (stop := AnswerStop)
      answer descriptorsQueue
    poll := completeRow (test := (fun r _ _ _ => r = 30)) (stop := MayPark)
      blocking pollQueue
    getpid := completeRow (test := (fun r _ _ _ => r = 31)) (stop := AnswerStop)
      answer getpidQueue
    clock := completeRow (test := (fun r _ _ _ => r = 32)) (stop := AnswerStop)
      answer clockQueue
    random := completeRow (test := (fun r _ _ _ => r = 33)) (stop := AnswerStop)
      answer randomQueue
    tx := completeMatched (test := (fun r _ s k => r = 34 ∧ Transport.service KernelLinkMap.pinned s k)) (stop := AnswerStop)
      answer txLive.matched
    rx := completeMatched (test := (fun r _ s k => r = 35 ∧ Transport.service KernelLinkMap.pinned s k)) (stop := AnswerStop)
      answer rxLive
    token := completeRow (test := (fun r _ s k => r = 36 ∧ Transport.service KernelLinkMap.pinned s k)) (stop := AnswerStop)
      answer tokenQueue
    refused := completeRow (test := (fun r _ s k => Refused r s k)) (stop := AnswerStop)
      answer refusedQueue
  }

theorem visitPlans : VisitPlans where
  call := fun ent req => freshRows.call ent req
  fault := fun ent trap => trapFromLive reloads userFaultQueueTrap ent trap
  idle := fun cut priv poll => queueIdle reloads cut priv poll

theorem coverage : Coverage :=
  visitPlans.coverage ⟨SlotModel.ProcessRun.Family.execLive,SlotModel.NetRow.VisitTx.txLive⟩

end Kernel.Proofs.Direct.CopyGuard
