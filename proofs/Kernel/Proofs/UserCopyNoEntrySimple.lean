import Kernel.Proofs.UserCopyNoEntryQueue
import Kernel.Proofs.UserCopyFramedRelease
import Kernel.Proofs.ProcessRingsReleaseCopy
import Kernel.Proofs.VisitRefusalQueue
import Kernel.Proofs.VisitCloseQueue
import Kernel.Proofs.VisitSeekQueue
import Kernel.Proofs.FamilyExecDeniedQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

copy_row_replay [] in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.getpidQueue

theorem getpidQueue : QueueRow (fun r _ _ _ => r = 31) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 31) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.getpidQueue inferInstance)

copy_row_replay [] in Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal.refusedQueue

theorem refusedQueue : QueueRow (fun r _ s k => Refused r s k) AnswerStop :=
  @queueOf inferInstance (fun r _ s k => Refused r s k) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.VisitRefusal.refusedQueue inferInstance)

copy_row_replay [
  Kernel.Proofs.Direct.ProcessRings.Release.follow => Kernel.Proofs.Direct.CopyGuard.followReleasePlain,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.handlerLeaf =>
    Kernel.Proofs.CopyFdReply.Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.handlerLeaf
] in Kernel.Proofs.Direct.NetRun.DenialVisit.closeQueue

theorem closeQueue : QueueRow (fun r _ _ _ => r = 5) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 5) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.closeQueue inferInstance)

copy_plain_replay Kernel.Proofs.CopyFdReply [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.framedRelease =>
    Kernel.Proofs.Direct.CopyGuard.Fs.framedRelease
] in Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.handlerAvoid

copy_row_replay [
  Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.handlerAvoid =>
    Kernel.Proofs.CopyFdReply.Kernel.Proofs.Direct.SlotModel.SysSeek.Replay.handlerAvoid
] in Kernel.Proofs.Direct.NetRun.DenialVisit.seekQueue

theorem seekQueue : QueueRow (fun r _ _ _ => r = 6) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 6) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.seekQueue inferInstance)

copy_row_replay [] in Kernel.Proofs.Direct.NetRun.DenialVisit.execDeniedQueue

theorem execDeniedQueue : QueueRow (fun r i s k => r = 23 ∧ ExecClosed i s k) AnswerStop :=
  @queueOf inferInstance (fun r i s k => r = 23 ∧ ExecClosed i s k) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.execDeniedQueue inferInstance)

end Kernel.Proofs.Direct.CopyGuard
