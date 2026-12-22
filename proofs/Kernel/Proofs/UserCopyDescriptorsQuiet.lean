import Kernel.Proofs.UserCopyNoEntryQueue
import Kernel.Proofs.UserCopyFramedRelease
import Kernel.Proofs.ProcessRingsReleaseCopy
import Kernel.Proofs.VisitDupQueue
import Kernel.Proofs.VisitFcntlQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine X86Proofs
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History (ProtectedByte)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

copy_plain_replay Kernel.Proofs.CopyDescriptorReply [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof =>
    Kernel.Proofs.Direct.CopyGuard.Fs.Proof,
  Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.framedRelease =>
    Kernel.Proofs.Direct.CopyGuard.Fs.framedRelease,
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.framedHistory =>
    Kernel.Proofs.Direct.CopyGuard.Fs.fileLeaf
] in
  Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.handlerLeaf
  Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.replyLeaf

structure FcntlRead (pc : Addr) (op : Form) : Prop where
  site : OtherSite pc op
  quiet : ∀ (x : View) sample, Avoids (Widen ProtectedByte) (op.eval x sample).write.journal

open Lean Elab Command in
run_cmd liftCoreM do
  let rules := Kernel.Proofs.CopyReplay.rowRules
  let rules := rules.insert ``ProcessRings.Release.follow ``followReleasePlain
  let rules := rules.insert ``NetRun.DenialVisit.QueueRow
    ``Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.QueueRow
  let rules := rules.insert ``NetRun.DenialVisit.ordinaryCallPlan
    ``Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.ordinaryCallPlan
  let rules := rules.insert ``SlotModel.FsRun.Dup2.Reap.handlerLeaf
    ``Kernel.Proofs.CopyDescriptorReply.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.handlerLeaf
  let rules := rules.insert ``SlotModel.FsRun.Fcntl.VisitLeaf.Read ``FcntlRead
  let rules := rules.insert ``SlotModel.FsRun.Fcntl.VisitLeaf.Read.mk ``FcntlRead.mk
  let rules := rules.insert ``SlotModel.FsRun.Fcntl.VisitLeaf.Read.site ``FcntlRead.site
  let rules := rules.insert ``SlotModel.FsRun.Fcntl.VisitLeaf.Read.quiet ``FcntlRead.quiet
  let rules := rules.insert ``SlotModel.FsRun.Fcntl.VisitLeaf.replyLeaf
    ``Kernel.Proofs.CopyDescriptorReply.Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.VisitLeaf.replyLeaf
  Kernel.Proofs.CopyReplay.run ⟨`Kernel.Proofs.CopyDescriptorRows,rules⟩
    #[``SlotModel.FsRun.Dup2.Reap.dup2Queue, ``NetRun.DenialVisit.FcntlRow.fcntlQueue]

theorem dup2Queue : QueueRow (fun r _ _ _ => r = 28) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 28) AnswerStop
    (@Kernel.Proofs.CopyDescriptorRows.Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.dup2Queue inferInstance)

theorem fcntlQueue : QueueRow (fun r _ _ _ => r = 29) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 29) AnswerStop
    (@Kernel.Proofs.CopyDescriptorRows.Kernel.Proofs.Direct.NetRun.DenialVisit.FcntlRow.fcntlQueue inferInstance)

end Kernel.Proofs.Direct.CopyGuard
