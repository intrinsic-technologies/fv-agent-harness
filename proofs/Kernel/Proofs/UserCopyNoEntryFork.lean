import Kernel.Proofs.UserCopyNoEntryForkPage
import Kernel.Proofs.UserCopyNoEntryForkFollow
import Kernel.Proofs.UserCopyNoEntryForkSave
import Kernel.Proofs.UserCopyNoEntryVm
import Kernel.Proofs.FamilyForkQueueRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false

structure AtPublishU (c : Fin 16) (pid : BitVec 32) (Q : View → Prop) (x : View) : Prop where
  pc : x.pc = 0x2015b7
  idx : x.regs[12] = forkOff c.val
  prepared : Prepared x.ram c pid
  afterStore : ForkTame.TCertU 7 (publishedView c x) Q
  result : ∃ t, Q t ∧ t.ram = (publishedView c x).ram

structure AtIncrementU (c : Fin 16) (pid : BitVec 32) (n : Nat) (Q : View → Prop) (x : View) : Prop where
  same : memLoad x.ram 0x20d1f4 32 = pid
  bound : pid.toNat ≤ 0x7ffffffe
  free : memLoad x.ram (fieldAddr c 688) 32 = 0
  store : AvoidCert ForkTame.PAlloc CopyGuard.ScanMark 1 x (fun y => y.ram = allocatedRam x.ram ∧
    y.regs[0] = pid.setWidth 64 ∧ AvoidCert (ForkTame.PSet c) CopyGuard.ScanMark n y (AtPublishU c pid Q))

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal acceptable)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackKU)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem copyPresentU {n : Nat} {Q : View → Prop} (track : FTrackKU w (p ≠ 0) D (journal c) n x Q) :
    FTrackKU w (p ≠ 0) D (journal c) n x (fun v => Q v ∧ (Direct.Present x.ram → Direct.Present v.ram)) := by
  induction track with
  | done post => exact .done ⟨post,id⟩
  | @issue _ u _ _ op site skip mx ip guard safe _ ih =>
    refine HighCert.ForkTrackU.issue site skip mx ip guard safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval u sample).write.present pr)⟩
  | @memory _ u _ _ op site pub priv skip mx ip guard log safe _ ih =>
    refine HighCert.ForkTrackU.memory site pub priv skip mx ip guard log safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval u sample).write.present pr)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 14000000

copy_row_replay [
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.copyPresent =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.copyPresentU,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.mk =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU.mk,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.pc =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU.pc,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.idx =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU.idx,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.prepared =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU.prepared,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.afterStore =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU.afterStore,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.result =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishU.result,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementU,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.mk =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementU.mk,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.same =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementU.same,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.bound =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementU.bound,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.free =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementU.free,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.store =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementU.store,
  Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped =>
    Kernel.Proofs.Direct.CopyGuard.ScanMark,
  Kernel.Proofs.Direct.SlotModel.ForkTame.TCert =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCertU,
  Kernel.Proofs.Direct.SlotModel.ForkTame.mark =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.markU,
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteU,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.bind =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.weaken =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.ofAvoid =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU.ofAvoid,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.ofAvoidGen =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU.ofAvoidGen,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.done =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.follow =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackU.follow,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.bind =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.weaken =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.ofAvoid =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU.ofAvoid,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.done =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.atPc =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU.atPc,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.iterate =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKU.iterate,
  Kernel.Proofs.Direct.SlotModel.UserImage.Page.cycle_forkK =>
    Kernel.Proofs.Direct.SlotModel.UserImage.Page.cycle_forkU,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.singleStore =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.singleStoreU,
  Kernel.Proofs.Direct.Schedule.Family.forkSaveRx =>
    Kernel.Proofs.Direct.Schedule.Family.forkSaveU,
  Kernel.Proofs.Direct.Resume.PlanCost.onTrace =>
    Kernel.Proofs.Direct.CopyGuard.NoPlan.onTrace,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.CopyGuard.noCostCarry
] in Kernel.Proofs.Direct.NetRun.DenialVisit.forkQueue

theorem forkQueue : QueueRow (fun r _ _ _ => r = 22) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 22) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.NetRun.DenialVisit.forkQueue inferInstance)

end Kernel.Proofs.Direct.CopyGuard
