import Kernel.Proofs.ProcessForkPage
import Kernel.Proofs.ProcessForkFollow
import Kernel.Proofs.FamilyForkTameEndpoint
import Kernel.Proofs.FamilyForkTameFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Proc
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false

structure AtPublishF (c : Fin 16) (pid : BitVec 32) (Q : View → Prop) (x : View) : Prop where
  pc : x.pc = 0x2015b7
  idx : x.regs[12] = forkOff c.val
  prepared : Prepared x.ram c pid
  afterStore : ForkTame.TCertF 7 (publishedView c x) Q
  result : ∃ t, Q t ∧ t.ram = (publishedView c x).ram

structure AtIncrementF (c : Fin 16) (pid : BitVec 32) (n : Nat) (Q : View → Prop) (x : View) : Prop where
  same : memLoad x.ram 0x20d1f4 32 = pid
  bound : pid.toNat ≤ 0x7ffffffe
  free : memLoad x.ram (fieldAddr c 688) 32 = 0
  store : AvoidCert ForkTame.PAlloc ProcessFiles.Ordinary.OtherSite 1 x (fun y => y.ram = allocatedRam x.ram ∧
    y.regs[0] = pid.setWidth 64 ∧ AvoidCert (ForkTame.PSet c) ProcessFiles.Ordinary.OtherSite n y (AtPublishF c pid Q))

end Kernel.Proofs.Direct.SlotModel.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Direct.UserImage (journal acceptable)
open Kernel.Proofs.Direct.SlotModel.HighCert (FTrackKF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D : Addr → Prop} {rs : Regs} {p c : Fin 16} {x z : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem copyPresentF {n : Nat} {Q : View → Prop} (track : FTrackKF w (p ≠ 0) D (journal c) n x Q) :
    FTrackKF w (p ≠ 0) D (journal c) n x (fun v => Q v ∧ (Direct.Present x.ram → Direct.Present v.ram)) := by
  induction track with
  | done post => exact .done ⟨post,id⟩
  | @issue _ u _ _ op site skip mx ip guard safe _ ih =>
    refine HighCert.ForkTrackF.issue site skip mx ip guard safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval u sample).write.present pr)⟩
  | @memory _ u _ _ op site pub priv skip mx ip guard log safe _ ih =>
    refine HighCert.ForkTrackF.memory site pub priv skip mx ip guard log safe fun sample => (ih sample).weaken ?_
    exact fun _ post => ⟨post.1,fun pr => post.2 ((op.eval u sample).write.present pr)⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 14000000

copy_replay Kernel.Proofs.ForkBody [
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.copyPresent =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.copyPresentF,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.mk =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF.mk,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.pc =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF.pc,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.idx =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF.idx,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.prepared =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF.prepared,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.afterStore =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF.afterStore,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.result =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublishF.result,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementF,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.mk =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementF.mk,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.same =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementF.same,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.bound =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementF.bound,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.free =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementF.free,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrement.store =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.AtIncrementF.store,
  Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.OtherSite,
  Kernel.Proofs.Direct.SlotModel.ForkTame.TCert =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.TCertF,
  Kernel.Proofs.Direct.SlotModel.ForkTame.mark =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.markF,
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX =>
    Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteF,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.bind =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.weaken =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.ofAvoid =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF.ofAvoid,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.ofAvoidGen =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF.ofAvoidGen,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.done =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrack.follow =>
    Kernel.Proofs.Direct.SlotModel.HighCert.ForkTrackF.follow,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.bind =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.weaken =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.ofAvoid =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF.ofAvoid,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.done =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.atPc =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF.atPc,
  Kernel.Proofs.Direct.SlotModel.HighCert.FTrackK.iterate =>
    Kernel.Proofs.Direct.SlotModel.HighCert.FTrackKF.iterate,
  Kernel.Proofs.Direct.SlotModel.UserImage.Page.cycle_forkK =>
    Kernel.Proofs.Direct.SlotModel.UserImage.Page.cycle_forkF,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.singleStore =>
    Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.singleStoreF,
  Kernel.Proofs.Direct.Resume.PlanCost =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.here =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.here,
  Kernel.Proofs.Direct.Resume.PlanCost.bind =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.bind,
  Kernel.Proofs.Direct.Resume.PlanCost.map =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.map,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.weaken,
  Kernel.Proofs.Direct.Resume.PlanCost.recount =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.recount,
  Kernel.Proofs.Direct.Resume.PlanCost.history =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.history
,
  Kernel.Proofs.Direct.SlotModel.SysTransition.costCarry =>
    Kernel.Proofs.Direct.ProcessFiles.Ordinary.Cost.costCarry
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.toIncrementStages
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.ordinaryInterval
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.incrementInterval
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.setupInterval
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.publicationInterval
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.publicationParent
  Kernel.Proofs.Direct.SlotModel.ProcessRun.AtPublish.weaken
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.forkTame
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.ProcessRun.ForkImageInput.rejected
