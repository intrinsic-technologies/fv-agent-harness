import Kernel.Proofs.ProcessFilePoolTx
import Kernel.Proofs.ProcessFilePoolPlan
import Kernel.Proofs.ProcessOutsideService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open SlotModel.NetRow (serviceSlot RxResident rxCallCutOfEntry)
open Assembly.Slice (AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
set_option pp.structureInstances false

namespace Network
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n t l : Nat} {ip : Addr}

theorem finish (schedule : AnswerSchedule) (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (cov : CoveredPrefix e sig b t) (part : Interval (traceWith e sig b) j t)
    (jl : j < l) (lt : l ≤ t) (stop : AnswerStop w e sig b j 0 l (traceWith e sig b l))
    (frames : ∀ k, j < k → k < l → Frame ProcessFiles.FileKeep
      (traceWith e sig b k).cpu.external (traceWith e sig b (k+1)).cpu.external) :
    Keeps (traceWith e sig b) (j+1) t := by
  intro fd ob inode held
  have left : Keeps (traceWith e sig b) (j+1) l := keepsOfFrames frames
  exact left.trans (schedule entry stop rfl cov jl lt
    (fun k lo hi => part.quiet k (by omega) hi) part.user
    (fun k lo hi => part.live k (by omega) hi)) jl held

theorem transmit (schedule : AnswerSchedule)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 34)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (cov : CoveredPrefix e sig b t) (part : Interval (traceWith e sig b) j t) :
    Keeps (traceWith e sig b) (j+1) t := by
  intro fd ob inode held
  obtain ⟨l,jl,lt,first,files⟩ :=
    txFiles entry call (BitVec.eq_of_toNat_eq (by simpa using nr)) svc part
  have start := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  obtain ⟨_,_,plan⟩ :=
    Kernel.Proofs.OutsideTx.Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Clean.queueOf
      ProcessOutside.Send.teardown start call ⟨nr,svc⟩ queue
  obtain ⟨r,c,lo,hi,path,atC,second,_⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1.priv) rfl entry.here.covered part.order part.user
  subst c
  obtain ⟨_,_,ticks⟩ := path.traced rfl entry.here.covered
  rcases Nat.le_total l r with before | after
  · exact finish schedule entry cov part jl lt first (fun k low high =>
      Image.joinFrames (files k low high) (ticks k low (Nat.lt_of_lt_of_le high before)).2) held
  exact finish schedule entry cov part (by omega) hi second (fun k low high =>
    Image.joinFrames (files k low (Nat.lt_of_lt_of_le high after)) (ticks k low high).2) held

theorem receive (schedule : AnswerSchedule)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (nr : regRax (traceWith e sig b j).cpu = 35)
    (svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j)
    (cov : CoveredPrefix e sig b t) (part : Interval (traceWith e sig b) j t) :
    Keeps (traceWith e sig b) (j+1) t := by
  intro fd ob inode held
  have start := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry entry
  have queue := LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.queue entry
  have resident : RxResident e sig b j (traceWith e sig b j) := by
    intro online
    obtain ⟨_,h,_,managed⟩ := queue.1 online
    exact ⟨h,managed.toMarked.toBetween.toResident⟩
  obtain ⟨_,_,plan⟩ :=
    Kernel.Proofs.OutsideNet.Kernel.Proofs.Direct.SlotModel.NetRow.rxAnswerPlanGuard
      (ProcessSwitch.handlerEntry entry) call svc nr (rxCallCutOfEntry start call resident)
  have hw := entry.here.boot.1
  obtain ⟨r,c,lo,hi,path,atC,_,stop⟩ :=
    ProcessSwitch.byUser plan (fun hit => (ProcessSwitch.ImageNet.rxTick hw hit.1).priv)
      rfl entry.here.covered part.order part.user
  subst c
  obtain ⟨_,_,ticks⟩ := path.traced rfl entry.here.covered
  exact finish schedule entry cov part (by omega) hi stop (fun k low high =>
    Image.joinMetadata (ProcessSwitch.ImageNet.rxTick hw (ticks k low high).1).files
      (ticks k low high).2) held

end Network

theorem networkRow (schedule : AnswerSchedule) : Row (fun n => n = 34 ∨ n = 35) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t entry call num cov part _ fd ob inode held
  by_cases svc : Transport.service KernelLinkMap.pinned (traceWith e sig b) j
  · obtain rfl := serviceSlot entry.src svc
    rcases num with tx | rx
    · exact Network.transmit schedule entry call tx svc cov part held
    exact Network.receive schedule entry call (BitVec.eq_of_toNat_eq rx) svc cov part held
  exact fromPlan schedule entry cov part (ProcessOutside.refusedPlan entry call (.inr ⟨.inl num,svc⟩)) held

end Kernel.Proofs.Direct.ProcessFilePool
