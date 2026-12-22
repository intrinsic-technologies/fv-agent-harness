import Kernel.Proofs.ProcessOutsideForkIntervals
import Kernel.Proofs.FamilyForkQueueSuccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.ProcessRun (copyRam CopySource childCost)
open SlotModel.ProcessRun.Family (ForkPoint AfterAnswer StageReply ForkReply publicationParent)
open Direct.Schedule (stackTF)
open Direct.UserImage (acceptable)
open Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
  (toIncrementStages afterPublishWith)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {n m k initial : Nat} {b : PlatformState} {rs : Regs} {Q R : View → Prop}

theorem bind (first : Interval w e sig p c initial n k b Q)
    (next : ∀ {i d y}, Q y → ForkPoint w e y d → Interval w e sig p c initial m i d R) :
    Interval w e sig p c initial (n+m) k b R := by
  apply Resume.PlanCost.bind first
  rintro i d ⟨ready,state,kept,data,y,post,same,stable⟩
  apply Resume.PlanCost.weaken (next (i := i) post ⟨ready,state,same,stable⟩)
  rintro j z ⟨rd,st,kd,dd,last⟩
  exact ⟨rd,st,kept.trans kd,data.trans dd,last⟩

theorem successInterval (handler : SlotModel.KernelHandler w e sig) (start : ForkPoint w e (view b) b)
    (a : CopySource rs p c (view b))
    (bx : rs[3] = stackTF) (r15 : rs[15] = SlotModel.Schedule.stride p)
    (ret : memLoad b.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad b.cpu.external (fieldAddr p 688) 32 = 1) (dz : c ≠ 0)
    (ok : acceptable (copyRam b.cpu.external) p c) :
    ∃ n, 3 ≤ n ∧ Interval w e sig p c (NetRun.pidCounter b) n k b
      (AfterAnswer p (StageReply rs p c (view b))) := by
  obtain ⟨n,big,head⟩ := toIncrementStages (D := fun _ => False) start.ready.world a dz ok
  refine ⟨n+(1+(childCost (copyRam b.cpu.external) p+(1+21))),by omega,?_⟩
  apply bind (ordinaryInterval handler start head)
  intro i u x inc point
  apply bind (incrementInterval handler point inc)
  rintro j v y ⟨eq,setup⟩ next
  apply bind (setupInterval handler next inc eq setup)
  rintro t z viewZ ⟨pub,count⟩ atStore
  have reply : ∀ t, StageReply rs p c (view b) t → ForkReply rs p c (view b) t :=
    fun _ h => h.reply ok
  have parent := publicationParent (pub.original.weaken reply) ok
  apply bind (publicationInterval handler atStore pub count parent)
  rintro r s post rfl after
  exact ordinaryInterval handler after (afterPublishWith pub reply a.pre.diff bx r15 ret run)

end Kernel.Proofs.Direct.ProcessOutside.Fork

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
copy_replay Kernel.Proofs.OutsideForkSuccess [
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.mapState => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.mapState,
  Kernel.Proofs.Direct.Resume.PlanCost.history => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.history,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessOutside.Fork.Cost.weaken,
  Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.successIntervalStages =>
    Kernel.Proofs.Direct.ProcessOutside.Fork.successInterval
] in Kernel.Proofs.Direct.SlotModel.ProcessRun.Family.forkSuccessQueue
