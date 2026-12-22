import Kernel.Proofs.ProcessFilePoolForkIntervals

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Fork.Pool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open SlotModel.ProcessRun (copyRam CopySource childCost)
open SlotModel.ProcessRun.Family (ForkPoint FinishLog AfterAnswer StageReply ForkReply publicationParent)
open Direct.Schedule (stackTF)
open Direct.UserImage (acceptable)
open Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
  (afterPublishWith)
open Kernel.Proofs.FilePoolFork.Kernel.Proofs.OutsideFork.Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
  (toIncrementStages)
open SlotModel.HighCert.PoolFork (KeepsFile)
open Direct.ProcessFilePool (Headers)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p c : Fin 16}
  {n m k initial : Nat} {b : PlatformState} {rs : Regs} {Q R : View → Prop}

theorem forgetFixed (first : Stage Fixed w e sig p c initial n k b Q) :
    Stage KeepsFile w e sig p c initial n k b Q :=
  first.map fun _ _ _ _ edge step => ⟨step.1,step.2.1,keep edge step.2.1 step.2.2⟩

theorem throughFixed (first : Stage Fixed w e sig p c initial n k b Q)
    (next : ∀ {i d y}, Q y → ForkPoint w e y d → Fixed b d →
      Stage KeepsFile w e sig p c initial m i d R) :
    Stage KeepsFile w e sig p c initial (n+m) k b R := by
  have prefixPlan := first.mapState (Q := fun t a d o =>
    FinishLog w e sig p c initial t a d o ∧ test e sig t a ∧ KeepsFile a d)
    (H := fun _ d => Fixed b d) (Frame.refl _)
    (fun edge step fr => ⟨⟨step.1,step.2.1,keep edge step.2.1 step.2.2⟩,Frame.trans fr step.2.2⟩)
  apply Resume.PlanCost.bind prefixPlan
  rintro i d ⟨⟨ready,state,kept,data,y,post,same,stable⟩,fr⟩
  apply Resume.PlanCost.weaken (next (i := i) post ⟨ready,state,same,stable⟩ fr)
  rintro j z ⟨rd,st,kd,dd,last⟩
  exact ⟨rd,st,kept.trans kd,data.trans dd,last⟩

theorem throughSetup (first : Stage KeepsFile w e sig p c initial n k b Q)
    (next : ∀ {i d y}, Q y → ForkPoint w e y d → Stage KeepsFile w e sig p c initial m i d R) :
    Stage KeepsFile w e sig p c initial (n+m) k b R := by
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
    (ok : acceptable (copyRam b.cpu.external) p c) (peer : c ≠ 1)
    (bal : FsRun.Balanced b.cpu.external) :
    ∃ n, 3 ≤ n ∧ Stage KeepsFile w e sig p c (NetRun.pidCounter b) n k b
      (AfterAnswer p (StageReply rs p c (view b))) := by
  obtain ⟨n,big,head⟩ := toIncrementStages (D := fun _ => False) start.ready.world a dz ok
  refine ⟨n+(1+(childCost (copyRam b.cpu.external) p+(1+21))),by omega,?_⟩
  apply throughFixed (ordinaryInterval handler start head)
  intro i u x inc point pre
  apply throughFixed (incrementInterval handler point inc)
  rintro j v y ⟨eq,setup⟩ next mid
  have frame : Frame Headers b.cpu.external v.cpu.external := Frame.trans pre mid
  have room : Direct.ProcessFilePool.Fork.Room v.cpu.external (childCost (copyRam b.cpu.external) p) := by
    intro row
    rw [Headers.same frame row,FsRecovery.file_refs]
    have := bal.bound row
    have := SlotModel.FsRecovery.Fork.PoolFork.childBound (copyRam b.cpu.external) p
    omega
  apply throughSetup (setupInterval handler next inc eq setup peer room)
  rintro t z viewZ ⟨pub,count⟩ atStore
  have reply : ∀ t, StageReply rs p c (view b) t → ForkReply rs p c (view b) t :=
    fun _ h => h.reply ok
  have parent := publicationParent (pub.original.weaken reply) ok
  apply throughFixed (publicationInterval handler atStore pub count parent)
  rintro r s post rfl after _
  exact forgetFixed (ordinaryInterval handler after (afterPublishWith pub reply a.pre.diff bx r15 ret run))

end Kernel.Proofs.Direct.ProcessOutside.Fork.Pool
