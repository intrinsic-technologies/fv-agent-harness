import Kernel.Proofs.FamilyExecQueuePreWords
import Kernel.Proofs.AssemblyExecFrontPlan
import Kernel.Proofs.AssemblyExecProgress
import Kernel.Proofs.AssemblyExecSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d f : PlatformState} {k j t n l : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
open Assembly.Slice (ExecClosed ExecStop)

theorem ExecFrontPost.progress
    (h : ExecFrontPost w e sig b k i ip j a)
    (phys : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) j a) :
    ExecProgress w e sig b k i j a := by
  have fr := h.2.1
  exact ⟨phys,h.1,(CommitInput.frames fr).1.mono fun _ hp => .inr hp,
    ExecPre.refusalPeerFds fr,ExecPre.refusalQueueFrame fr⟩

theorem ExecFrontPost.stopQ (out : ExecFrontPost w e sig b k i ip j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (phys : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) j a) :
    ∃ cost, Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) cost j a
      (ExecLiveResult w e sig b k i) := by
  have p := out.progress phys
  rcases out.2.2 with ⟨answer,tr,priv,_,_,ent⟩ | ⟨cut,other,⟨num,inode,ordinary⟩,words⟩
  · exact ⟨0,.here (out.refusedQ entry src p answer tr priv ent)⟩
  · have image := cut.sweepQ entry other inode ordinary p
    obtain ⟨cost,plan⟩ := RunGuardCold.Cost.bindVariable (S := ExecLiveResult w e sig b k i)
      image fun h => h.1.scheduleQ entry nr src cut other words h.2
    exact ⟨_,plan⟩

theorem execLive :
    LiveQueueRow (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k) ExecStop := by
  rintro w e sig b k i n ip entry call ⟨nr,cap⟩ src
  obtain ⟨cost,pos,run⟩ := execFrontPlan entry call nr cap
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (S := ExecLiveResult w e sig b k i)
    run.history fun h => h.2.2.stopQ entry nr src h.1
  exact ⟨cost+m,by omega,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
