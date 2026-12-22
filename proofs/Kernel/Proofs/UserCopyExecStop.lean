import Kernel.Proofs.AssemblyExecLive
import Kernel.Proofs.UserCopyExecSweep
import Kernel.Proofs.UserCopyExecSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k j : Nat} {i : Fin 16} {ip : Addr}

theorem ExecFrontPost.stopChecked (out : ExecFrontPost w e sig b k i ip j a)
    (entry : PhysicalEntry ServiceVisits w e sig b k i)
    (nr : (regRax (traceWith e sig b k).cpu).toNat = 23)
    (src : LiveQueueCut e sig b k (traceWith e sig b k))
    (phys : Span e sig (PhysicalTick VisitInvariant w e sig b) (k+1) (traceWith e sig b (k+1)) j a)
    (active : CopyGuard.Active (traceWith e sig b) i j) :
    ∃ cost, Resume.PlanCost e sig (CopyGuard.PhysicalTick VisitInvariant w e sig b) cost j a
      (ExecLiveResult w e sig b k i) := by
  have p := out.progress phys
  rcases out.2.2 with ⟨answer,tr,priv,_,_,ent⟩ | ⟨cut,other,⟨num,inode,ordinary⟩,words⟩
  · exact ⟨0,.here (out.refusedQ entry src p answer tr priv ent)⟩
  · have image := cut.sweepChecked entry other inode ordinary p active
    obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable (S := ExecLiveResult w e sig b k i)
      image fun h => h.1.scheduleChecked entry nr src cut other words h.2.1 h.2.2
    exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
