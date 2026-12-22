import Kernel.Proofs.UserCopyCallerExecFront
import Kernel.Proofs.UserCopyExecStop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.CopyGuard
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ProcessRun.Family (execFrontChecked ExecLiveResult)
open Assembly.Slice (ExecClosed ExecStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem execLive :
    LiveQueueRow (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k) ExecStop := by
  rintro w e sig b k i n ip entry call ⟨nr,cap⟩ src
  obtain ⟨cost,pos,run⟩ := execFrontChecked entry call src nr cap
  suffices ∃ m, Resume.PlanCost e sig (PhysicalTick NetRun.DenialVisit.VisitInvariant w e sig b)
      (cost+m) (k+1) (traceWith e sig b (k+1)) (ExecLiveResult w e sig b k i) by
    obtain ⟨m,plan⟩ := this
    exact ⟨cost+m,by omega,plan⟩
  apply RunGuardCold.Cost.bindVariable run.history
  rintro j a ⟨steps,_,done | ⟨active,out⟩⟩
  · exact ⟨0,.here done⟩
  exact out.stopChecked entry nr src (steps.map fun _ _ _ _ _ hit => hit.1) active

end Kernel.Proofs.Direct.CopyGuard
