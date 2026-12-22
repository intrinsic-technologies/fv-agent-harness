import Kernel.Proofs.SysTransitionPidGuard
import Kernel.Proofs.SysTransitionReturnUser
import Kernel.Proofs.RunServiceFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunService (Registration ServiceInterval)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j n k l u : Nat} {b c d a : PlatformState} {i : Fin 16} {ret ip : Addr}

theorem PidVisit.registeredCommons (p : PidVisit w e sig b j n i ip k d)
    (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (dev : Assembly.Device w e sig b (j+1) (traceWith e sig b (j+1)))
    (reg : Registration e sig b (j+1) (traceWith e sig b (j+1))) :
    Assembly.Commons w e sig b k d ∧ Registration e sig b k d := by
  have cut := dev.pidInterval hb p.issued.covered p.history reg
  have after := cut.finish (p.queued.counters p.issued)
  exact ⟨p.withDevice src (p.issued.callerTables src) after,cut.registration⟩

theorem IssuedCall.registeredDispatch (h : IssuedCall w e sig b j i n ip)
    (hb : Booted pin w e b)
    (src : Assembly.User w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (reg : Registration e sig b j (traceWith e sig b j))
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (PidStep w e sig) cost (j+1) (traceWith e sig b (j+1))
        (fun t y => PidVisit w e sig b j n i ip t y ∧
          Assembly.Commons w e sig b t y ∧ Registration e sig b t y) := by
  obtain ⟨dev,next⟩ := src.system.device.covered hb chk h.covered reg
  obtain ⟨cost,size,plan⟩ := h.getpidHistory nr
  exact ⟨cost,size,plan.weaken fun p => ⟨p,p.registeredCommons hb src dev next⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
