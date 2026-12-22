import Kernel.Proofs.SlotModelHistorySchedule
import Kernel.Proofs.RunNmiInterval
import Kernel.Proofs.IngressRunReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall DispatchStep Queued)
open SlotModel.SysTransition.History (getpidPlan pid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
    {x y b : PlatformState} {k j n : Nat} {I : Invariant} {t u : BusCpu}
    {i : Fin 16} {ip : Addr}

theorem Copy.getpidPath (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ m, (m = 202 ∨ m = 215) ∧
      Resume.PlanCost e sig (DispatchStep w e sig) m (j+1) (traceWith e sig b (j+1))
        (fun _ z => Queued w e (traceWith e sig b) j i (pid (traceWith e sig b) j i) z) := by
  obtain ⟨cost,sz,entry⟩ := h.entry
  refine ⟨cost+202,by omega,?_⟩
  apply (entry.map (Q := DispatchStep w e sig) (fun _ _ _ _ _ q => .inl q)).bind
  intro l z src
  exact ((getpidPlan src h.env nr).map (Q := DispatchStep w e sig)
    (fun _ _ _ _ _ q => .inr q.request.kernel)).weaken fun out => out.queued

end Kernel.Proofs.Direct.RunIngress
