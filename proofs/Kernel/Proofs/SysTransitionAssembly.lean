import Kernel.Proofs.Assembly
import Kernel.Proofs.SysTransitionGetpid
import Kernel.Proofs.SysTransitionReturnGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n : Nat} {b c d a : PlatformState} {i : Fin 16} {ip f : Addr} {o : StepObs}

theorem DispatchStep.noUart (s : DispatchStep w e sig k c d o) : o.uartWrites = [] :=
  s.elim Physical.uart fun step => step.live.uart

theorem DispatchStep.tick (s : DispatchStep w e sig k c d o) (ctrl : RunControl c) :
    Assembly.Tick w e sig b k c d o :=
  ⟨s.priv.1,ctrl,s.run,s.modelReplay,.inl s.noUart⟩

theorem IssuedCall.entryControlAt (h : IssuedCall w e sig b j i n ip) :
    RunControl (traceWith e sig b (j+1)) := by
  refine ⟨fun _ => ?_,h.call.landed.masked⟩
  rw [show (traceWith e sig b (j+1)).cpu.RIP = 0x207070 from h.start.origin.pc]
  unfold inText
  decide

theorem IssuedCall.dispatchHead (h : IssuedCall w e sig b j i n ip) :
    CoveredPrefix e sig b (j+2) ∧
    Edge e sig (j+1) (traceWith e sig b (j+1)) (traceWith e sig b (j+2)) (obsWith e sig b (j+1)) ∧
    Assembly.Tick w e sig b (j+1) (traceWith e sig b (j+1)) (traceWith e sig b (j+2))
      (obsWith e sig b (j+1)) := by
  rcases h.call.dispatch with ⟨_,ready⟩ | ⟨_,db,entry⟩
  · have plan := History.follow (sig := sig) (k := j+1) h.env (h.direct ready).selected
      (History.LoaderBoundary.protectedOrigin h.start.origin) (.refl _)
    have path := plan.history.toPrefix.traceThrough (b₀ := b) rfl h.covered
      (k := j+2) (by omega) fun _ _ hi _ out => by
        have := out.2.1
        omega
    have edge := path.2.2 (j+1) (Nat.le_refl _) (Nat.lt_succ_self _)
    exact ⟨path.1,edge.1,DispatchStep.tick (.inr edge.2.request.kernel) edge.2.control⟩
  · have first := TrapLanding.Debug.priorityStep db entry h.call.conditions.precise
    have path := first.history.toPrefix.traceThrough (b₀ := b) rfl h.covered
      (k := j+2) (by omega) fun _ _ hi _ out => by
        have := out.2.1
        omega
    have edge := path.2.2 (j+1) (Nat.le_refl _) (Nat.lt_succ_self _)
    have step : DispatchStep w e sig (j+1) (traceWith e sig b (j+1))
        (traceWith e sig b (j+2)) (obsWith e sig b (j+1)) := .inl edge.2
    exact ⟨path.1,edge.1,step.tick h.entryControlAt⟩

theorem IssuedCall.getpidTicks (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 31) :
    ∃ cost, (cost = 202 ∨ cost = 215) ∧
      Resume.PlanCost e sig (Assembly.Tick w e sig b) cost (j+1) (traceWith e sig b (j+1))
        (PidVisit w e sig b j n i ip) := by
  obtain ⟨cost,sz,plan⟩ := h.getpidHistory nr
  refine ⟨cost,sz,plan.map ?_⟩
  rintro _ _ _ _ _ (s|s)
  · exact DispatchStep.tick (.inl s.1.1.1) s.2.1
  · exact DispatchStep.tick (.inr s.request.kernel) s.control

end Kernel.Proofs.Direct.SlotModel.SysTransition
