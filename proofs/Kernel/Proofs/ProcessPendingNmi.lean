import Kernel.Proofs.ProcessFetchReady
import Kernel.Proofs.UserRunDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessBoundary
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
private theorem taken {x : PlatformState} {s : Option AsyncSignal}
    (src : UserRun.Ready i (raiseSignal s x))
    (event : (raiseSignal s x).cpu.Current_Event = .NMI_Event)
    (mov : x.cpu.Event_Blocked.MOVSS_BLOCKING = false)
    (single : x.cpu.Debug_Single_Step_Trap_Detected = false) :
    UserRun.TakeNmi (input e (raiseSignal s x)) := by
  refine ⟨event,src.free,?_,?_,src.task,src.breakpt,src.busLock⟩
  · rcases s with _ | (_ | _) <;> exact mov
  · rcases s with _ | (_ | _) <;> exact single

theorem pendingNmi_kernel (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k i)
    (event : (steppedWith e sig b k).cpu.Current_Event = .NMI_Event)
    (mov : (traceWith e sig b k).cpu.Event_Blocked.MOVSS_BLOCKING = false)
    (single : (traceWith e sig b k).cpu.Debug_Single_Step_Trap_Detected = false) :
    NmiDeliveredAt e sig b k ∧ (traceWith e sig b (k+1)).cpu.CPL = 0 := by
  have pre := cov.mono (Nat.le_succ k)
  have src := ready boot pre user
  have sim : Refinement.Match e sig b := replay boot
  have free := src.free
  change (raiseSignal (sig k) (traceWith e sig b k)).cpu.Current_Event = .NMI_Event at event
  rw [sim.state pre] at event mov single src
  have raised := src.raise (sig k)
  have delivery := raised.toSource.delivered boot.2.1 (taken raised event mov single)
  have step := (next_trace (b₀ := b) (sig := sig) (k := k)
    (BusStep.retire delivery.step)).1
  refine ⟨⟨free,?_⟩,?_⟩
  all_goals rw [sim.state cov,step] <;> rfl

theorem pendingNmi (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (k+1))
    (user : ProcessView.User (traceWith e sig b) k i)
    (event : (steppedWith e sig b k).cpu.Current_Event = .NMI_Event)
    (mov : (traceWith e sig b k).cpu.Event_Blocked.MOVSS_BLOCKING = false)
    (single : (traceWith e sig b k).cpu.Debug_Single_Step_Trap_Detected = false) :
    NmiDeliveredAt e sig b k :=
  (pendingNmi_kernel boot cov user event mov single).1

end Kernel.Proofs.Direct.ProcessBoundary
