import Kernel.Proofs.IngressRunVisit
import Kernel.Proofs.IngressRunPausePrefix
import Kernel.Proofs.SysTransitionPidPending
import Kernel.Proofs.UserCopyRunPairPid
import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.UserRunPauses
import Kernel.Proofs.RunNmiFetch
import Kernel.Proofs.IngressRunRequest
import Kernel.Proofs.IngressRunUserAtCut
import Kernel.Proofs.IngressRunAtCut
import Kernel.Proofs.IngressRunRequestCut

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def AtTick (w : InitialWorld) (e : PlatformEnv) (rx : Rx) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) : Prop :=
  (x.cpu.CPL = 3 → (retiredMemory e (raiseSignal (sig k) x)).isSome =
    (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome) ∧
  ∀ t u, BusStep e (raiseSignal (sig k) x) t →
    BusStep (withRx e rx) (raiseSignal (sig k) y) u →
    Effects FilterControl w e rx sig b k x y t u

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {a b x y z : PlatformState} {k j m h start : Nat} {I : Invariant} {i : Fin 16}
  {o : StepObs}

theorem Context.cutTick (ctx : Context (RunPrefix I) FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (cut : RunNmi.Cut w e sig b k x) :
    AtTick w e rx sig b k x y :=
  ⟨ctx.userAtCut cut,fun _ _ left right => ctx.retireCut pre cut left right⟩

theorem Context.visitTick (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : SlotModel.Schedule.VisitStep w e sig i k x z o) :
    AtTick w e rx sig b k x y := by
  have priv : x.cpu.CPL = 0 := step.elim (fun s => s.check.priv.1) (fun s => s.checked.priv)
  refine ⟨?_,fun _ _ left right => ctx.visitEffects pre step left right⟩
  intro user
  rw [priv] at user
  contradiction

theorem Context.dispatchTick (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external)
    (step : SlotModel.SysTransition.DispatchStep w e sig k x z o) :
    AtTick w e rx sig b k x y := by
  refine ⟨?_,fun _ _ left right => ctx.dispatchEffects pre step left right⟩
  intro user
  rw [step.priv.1] at user
  contradiction

theorem Context.pauseTick (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (entry : traceWith e sig b start = a)
    (pauses : RunNmi.UserPauses i w e sig start a j z)
    (step : UserRun.UserEdge w e sig b i k x (traceWith e sig b (k+1)) (obsWith e sig b k))
    (lo : start ≤ k) (hi : k < j) : AtTick w e rx sig b k x y :=
  ⟨fun ring => ((step.user ring).1.ingress ctx pre).1,
    fun _ _ left right => ctx.pauseCut pre entry pauses lo hi left right⟩

end Kernel.Proofs.Direct.RunIngress
