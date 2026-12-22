import Kernel.Proofs.IngressRunLaunch
import Kernel.Proofs.IngressRunFx
import Kernel.Proofs.ScheduleRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z : PlatformState} {k j : Nat} {I : Invariant} {i : Fin 16}
  {t u : BusCpu} {o : StepObs}

theorem Context.startEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Schedule.StartDetail w e sig k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  cases step.instruction with
  | kernel h =>
    exact ctx.splitFilter left right fun normal => RunNmi.kernelEffects h ctx normal pre left right
  | base h loc => exact ctx.baseEffects pre h loc left right
  | null h loc => exact ctx.nullEffects pre h loc left right
  | switched act => exact ctx.switchedEffects pre act left right
  | restore ready clear pc src image => exact ctx.restoreEffects pre ready clear pc src image left right

theorem Context.changeEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : Schedule.ChangeDetail w e sig i k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with save | start
  · exact ctx.saveEffects pre save left right
  · exact ctx.startEffects pre start left right

theorem Context.freshEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : SlotModel.Schedule.FreshStep w e sig k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with h | pause | ⟨_,_,_,ip,sp,fl,iret⟩
  · exact ctx.splitFilter left right fun normal => RunNmi.kernelEffects h ctx normal pre left right
  · exact ctx.splitFilter left right fun normal =>
      RunNmi.kernelEffects (.inl pause) ctx normal pre left right
  · exact ctx.iretEffects pre iret left right

theorem Context.visitEffects (ctx : Context I FilterControl w e rx sig b k x y)
    (pre : PrivateBacked x.cpu.external) (step : SlotModel.Schedule.VisitStep w e sig i k x z o)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases step with change | fresh
  · exact ctx.changeEffects pre change left right
  · exact ctx.freshEffects pre fresh left right

end Kernel.Proofs.Direct.RunIngress
