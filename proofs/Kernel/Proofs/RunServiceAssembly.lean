import Kernel.Proofs.Assembly
import Kernel.Proofs.RunServiceGuard
import Kernel.Proofs.EgressRunDebtStep
import Kernel.Proofs.DmaRunDualRing

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunService (Registration Scheduled QuietCpu DriverWord)
open SlotModel.TrapLanding.Debug (Physical)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d y : PlatformState} {h k j : Nat} {o r : StepObs} {i : Fin 16} {t : BusCpu}

namespace Assembly.Device

theorem scheduled (a : Device w e sig b k x) : Scheduled e sig b k x :=
  DmaRun.userScheduled a.boundary

theorem retire (a : Device w e sig b k x) (hb : Booted pin w e b)
    (ret : UserRun.Retired w e sig k x i t) (reg : Registration e sig b k x) :
    let z := (complete e (raiseSignal (sig k) x) t).1
    Device w e sig b (k+1) z ∧ Registration e sig b (k+1) z := by
  refine ⟨?_,reg.retire hb a.scheduled ret⟩
  cases a with
  | offline s => exact .offline (s.user hb ret)
  | online s => exact .online (s.retire hb ret)
  | teardown s debt =>
    rcases reg with off | regs
    · exact .offline (off.user hb ret)
    · exact .teardown (s.retire hb debt ret) (debt.retire hb s regs ret)

theorem transition (a : Device w e sig b k x) (hb : Booted pin w e b)
    (s : UserRun.Transition w e sig b k x i y o) (reg : Registration e sig b k x) :
    Device w e sig b (k+1) y ∧ Registration e sig b (k+1) y := by
  obtain ⟨t,r,eq⟩ := s.retirement
  rw [show y = (complete e (raiseSignal (sig k) x) t).1 from congrArg Prod.fst eq]
  exact a.retire hb r reg

theorem covered (a : Device w e sig b k x) (hb : Booted pin w e b)
    (chk : UserRun.Checked w e sig b k x i) (cov : CoveredPrefix e sig b (k+1))
    (reg : Registration e sig b k x) :
    Device w e sig b (k+1) (traceWith e sig b (k+1)) ∧
      Registration e sig b (k+1) (traceWith e sig b (k+1)) := by
  obtain ⟨t,r,eq⟩ := a.scheduled.retiredAt chk cov
  rw [show traceWith e sig b (k+1) = (complete e (raiseSignal (sig k) x) t).1 from
    congrArg Prod.fst eq]
  exact a.retire hb r reg

theorem roundTrip (a : Device w e sig b k x) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b k) (irq : RunNmi.UserRoundTrip i w e sig k x d y o r)
    (reg : Registration e sig b k x) :
    Device w e sig b (k+2) y ∧ Registration e sig b (k+2) y := by
  refine ⟨?_,(reg.roundTrip hb irq).2⟩
  cases a with
  | offline s => exact .offline (s.nmi hb irq)
  | online s => exact .online (s.roundTrip hb cov irq)
  | teardown s debt =>
    rcases reg with off | regs
    · exact .offline (off.nmi hb irq)
    · exact .teardown (s.roundTrip hb cov debt irq) (debt.roundTrip hb s regs cov irq)

end Assembly.Device
end Kernel.Proofs.Direct
