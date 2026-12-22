import Kernel.Proofs.FlowCertAssemblyUserTrace
import Kernel.Proofs.RunNmiMasked
import Kernel.Proofs.RunServiceReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

theorem userDevice (hb : Booted pin w e b)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (step : UserRun.Transition w e sig b k x i y o) :
    Device w e sig b (k+1) y := by
  obtain ⟨t,ret,eq⟩ := step.retirement
  rw [show y = (complete e (raiseSignal (sig k) x) t).1 from congrArg Prod.fst eq]
  rcases init with unused | ⟨h,online⟩
  · exact .offline (unused.user hb ret)
  · exact .online (online.retire hb ret)

theorem User.nmiReturn (src : User w e sig b k x i)
    (atX : traceWith e sig b k = x) (irq : RunNmi.UserRoundTrip i w e sig k x y z o r)
    (p : Resume.Boundary (RunPrefix P) w e sig b (k+1) y)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x) :
    Edge e sig (k+1) y z r ∧ Tick w e sig b (k+1) y z r ∧
      RunControl z ∧ User w e sig b (k+2) z i := by
  have cov := p.covered.mono (Nat.le_succ k)
  refine ⟨irq.trip.leave,(User.nmiTick (b := b) irq).1,irq.resumeControl,src.resumeAt atX cov irq ?_⟩
  rcases init with unused | ⟨h,online⟩
  · exact .offline (unused.nmi p.boot irq)
  · exact .online (online.roundTrip p.boot cov irq)

end Kernel.Proofs.Direct.Assembly
