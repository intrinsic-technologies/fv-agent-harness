import Kernel.Proofs.RunNmiAdvance
import Kernel.Proofs.UserRunPauses
import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.RunServiceRegistration
import Kernel.Proofs.ScheduleRunParked

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi.UserRoundTrip
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.Assembly (Here User)
open SlotModel.FaultDispatch (guards_stable)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y z : PlatformState} {k : Nat} {i : Fin 16} {o r : StepObs}
variable (p : UserRoundTrip i w e sig k x y z o r)
include p

theorem userSpan (cur : Here w e sig b (k+1) y) (u : User w e sig b k x i)
    (atX : traceWith e sig b k = x) :
    Span e sig (UserRun.UserEdge w e sig b i) k x (k+2) z := by
  have before : Span e sig (RunEdge w e sig) 0 b k x := by
    cases cur.inv.1 with
    | snoc prior _ _ =>
      have eq := (prior.traced (b₀ := b) rfl covered_zero).2.1.symm.trans atX
      rw [eq] at prior
      exact prior
  have pre := u.cpu.sinceBoot cur.boot before
  exact (p.trip.detour (P := UserRun.UserEdge w e sig b i)
    (.enter p pre u.cpu u.system.device.boundary) (.leave p)).span

theorem moveTo {S : Invariant} (post : User w e sig b (k+2) z i)
    (chosen : S w e sig b (k+2) z) : Assembly.Move S w e sig b (k+1) y := by
  have tick := p.iretTick b
  exact ⟨tick.replay,.inr ⟨z,r,p.trip.leave,tick.step,p.resumeControl,
    .stopped chosen (.user post)⟩⟩

end Kernel.Proofs.Direct.RunNmi.UserRoundTrip
