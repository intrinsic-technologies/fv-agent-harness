import Kernel.Proofs.ProcessPipeFresh
import Kernel.Proofs.ProcessSwitchReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
open ProcessSwitch (AnswerReturns Waiting)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {j r m l : Nat} {i : Slot} {ip : Addr}

theorem freshAttemptReturn (tail : AnswerReturns w e sig b)
    (wait : Waiting w e sig b j i ip (traceWith e sig b r).cpu.GPR[0] 1 r a)
    (ready : AnswerReady w e sig b (UserResources w) i (traceWith e sig b r).cpu.GPR[0] m a)
    (jm : j < m) (rm : r < m) (ml : m ≤ l)
    (cov : CoveredPrefix e sig b l) (next : Next (traceWith e sig b) i j l) :
    AttemptReturn (traceWith e sig b) i r l := by
  obtain ⟨c,done,keep,_⟩ := tail wait ready jm ml cov next
  have sim := ProcessBoundary.replay (sig := sig) ready.boot
  have rl := Nat.le_trans (Nat.le_of_lt rm) ml
  refine ⟨rl,?_,(done.registers sim next.order).2.1⟩
  rw [sim.state cov,done.actual,sim.state (cov.mono rl)]
  exact keep

end Kernel.Proofs.Direct.ProcessPipeCall
