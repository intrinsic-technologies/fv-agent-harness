import Kernel.Proofs.ProcessSwitchFault
import Kernel.Proofs.ProcessSwitchReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false

def ExecReturns (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {i j t m l x},
    Assembly.Slice.ExecFreshReady w e sig b i m x →
    j < m → m ≤ l → t ≤ m →
    Frame (UserState.Reads i) (traceWith e sig b t).cpu.external x.cpu.external →
    Kernel.Spec.Execution.CoveredPrefix e sig b l →
    ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l →
    ProcessView.Unchanged i (traceWith e sig b t) (traceWith e sig b l) ∧
      (traceWith e sig b l).cpu.GPR[0] = 0

end Kernel.Proofs.Direct.ProcessSwitch
