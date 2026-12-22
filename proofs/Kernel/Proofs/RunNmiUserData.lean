import Kernel.Proofs.RunNmiAvailable
import Kernel.Proofs.UserAccessReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi.UserRoundTrip
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 290000

variable {b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}

variable (p : UserRoundTrip i w e sig k b d c o r)
include p

theorem ordinaryData (h : UserAccess.OrdinaryData b.cpu) : UserAccess.OrdinaryData c.cpu := by
  have reg := p.arrival.saved.raise (sig (k+1))
  have a : UserAccess.OrdinaryData (input e (raiseSignal (sig (k+1)) d)) :=
    h.transfer reg.ds reg.es reg.fs reg.gs
  have result := a.leaveUser p.returning.segments b.cpu
  rw [p.leave.cpu]
  exact result.transfer rfl rfl rfl rfl

theorem ordinaryStack : UserAccess.Ordinary c.cpu.SS := by
  rw [p.ss]
  exact UserAccess.Ordinary.uss

theorem flatStack : c.cpu.SS.is_64bit_mode_data_segment = some false := by
  rw [p.ss]
  rfl

theorem nonCode : c.cpu.SS.is_code = some false := by
  rw [p.ss]
  rfl

theorem validMxcsr (h : FxState.ValidMXCSR b.cpu.MXCSR) : FxState.ValidMXCSR c.cpu.MXCSR := by
  rw [p.mxcsr]
  exact h

end Kernel.Proofs.Direct.RunNmi.UserRoundTrip
