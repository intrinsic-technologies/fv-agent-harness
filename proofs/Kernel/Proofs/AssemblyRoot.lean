import Kernel.Proofs.AssemblyDriver
import Kernel.Proofs.RunNmiLocal
import Kernel.Proofs.RunServiceSwitch
import Kernel.Proofs.IngressRunSwitch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y a : PlatformState} {k i n : Nat} {Z : Resume.Post} {P : Check}

open X86 X86Proofs
variable {dst : Option (Fin 16)} {ret : Addr} {o : StepObs} {T : Invariant}

structure RootTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop
    extends Tick w e sig b k x y o where
  journal : MacLog.Replays e (raiseSignal (sig k) x)
  quiet : RunService.QuietCpu e sig k x y o
  kernelNext : y.cpu.CPL = 0

theorem RootTick.trap (h : Schedule.TrapSwitchCheck w e sig dst k x y o)
    (ctrl : RunControl x) : RootTick w e sig b k x y o := by
  have uart : o.uartWrites = [] :=
    h.elim (fun r => r.live.uart) (fun r => r.control.live.uart)
  exact ⟨⟨h.priv.1,ctrl,h.run,h.modelReplay,.inl uart⟩,h.replays,.trapSwitch h,h.priv.2⟩

end Kernel.Proofs.Direct.Assembly
