import Kernel.Proofs.ScheduleRunBasePlan
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def CheckedReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => SlotModel.KernelChecked w e sig k b c o ∨
    Control w e sig k b c o ∧ MacLog.Replays e (raiseSignal (sig k) b) ∧ c.cpu.CPL = 3

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {ip usp f : Addr} {x : View} {m : Ram} {i : Fin 16} {o : StepObs}

theorem CheckedReturn.run (h : CheckedReturn w e sig k b c o) : RunEdge w e sig k b c o :=
  h.elim SlotModel.KernelChecked.run fun a => RunEdge.live a.1.live

theorem CheckedReturn.modelReplay (h : CheckedReturn w e sig k b c o) :
    BootPair.ModelReplay w e sig k b :=
  by
    rcases h with step | action
    · exact step.modelReplay
    · exact action.1.replay

theorem CheckedReturn.replays (h : CheckedReturn w e sig k b c o) :
    MacLog.Replays e (raiseSignal (sig k) b) :=
  h.elim SlotModel.KernelChecked.replays fun a => a.2.1

theorem CheckedReturn.priv (h : CheckedReturn w e sig k b c o) : b.cpu.CPL = 0 :=
  h.elim (fun a => a.priv.1) fun a => a.1.ready.core.priv

end Kernel.Proofs.Direct.Schedule.UserReturn
