import Kernel.Proofs.NicAdminMacSchedule
import Kernel.Proofs.RegistryPCFirstLaunch
import Kernel.Proofs.ScheduleRunLogFirst
import Kernel.Proofs.ScheduleRunLogVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Elf
open Kernel.Spec.Guarantees.Definitions Registry SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a b c : PlatformState} {i j k l n : Nat} {ip entry sp : Addr}
  {slot : Fin 16} {o : StepObs}

theorem firstStep (h : FirstStep w e sig k a b o) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) ∧ o.mmioWrites = [] := by
  rcases h with start | finish
  · exact starting start.1.1.toStartCheck start.1.2
  · exact returned finish.1.1 finish.1.2

end Kernel.Proofs.Direct.NicAdmin.Mac
