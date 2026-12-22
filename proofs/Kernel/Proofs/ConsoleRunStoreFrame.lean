import Kernel.Proofs.ConsoleRunStoreOp
import Kernel.Proofs.RegistryGdtTrace
import Kernel.Proofs.RunMacDevice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.PageStore.Checked
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore.Rep
set_option autoImplicit false
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs}
  (h : Checked w e sig k a c o)
include h

theorem tables : UserRun.TableFrame a c := Registry.Gdt.high h.trace

theorem beforeStore : RunMac.BeforeStore e (raiseSignal (sig k) a) := by
  have replay := h.replays
  cases h with
  | issue op wit =>
    apply RunMac.BeforeStore.high replay
    intro p v mem
    have bounds := Wipe.bounds (op.stores wit mem)
    omega
  | enter _ trip => exact .enter trip
  | leave _ trip => exact .leave trip

end Kernel.Proofs.Direct.Console.PageStore.Checked
