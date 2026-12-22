import Kernel.Proofs.DmaRunReadyBoot
import Kernel.Proofs.RegistryActive
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.RoleLoaderInitial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {i n : Nat}

structure AtConsoleReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (up : Bool) (i : Nat) (x : PlatformState) : Prop where
  sched : Registry.Scheduled w e sig b up i x
  before : Registry.PC.Before (traceWith e sig b) i
  tables : UserRun.TableFrame b x
  pc : x.cpu.RIP = 0x20815d
  rsp : x.cpu.GPR[4] = 0x123ffd0
  initial : RoleLoader.Initial w x.cpu.external
  system : UserState.System x.cpu
  debug : x.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0
  device : if up then DmaRun.ReadyBoot e sig b i x else RunService.Unused e sig b i x

end Kernel.Proofs.Direct.RunGuardCold
