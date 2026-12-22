import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.BootContinuationOutput
import Kernel.Proofs.ConsoleRunReport
import Kernel.Proofs.BootContinuationCpuid
import Kernel.Proofs.BootContinuationLoader

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {s : GrubBoot.State} {source e : PlatformEnv}
  {start model a b c : PlatformState} {sig : SignalSchedule}
  {k i j n : Nat} {r : Regs} {on : Bool} {v : BitVec 32}

structure Reported (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (r : Regs) (on : Bool) (k i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  done : Console.Report.Complete w e sig model on i b j c
  ready : HighCert.Ready w e c
  saved : NicExec.Saved r c.cpu.external
  kept : LoaderMemory w e sig model k c.cpu.external

end Kernel.Proofs.Direct.BootPair
