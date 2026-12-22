import Kernel.Proofs.RegistryPCWipeDevice
import Kernel.Proofs.RegistryPCFirstFiles
import Kernel.Proofs.FsRunPreserve

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a b c : PlatformState} {i j k : Nat} {m : Ram}

theorem keep (done : WipeReturned w e sig i a j b) (frame : Frame (consoleKeep w) m a.cpu.external) :
    Frame (consoleKeep w) m b.cpu.external :=
  frame.trans (done.frame.mono fun _ hp => hp.1)

theorem files (done : WipeReturned w e sig i a j b)
    (entry : FirstLaunch w e sig model up j b k c) (inv : FsRun.RuntimeTables w a.cpu.external) :
    FsRun.RuntimeTables w c.cpu.external :=
  entry.files (inv.frame (done.frame.mono fun _ hp => hp.stable done.ready.cpu.world))

end Kernel.Proofs.Registry.Wipe
