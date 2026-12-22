import Kernel.Proofs.ConsoleRunCopyPaired
import Kernel.Proofs.ConsoleRunToStage
import Kernel.Proofs.Assembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ z b c : PlatformState} {i s count : Nat} {o : StepObs} {up : Bool}

theorem CopyCheck.tick (h : CopyCheck w e sig i b c o) (replay : BootPair.ModelReplay w e sig i b) :
    Assembly.Tick w e sig b₀ i b c o :=
  ⟨h.ring,h.control,h.runEdge,replay,.inl h.tracked.uart⟩

end Kernel.Proofs.Direct.Console.Payload
