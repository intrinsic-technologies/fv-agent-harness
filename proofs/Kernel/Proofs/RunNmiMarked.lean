import Kernel.Proofs.BootContinuationAttempt
import Kernel.Proofs.RunEdge
import Kernel.Proofs.RunSecurity

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {start b c : PlatformState} {h k j n : Nat} {i : Fin 16} {I : Invariant}

def UserTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (start : PlatformState) : Check := fun l x y o =>
  RunEdge w e sig l x y o ∧ BootPair.ModelReplay w e sig l x ∧
    ∀ slot, x.cpu.CPL = 3 → c6iMetalLayout.activeSlotOfCR3 x.cpu.CR3 = some slot →
      RunSecurity.RingContract w e sig start l x slot awsInterruptProfile

end Kernel.Proofs.Direct.RunNmi
