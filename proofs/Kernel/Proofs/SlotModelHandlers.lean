import Kernel.Proofs.SlotModelKernelPlan
import Kernel.Proofs.RunNmiSlot
import Kernel.Proofs.HighCertSlotWitness

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem kernelHandler (he : EnvValid c6iMetalLayout e) : KernelHandler w e sig := by
  intro k a h seg text go
  obtain ⟨d,c,o,r,p⟩ := RunNmi.slotRoundTrip he h seg text go
  exact ⟨d,c,o,r,p.pause,h,seg,p.prepared,p.returning⟩

end Kernel.Proofs.Direct.SlotModel
