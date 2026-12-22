import Kernel.Proofs.Assembly
import Kernel.Proofs.SlotModelHistoryService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l : Nat} {a b c : PlatformState} {i : Fin 16} {ip : Addr} {o : StepObs}

theorem Step.tick (h : Step w e sig k a c o) (b : PlatformState) :
    Assembly.Tick w e sig b k a c o :=
  ⟨h.request.kernel.priv.1,h.control,h.runEdge,h.modelReplay,.inl h.request.kernel.live.uart⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
