import Kernel.Proofs.SlotModelTrapPause
import Kernel.Proofs.UserMapRunReload

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {bp ret : Addr}

theorem ReloadChecked.ofTrap (h : Trap.Checked w e sig i b c o) :
    ReloadChecked w e sig i b c o := ⟨h.live,h.priv,h.root,h.replays,h.modelReplay⟩

end Kernel.Proofs.Direct.UserMap
