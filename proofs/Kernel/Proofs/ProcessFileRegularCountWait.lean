import Kernel.Proofs.ProcessFileRegularCountRetry
import Kernel.Proofs.ProcessFilesDomainWait
import Kernel.Proofs.ProcessFileBlocksNetwork

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open SlotModel.Schedule (WakeOutside stateWord)
open SlotModel.SysTransition (waitState waitActual)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem blockedStore {i : Fin 16} {m n : Ram} (fr : Frame (WakeOutside i) m n)
    (run : stateWord m i = 1) (wait : stateWord n i = 2) : account m → account n :=
  switched fr ⟨fun _ => .inl run,fun _ => .inr wait⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
