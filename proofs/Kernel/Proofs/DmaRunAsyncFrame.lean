import Kernel.Proofs.DmaRunFinish
import Kernel.Proofs.RunServiceAsync

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
set_option autoImplicit false

theorem async_frame (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (f : Option ByteArray)
    (i : Ena.Input) : RxFrame d (deliverAsyncRx cfg d m f i).nic := by
  have h := RunService.async cfg d m f i
  have eq := congrArg core h.other
  refine ⟨eq,?_⟩
  intro q hq
  obtain ⟨j,_,hj⟩ := h.queue q hq
  exact ⟨j,hj⟩

end Kernel.Proofs.Direct.DmaRun
