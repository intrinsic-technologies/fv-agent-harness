import Kernel.Proofs.EgressRunFetch
import Kernel.Proofs.DmaRunServiceWrites
import Kernel.Proofs.DmaRunAsyncFrame
import Kernel.Proofs.EgressRunCqRing

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {d : Ena.Device}

theorem CqKept.prepare (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : DmaRun.PrepareTargets cfg d m i) :
    Frame CqBytes m (prepared cfg d m i).ram := by
  apply (DmaRun.prepare_writes dma targets).frame
  intro p store
  unfold DmaRun.PrepareStore DmaRun.BarStore DmaRun.ControlStore at store
  unfold CqBytes Window
  omega

theorem CqKept.async (d : Ena.Device) (m : Ram) (f : Option ByteArray) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : RxPost.Targets cfg d) :
    Frame CqBytes m (deliverAsyncRx cfg d m f i).ram := by
  apply DmaRun.JournalAway.step
  intro w hw
  have store := DmaRun.async_writes dma targets hw
  unfold CqBytes Window
  omega

theorem CqRing.prepare (h : CqRing d m) (i : Ena.Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : DmaRun.PrepareTargets cfg d m i)
    (count : (prepared cfg d m i).nic.ctrl.txCompleted = d.ctrl.txCompleted) :
    CqRing (prepared cfg d m i).nic (prepared cfg d m i).ram :=
  (h.frame (CqKept.prepare d m i dma targets)).same count

theorem CqRing.async (h : CqRing d m) (f : Option ByteArray) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : RxPost.Targets cfg d) :
    let z := deliverAsyncRx cfg d m f i
    CqRing z.nic z.ram := by
  apply (h.frame (CqKept.async d m f i dma targets)).same
  exact congrArg (fun u => u.ctrl.txCompleted) (DmaRun.async_frame cfg d m f i).same

end Kernel.Proofs.Direct.EgressRun
