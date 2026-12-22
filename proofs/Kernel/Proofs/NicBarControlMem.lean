import Kernel.Proofs.RunServiceRam
import Kernel.Proofs.NicBarControlWords
import Kernel.Proofs.DmaRunServiceWrites

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m : Ram} {a : Addr}

theorem ControlMem.noRx (hp : ControlMem a) : ¬ RunService.RxRegion a := by
  unfold ControlMem ConfigBytes EventPage Window at hp
  unfold RunService.RxRegion
  omega

theorem control_finish (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input) (_dma : cfg.dma = c6iMetalLayout.nicDma)
    (layout : DmaRun.RxCqTarget s.nic) :
    Frame ControlMem s.ram (finishRx s i).ram :=
  (DmaRun.deferred_writes s i layout).frame fun _ hit hp => hp.noRx (.inl hit)

theorem control_async (d : Ena.Device) (m : Ram) (f : Option ByteArray) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : RxPost.Targets cfg d) :
    Frame ControlMem m (deliverAsyncRx cfg d m f i).ram := by
  let t := deliverAsyncRx cfg d m f i
  have away : DmaRun.JournalAway ControlMem t.journal := by
    intro w hw hp
    exact hp.noRx (DmaRun.async_writes (m := m) (f := f) (i := i) dma targets hw)
  rw [← t.replayed]
  exact away.replay m

end Kernel.Proofs.Direct.NicBar
