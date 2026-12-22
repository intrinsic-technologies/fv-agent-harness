import Kernel.Proofs.ServiceReplayCapture
import Kernel.Proofs.ServiceReplayControl
import Kernel.Proofs.ServiceReplayTx
import Kernel.Proofs.DmaRunGuards

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {cfg : Config} {m : Ram} {d : Device} {i : Input}

theorem prepare (h : DmaRun.Guards cfg d m i) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    Kernel.Spec.Ena.prepareService cfg d m i (barEvents cfg m) =
      erase (prepareService cfg d m i (barEvents cfg m)) := by
  have initial := captureEq (d := d) dma h.inputs.sq
  dsimp only [Kernel.Spec.Ena.prepareService,prepareService]
  rw [initial,control _ _ dma h.prepare.control h.inputs.aq h.admin,finish _ _ dma h.prepare.rx]
  apply List.foldl_rel (r := fun x y => x = erase y) rfl
  rintro off ho _ s rfl
  have bound : off + 4 ≤ barSize := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [reg _ _ _ bound,eraseIte]
  rfl

theorem io (h : DmaRun.Guards cfg d m i) (dma : cfg.dma = c6iMetalLayout.nicDma) :
    Kernel.Spec.Ena.applyBar0Writes cfg d m i = erase (applyBar0Writes cfg d m i) := by
  dsimp only [Kernel.Spec.Ena.applyBar0Writes,applyBar0Writes]
  rw [prepare h dma,transmit _ _ dma h.tx h.inputs.tx]
  rfl

theorem atInput (h : DmaRun.Guards cfg d m i) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (f : Option ByteArray) : DmaRun.Replay cfg d m f i := by
  constructor
  · rw [io h dma]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [io h dma]
    dsimp only
    rw [nic,ram,async h.inputs.targets dma]
    exact ⟨rfl,rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.Service.Replay
