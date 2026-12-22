import Kernel.Proofs.DmaRunRegions
import Kernel.Proofs.DmaRunGuards

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {cfg : Ena.Config} {m : Ram} {d : Ena.Device}
  {i : Ena.Input} {f : Option ByteArray}

theorem control_region (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : ControlTargets s i) :
    Regional w s (serviceControl s i) := by
  rw [NicBar.control_split]
  refine Regional.trans ((read_tagged s i targets.read).regional ?_) ?_
  · intro x cause ha
    rw [Dma.region,cause]
    exact .inr (.inl ha)
  refine Regional.trans ((acq_tagged _ i targets.admin).regional ?_) ?_
  · intro x cause ha
    rw [Dma.region,cause]
    exact .inr (.inr ha)
  rcases targets.event with regs | ⟨empty,no⟩
  · exact event_region _ i dma regs
  rw [NicBar.eventSuffix,NicBar.offerEvent_disabled _ _ no]
  simp only [NicBar.sendEvent,empty]
  exact .refl _

theorem prepare_region (dma : cfg.dma = c6iMetalLayout.nicDma)
    (bar : cfg.mmioBase = w.nicMmioBase) (targets : PrepareTargets cfg d m i) :
    Regional w (beginStep cfg d m) (prepareService cfg d m i (barEvents cfg m)) := by
  have cap := (capture_tagged cfg d m).bar bar
  have ctl := control_region (w := w) _ i dma targets.control
  have rx := deferred_region (w := w) _ i targets.rx
  exact cap.trans (ctl.trans (rx.trans ((repair_tagged _).bar bar)))

theorem TxSafe.regional (s : Kernel.Proofs.Checked.Ena.Step cfg m) (i : Ena.Input)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (tx : TxSafe s.nic) :
    Regional w s (serviceTx s i) := by
  rcases tx with layout | ⟨tail,pending⟩
  · exact transmit_region s i dma layout
  simp only [serviceTx,tail,completeTx,pending]
  exact .refl _

theorem Guards.confined (h : Guards cfg d m i) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (bar : cfg.mmioBase = w.nicMmioBase) (f : Option ByteArray) :
    ∀ x ∈ deviceJournal cfg d m f i, NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w x.addr ∧ Dma.region w x := by
  have front := prepare_region dma bar h.prepare
  have io : Regional w (beginStep cfg d m) (applyBar0Writes cfg d m i) :=
    front.trans (TxSafe.regional _ i dma h.tx)
  intro x hx
  suffices region : Dma.region w x from ⟨region_nic region,region⟩
  rcases List.mem_append.mp hx with pre | rx
  · exact (io x pre).resolve_left (by intro bad; cases bad)
  · exact async_region dma h.inputs.targets rx

end Kernel.Proofs.Direct.DmaRun
