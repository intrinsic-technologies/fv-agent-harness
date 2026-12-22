import Kernel.Proofs.DmaRunControlWrites
import Kernel.Proofs.DmaRunDataWrites
import Kernel.Proofs.DmaRunCapture

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {i : Ena.Input}

structure PrepareTargets (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) : Prop where
  control : ControlTargets (captureStep cfg d m) i
  rx : RxCqTarget (serviceControl (captureStep cfg d m) i).nic

def PrepareStore (a : Nat) : Prop :=
  BarStore a ∨ ControlStore a ∨ (0x1605000 ≤ a ∧ a < 0x1606000)

theorem PrepareStore.disjoint (p : Addr) (hp : PrepareStore p.toNat) : ¬ InputByte p := by
  unfold PrepareStore BarStore ControlStore at hp
  unfold InputByte
  omega

theorem prepare_writes (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : PrepareTargets cfg d m i) :
    WritesIn (beginStep cfg d m) (prepareService cfg d m i (barEvents cfg m)) PrepareStore := by
  let a := captureStep cfg d m
  let b := serviceControl a i
  have cap : WritesIn (beginStep cfg d m) a PrepareStore :=
    (capture_writes cfg d m).mono (fun _ ha => .inl ha)
  have ctl : WritesIn a b PrepareStore :=
    (control_writes a i dma targets.control).mono (fun _ ha => .inr (.inl ha))
  have rx : WritesIn b (finishRx b i) PrepareStore :=
    (deferred_writes b i targets.rx).mono (fun _ ha => .inr (.inr ha))
  exact cap.trans (ctl.trans (rx.trans ((repair_writes _).mono (fun _ ha => .inl ha))))

theorem prepare_inputs (dma : cfg.dma = c6iMetalLayout.nicDma) (targets : PrepareTargets cfg d m i) :
    JournalAway InputByte (prepareService cfg d m i (barEvents cfg m)).journal ∧
    Frame InputByte m (prepareService cfg d m i (barEvents cfg m)).ram := by
  have clean := (prepare_writes dma targets).away .nil PrepareStore.disjoint
  exact ⟨clean,clean.step⟩

end Kernel.Proofs.Direct.DmaRun
