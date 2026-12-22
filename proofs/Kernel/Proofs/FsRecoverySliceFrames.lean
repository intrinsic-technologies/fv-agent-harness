import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.FsRecoverySlice
import Kernel.Proofs.FxStateLive
import Kernel.Proofs.ScheduleRunBasePlan

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry (roleBytes fileBytes)
open Kernel.Proofs.Direct.FsRun (Records ChannelEdge)
open Kernel.Proofs.Direct.Schedule (Control)
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

variable {i : Fin 16} {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {k : Nat} {sig : SignalSchedule} {o : StepObs}
  {p : Addr}

theorem role_records (hp : roleBytes p) : Records p := by
  obtain ⟨j,h⟩ := hp
  unfold Window at h
  unfold Records
  omega

theorem file_records (hp : fileBytes p) : Records p := by
  have := Registry.file_bounds hp
  unfold Records
  omega

theorem role_save (hp : roleBytes p) (i : Fin 16) : ¬ FxState.Save.region i p := by
  obtain ⟨j,h⟩ := hp
  unfold Window at h
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

theorem file_save (hp : fileBytes p) (i : Fin 16) : ¬ FxState.Save.region i p := by
  rcases hp with fd | hi
  · exact (off_save (p := p) (.inr (.inl fd)) i).2
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem save_records (save : FxState.SaveLive w e sig k b c o i) :
    Frame roleBytes b.cpu.external c.cpu.external ∧ Frame fileBytes b.cpu.external c.cpu.external :=
  ⟨save.frame.mono fun _ hp =>
      ⟨.inl (.inr (.inr (Records.input (role_records hp)))),role_save hp i⟩,
   save.frame.mono fun _ hp =>
      ⟨.inl (.inr (.inr (Records.input (file_records hp)))),file_save hp i⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
