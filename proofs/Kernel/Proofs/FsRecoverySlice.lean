import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.ScheduleRunBootPick
import Kernel.Proofs.FxStateFrames

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes SameChannels Records)
open Kernel.Proofs.Direct.Schedule (OutsideSave)
open Kernel.Proofs.Direct.SlotModel.Schedule (offStack)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable {i j : Fin 16} {m n : Ram} {x y z : View} {target ret arg : Addr}
  {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {p : Addr}

theorem off_globals (h : TableBytes p) : ¬ Window 0x20d1f0 16 p := by
  unfold Window
  rcases h with (h|h) | ⟨q,h⟩ | ⟨j,h⟩ | ⟨r,h⟩
  all_goals first | omega | (unfold Window at h; omega)

theorem off_save (h : TableBytes p) (i : Fin 16) : OutsideSave i p := by
  refine ⟨Records.input (TableBytes.records h),?_⟩
  unfold FxState.Save.region Window
  rw [FxState.slot_nat]
  rcases h with (h|h) | ⟨q,h⟩ | ⟨j,h⟩ | ⟨r,h⟩
  all_goals first | omega | (unfold Window at h; omega)

theorem startup_bytes (h : TableBytes p) :
    Inputs p ∧ offStack p ∧ ¬ Window 0x20d1f0 4 p ∧ ¬ Window 0x20d1f8 4 p := by
  have high := (TableBytes.records h).2
  have away := off_globals h
  refine ⟨Records.input (TableBytes.records h),?_,?_,?_⟩
  · unfold offStack Window
    omega
  · unfold Window at away ⊢
    omega
  · unfold Window at away ⊢
    omega

theorem startup_fields (fr : Frame (fun p => Inputs p ∧ offStack p ∧
    ¬ Window 0x20d1f0 4 p ∧ ¬ Window 0x20d1f8 4 p) m n) : Frame TableBytes m n :=
  fr.mono fun _ hp => startup_bytes hp

theorem switch_bytes (h : TableBytes p) (i : Fin 16) :
    Inputs p ∧ ¬ Window 0x123fee0 104 p ∧ ¬ Window 0x20d1f0 4 p ∧ ¬ Window 0x20d1f8 4 p ∧
      ¬ FxState.Save.region i p := by
  have high := (TableBytes.records h).2
  have away := off_globals h
  have fp := off_save h i
  refine ⟨fp.1,?_,?_,?_,fp.2⟩ <;> unfold Window at away ⊢ <;> omega

theorem switch_fields (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fee0 104 p ∧ ¬ Window 0x20d1f0 4 p ∧
    ¬ Window 0x20d1f8 4 p ∧ ¬ FxState.Save.region i p) m n) : Frame TableBytes m n :=
  fr.mono fun _ hp => switch_bytes hp i

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
