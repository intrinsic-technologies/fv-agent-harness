import Kernel.Proofs.FsRecoverySliceFrames
import Kernel.Proofs.RegistryNmi

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry (roleBytes fileBytes ChannelFrame)
open Kernel.Proofs.Direct.FsRun (Records ChannelEdge ChannelPath Channels Owners)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleStep)
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

variable {m n : Ram} {i : Fin 16} {p : Addr}
  {w : InitialWorld} {e : PlatformEnv} {b c d start : PlatformState}
  {k : Nat} {sig : SignalSchedule} {o r : StepObs}

theorem registry_bounds (hp : roleBytes p ∨ fileBytes p) :
    0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
  rcases hp with ⟨j,h⟩ | files
  · unfold Window at h
    omega
  exact Registry.file_bounds files

theorem registry_change (hp : roleBytes p ∨ fileBytes p) (i : Fin 16) :
    Inputs p ∧ ¬ Window 0x123fee0 104 p ∧ ¬ Window 0x20d1f0 4 p ∧
      ¬ Window 0x20d1f8 4 p ∧ ¬ FxState.Save.region i p := by
  have := registry_bounds hp
  refine ⟨Records.input ⟨by omega,by omega⟩,?_,?_,?_,
    hp.elim (fun h => role_save h i) (fun h => file_save h i)⟩ <;> unfold Window <;> omega

theorem switch_registry (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fee0 104 p ∧
    ¬ Window 0x20d1f0 4 p ∧ ¬ Window 0x20d1f8 4 p ∧ ¬ FxState.Save.region i p) m n) :
    Frame roleBytes m n ∧ Frame fileBytes m n :=
  ⟨fr.mono fun _ h => registry_change (.inl h) i,fr.mono fun _ h => registry_change (.inr h) i⟩

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Slice
