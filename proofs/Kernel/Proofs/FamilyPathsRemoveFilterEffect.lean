import Kernel.Proofs.FamilyPathsRemoveEffects
import Kernel.Proofs.FamilyPathsReturnFilter

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs (inodeAddr_bounds)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem Change.effectF {m n : Ram} {j : Nat} {s : Addr} (h : Change j s m n)
    (hi : j < 256) (room : Room s) : PathEffectF m n := by
  have := inodeAddr_bounds hi
  have := room.1
  refine ⟨h.effect,h.frame.mono ?_⟩
  intro p hp
  unfold Window at hp
  unfold Untouched Window
  omega

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove
