import Kernel.Proofs.ProcessFileBytesReleaseSpec
import Kernel.Proofs.ProcessFileBytesSurvivors

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192

theorem Along.protectedRows {s : TraceStates} {i j : Nat} (along : Along s i j) :
    Protected s i j := by
  intro u live k lo hi
  apply (along u (.inr (.inr live)) k lo hi).mono
  intro p hp
  rcases hp with head | pages | pool
  · left
    left
    rw [inodeAddr_toNat u.isLt]
    unfold Window at head ⊢
    omega
  · left
    right
    rw [inodeAddr_toNat u.isLt]
    unfold Window at pages ⊢
    omega
  exact .inr pool

theorem releaseLaw : ReleaseLaw := by
  intro s l j _ along last fs
  exact ⟨last,along.protectedRows.backward fs⟩

theorem positionLaw : PositionLaw := by
  intro s k frame
  exact Preserves.step (frame.mono fun _ h => .inl (.inl h))
    (frame.mono fun _ h => .inr h)

end Kernel.Proofs.Direct.ProcessFileBytes
