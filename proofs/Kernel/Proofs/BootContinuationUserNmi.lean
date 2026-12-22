import Kernel.Proofs.BootContinuationProgress
import Kernel.Proofs.RunNmiUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.BootPair
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
  {start model b d c : PlatformState} {sig : SignalSchedule} {k : Nat}
  {slot : Fin 16} {I : Invariant} {o r : StepObs} {Z : Resume.Post}

theorem ReplayStep.single (edge : Edge tail sig k b c o)
    (step : ModelReplay w tail sig k b) (carry : Resume.Carries sig k b c)
    (post : Z (k+1) c) : Resume.Plan tail sig (ReplayStep w tail sig) k b Z := by
  let inv : Resume.Assertion Nat := fun n j a =>
    (n = 1 ∧ j = k ∧ a = b) ∨ (n = 0 ∧ j = k+1 ∧ a = c)
  refine .segment (G := fun _ _ => False) (Inv := inv) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) (a := 1) (.inl ⟨rfl,rfl,rfl⟩) ?_ ?_ id ?_ ?_
  · rintro n j x (⟨rfl,rfl,rfl⟩|⟨rfl,_,_⟩) more _
    · exact ⟨0,c,o,rfl,edge,step,.inr ⟨rfl,rfl,rfl⟩,carry⟩
    · exact (more rfl).elim
  · exact fun _ _ bad => bad.elim
  · intro a a' h
    change a' < a
    rw [h]
    exact Nat.lt_succ_self _
  · rintro n j x rfl (⟨bad,_,_⟩|⟨_,rfl,rfl⟩)
    · contradiction
    · exact post

theorem NextVisit.userNmi (trip : RunNmi.UserRoundTrip slot w tail sig k b d c o r)
    (after : Z (k+2) c) : NextVisit w tail sig Z k b := by
  refine ⟨trip.modelEnter,.inr ⟨d,o,trip.trip.enter,?_⟩⟩
  apply ReplayStep.single trip.trip.leave trip.modelLeave
  · exact fun p => (Resume.pending_raised _ _).mpr (.inl (trip.pending.mp p))
  · exact ⟨.inl ⟨trip.post.slot.user.cpl,by rw [trip.post.slot.active] <;> rfl⟩,after⟩

end Kernel.Proofs.Direct.BootPair
