import Kernel.Proofs.RunNmiUser
import Kernel.Proofs.RunNmiKernelTrip
import Kernel.Proofs.LiveSamplePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16} {n : Bool}
variable {P : Check} {R : Resume.Post}

omit [Kernel.Proofs.NetworkConfig] in
theorem handlerPlan (h : Resume.RoundTrip w e sig k b d c o r)
    (pending : Resume.Pending c ↔ sig (k+1) = some .nmi)
    (ok : P (k+1) d c r) (post : R (k+2) c) :
    Resume.PlanCost e sig P 1 (k+1) d R := by
  refine Live.single (I := fun j a => j = k+1 ∧ a = d) (G := Resume.Eligible sig)
    ⟨rfl,rfl⟩ ?_ ?_
  · rintro j a _ _ ⟨rfl,rfl⟩ _
    exact ⟨c,r,h.leave,ok,post,fun event => (Resume.pending_raised _ _).mpr
      (.inl (pending.mp event))⟩
  · rintro j a _ _ ⟨rfl,rfl⟩ go
    exact (Resume.blocked h.block.2 go).elim

theorem UserRoundTrip.detour (h : UserRoundTrip i w e sig k b d c o r) :
    Resume.Detour e sig (RunEdge w e sig) k b (k+2) c :=
  h.trip.detour h.runEnter h.runLeave

end Kernel.Proofs.Direct.RunNmi
