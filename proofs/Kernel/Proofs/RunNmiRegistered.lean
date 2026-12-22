import Kernel.Proofs.RunNmiKernelTrip
import Kernel.Proofs.RunNmiUser
import Kernel.Proofs.RunServiceRuntime
import Kernel.Proofs.EgressRunRegisters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open EgressRun (RegisterStep Registered)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000

variable {b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16} {n : Bool}

omit [Kernel.Proofs.NetworkConfig] in
theorem registerSteps (trip : Resume.RoundTrip w e sig k b d c o r)
    (first : MacLog.Replays e (raiseSignal (sig k) b))
    (second : MacLog.Replays e (raiseSignal (sig (k+1)) d)) :
    RegisterStep e sig k b d o ∧ RegisterStep e sig (k+1) d c r := by
  refine ⟨⟨?_,RunService.cpu_frame first ?_⟩,⟨?_,RunService.cpu_frame second ?_⟩⟩
  · rw [trip.delivery.quiet.2.2]
    intro _ bad
    contradiction
  · intro p v mem config
    have frame := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) trip.delivery.stores p v mem
    rw [InterruptFrame.inside] at frame
    unfold NicBar.ConfigBytes Window at config
    omega
  · rw [trip.restore.quiet.2.2]
    intro _ bad
    contradiction
  · rw [trip.restore.stores]
    intro _ _ bad
    contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem registered (trip : Resume.RoundTrip w e sig k b d c o r)
    (first : MacLog.Replays e (raiseSignal (sig k) b))
    (second : MacLog.Replays e (raiseSignal (sig (k+1)) d))
    (h : Registered b) : Registered d ∧ Registered c := by
  obtain ⟨save,restore⟩ := registerSteps trip first second
  have mid := h.edge trip.enter save
  exact ⟨mid,mid.edge trip.leave restore⟩

theorem UserRoundTrip.registered (p : UserRoundTrip i w e sig k b d c o r)
    (h : Registered b) : Registered d ∧ Registered c :=
  RunNmi.registered p.trip p.enterReplays p.leaveReplays h

end Kernel.Proofs.Direct.RunNmi
