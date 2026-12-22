import Kernel.Proofs.EgressRunRegisterStep
import Kernel.Proofs.TrapLandingChecks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open NicBar (ConfigBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {x y : PlatformState} {o : StepObs} {p : Addr} {v : UInt8}

private theorem trap_miss (check : SlotModel.Trap.Checked w e sig k x y o)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) x)) : ¬ ConfigBytes p := by
  intro hp
  unfold ConfigBytes Window at hp
  rcases check with irq | ⟨_,ret⟩
  · cases irq with
    | enter pause =>
      have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
        (by decide) (by decide) pause.trip.delivery.stores p v mem
      rw [InterruptFrame.inside] at hit
      omega
    | leave pause =>
      rw [pause.trip.restore.stores] at mem
      contradiction
  · obtain ⟨_,issue,_⟩ := ret.bus
    rw [issue.log] at mem
    rcases issue.allowed.dest mem with inSlot | ist
    · have := inSlot.bounds
      omega
    · unfold SlotModel.Trap.Ist at ist
      omega

theorem RegisterStep.trap (check : SlotModel.Trap.Checked w e sig k x y o) :
    RegisterStep e sig k x y o := by
  refine ⟨?_,RunService.cpu_frame check.replays (fun _ _ => trap_miss check)⟩
  rw [check.live.quiet.2.2]
  intro _ hit
  contradiction

theorem RegisterStep.landing (check : SlotModel.TrapLanding.UserStep w e sig k x y o) :
    RegisterStep e sig k x y o := by
  refine ⟨?_,RunService.cpu_frame check.replays ?_⟩
  · rw [check.live.quiet.2.2]
    intro _ hit
    contradiction
  · intro a u mem
    rcases check with t | ⟨mask,_,t⟩
    · exact trap_miss t mem
    · rw [(mask.raise (sig k)).stores,← SlotModel.TrapLanding.normalize_raise] at mem
      exact trap_miss t mem

theorem RegisterStep.debug (check : SlotModel.TrapLanding.Debug.Step w e sig k x y o) :
    RegisterStep e sig k x y o := by
  rcases check with t | ⟨_,_,r⟩
  · exact .trap t
  · refine ⟨?_,_,r.iret.bus.ram,?_⟩
    · rw [r.tracked.quiet.2.2]
      intro _ hit
      contradiction
    · change Frame ConfigBytes x.cpu.external (raiseSignal (sig k) x).cpu.external
      rw [(raised_fields _ _).2.2.2.2.1]
      exact .refl _

end Kernel.Proofs.Direct.EgressRun
