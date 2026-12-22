import Kernel.Proofs.HighCertJournal
import Kernel.Proofs.RunServiceCpuFrame
import Kernel.Proofs.HighCertTrapSecure
import Kernel.Proofs.EgressRunRegisterTrap

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun (Registered RegisterStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j : Nat} {b c : PlatformState} {o : StepObs} {p : Addr}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {t : BusCpu} {eff : Effect}

private theorem config_bounds (hp : NicBar.ConfigBytes p) :
    0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000 := by
  unfold NicBar.ConfigBytes Window at hp
  omega

private theorem config_frame (hp : NicBar.ConfigBytes p) :
    ¬ NmiFrameBytes awsInterruptProfile p := by
  have := config_bounds hp
  rw [InterruptFrame.inside]
  omega

namespace HighCert

theorem Target.config (hw : valid w) (hp : NicBar.ConfigBytes p) : ¬ Target p := by
  have bar := config_bounds hp
  rintro ((work|dma)|high)
  · apply Workspace.device hw _ work
    unfold NicMemory
    rw [nic_addr hw]
    exact Or.inr bar
  · unfold Dma at dma
    omega
  · omega

end HighCert

namespace SlotModel.HighCert

theorem Target.config (hp : NicBar.ConfigBytes p) : ¬ Target p := by
  have := config_bounds hp
  rintro ((work|dma)|high)
  · have := work.bounds
    omega
  · unfold Direct.HighCert.Dma at dma
    omega
  · omega

private theorem issued_config (hit : Issued J e (raiseSignal (sig i) b) t eff) :
    ∃ r, retiredMemory e (raiseSignal (sig i) b) = some r ∧
      Frame NicBar.ConfigBytes b.cpu.external r := by
  have fr := hit.frame
  rw [(raised_fields _ _).2.2.2.2.1] at fr
  exact ⟨_,hit.uniform.1.ram,fr.mono fun _ hp => Target.config hp⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Trace.registerStep (step : Trace D J w e sig i b c o) : RegisterStep e sig i b c o := by
  constructor
  · rw [step.quiet.1.2.2]
    intro _ mem
    contradiction
  have log := step.replays
  cases step with
  | issue issue => obtain ⟨_,hit,_⟩ := issue.bus; exact issued_config hit
  | enter _ _ pause =>
    apply RunService.cpu_frame log
    exact fun p v mem hp => config_frame hp (pause.saved p v mem)
  | leave _ _ pause =>
    apply RunService.cpu_frame log
    rw [pause.trip.restore.stores]
    intro _ _ mem
    contradiction

theorem TrapSecure.registerStep (step : TrapSecure D J w e sig i b c o) :
    RegisterStep e sig i b c o := by
  cases step with
  | issue issue live =>
    obtain ⟨_,hit,_⟩ := issue.bus
    refine ⟨?_,issued_config hit⟩
    rw [live.quiet.2.2]
    intro _ mem
    contradiction
  | pause tick => exact .trap (.inl tick)

theorem KernelSecure.registerStep (step : KernelSecure D J w e sig i b c o) :
    RegisterStep e sig i b c o := step.kernel.trace.registerStep

end SlotModel.HighCert
end Kernel.Proofs.Direct
