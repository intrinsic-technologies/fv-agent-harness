import Kernel.Proofs.DmaRunProgrammed
import Kernel.Proofs.NicExecFlagPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun (RegisterStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y : PlatformState} {k : Nat} {o : StepObs} {m : Ram}
  {pc : Addr} {v : BitVec 32} {off : Nat} {src : NicBar.Source}

namespace SetupStep

omit [Kernel.Proofs.NetworkConfig] in
theorem ofFrame (empty : o.mmioWrites = [])
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (fr : Frame (fun p => AcqArea p ∨ NicBar.ConfigBytes p) x.cpu.external m) :
    SetupStep e sig k x y o := by
  have boot : BootCheck e sig k x y o := .noEvents empty ret (fr.mono fun _ => Or.inl)
  exact ⟨boot,boot.1,m,ret,fr.mono fun _ => Or.inr⟩

theorem load (q : NicAdmin.LoadCheck w e sig k x y o) : SetupStep e sig k x y o := by
  rcases q with irq | ⟨_,_,wit⟩
  · exact .quiet irq.quiet
  exact ofFrame wit.tracked.quiet.2.2 wit.retired (.refl _)

theorem flag (q : NicExec.FlagStep w e sig pc v k x y o) : SetupStep e sig k x y o := by
  rcases q with irq | wit
  · exact .quiet irq.quiet
  refine ofFrame wit.tracked.quiet.2.2 wit.retired ((NicExec.flagKeep _ _).mono ?_)
  intro p hp
  change Window 0x1602000 2048 p ∨ NicBar.ConfigBytes p at hp
  unfold NicBar.ConfigBytes Window at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem replay (empty : o.mmioWrites = []) (log : MacLog.Replays e (raiseSignal (sig k) x))
    (miss : ∀ p u, (p,u) ∈ storesAt e (raiseSignal (sig k) x) →
      ¬ (AcqArea p ∨ NicBar.ConfigBytes p)) : SetupStep e sig k x y o := by
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame log miss
  exact ofFrame empty ret fr

end SetupStep
end Kernel.Proofs.Direct.DmaRun
