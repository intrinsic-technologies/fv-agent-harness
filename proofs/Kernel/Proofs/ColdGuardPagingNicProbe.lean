import Kernel.Proofs.ColdGuardPagingNicFrame
import Kernel.Proofs.NicAdminProbeSchedule
import Kernel.Proofs.BootContinuationGuarded
import Kernel.Proofs.BootContinuationNicCheck

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Registry (nicFixed)
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i j : Nat} {a b c : PlatformState} {o : StepObs} {next p : Addr}
  {q : NicAdmin.Probe} {tag : Fin 32}

namespace NicAdmin

theorem ReadCheck.modelReplay (h : ReadCheck w e sig i b c o) :
    BootPair.ModelReplay w e sig i b := by
  rcases h with cpu | dma | load | bar
  · exact cpu.modelReplay
  · exact dma.modelReplay
  · exact load.modelReplay
  · exact bar.modelReplay

omit [Kernel.Proofs.NetworkConfig] in
theorem Probe.Kept.ofRegistry (hp : nicFixed w p) : Probe.Kept w p := by
  refine ⟨⟨hp.1,hp.2.1⟩,?_⟩
  have := hp.2.2.2
  unfold Window at *
  omega

end NicAdmin

end Kernel.Proofs.Direct
