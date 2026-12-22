import Harness.Proofs.WitnessRamCache
import Harness.Proofs.IrqView

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.BootInduct
open X86 X86.Machine X86.Helpers X86Proofs Harness.Spec.Runtime Low Device
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Execution Witness.Entry

namespace RamActive

private theorem loaded {w : InitialWorld} {env : PlatformEnv} {b : PlatformState}
    {art : KernelArtifact} {m : Ram} (h : bootStateWithRam art w env m = some b) :
    Registers b.cpu := by
  unfold bootStateWithRam at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem registers {w : InitialWorld} {env : PlatformEnv} {b : PlatformState}
    (boot : Booted large w env b) : Registers b.cpu :=
  loaded (art := large) (w := w) (env := env)
    (m := Boot.backing w.layout w.bootHandoff.byte) boot.2.2

theorem atStage {r : KernelRun} {k : Nat} (h : Registers (r.state k).cpu) :
    @RamActive (binding r k) (stage r k) := by
  apply of_registers r.boot.2.1.1
  unfold stage
  rw [before_eq]
  rcases r.signals k with _|(_|_) <;> exact ⟨h.cr0,h.pat,h.enable,h.ranges,h.masks⟩

theorem initial (r : KernelRun) : @RamActive (binding r 0) (stage r 0) :=
  atStage (registers r.boot)

end RamActive
end JobChannel.HTTPS.Agent.BootInduct
