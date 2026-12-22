import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.Common

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false

def InterruptSafety (art : KernelArtifact) : Prop :=
  ∀ (w : InitialWorld) (env : PlatformEnv),
    w.ValidFor art.layout art.netCfg →
    EnvValid art.layout env →
    ∃ b₀, bootState art w env = some b₀ ∧
      ∀ (sig : SignalSchedule),
        BoundarySafety env sig b₀ ∧
        (∀ k : Nat, CoveredPrefix env sig b₀ k →
          (traceWith env sig b₀ k).cpu.CPL = 0 →
          Ring0StepSafe env (steppedWith env sig b₀ k))

theorem InterruptSafety.boundary {art : KernelArtifact} (h : InterruptSafety art)
    {w : InitialWorld} {env : PlatformEnv} {b : PlatformState} (hb : Booted art w env b)
    (sig : SignalSchedule) : BoundarySafety env sig b := by
  obtain ⟨b', hboot, hall⟩ := h w env hb.1 hb.2.1
  have he := Option.some.inj (hboot.symm.trans hb.2.2)
  exact he ▸ (hall sig).1

end Kernel.Proofs.Checked
