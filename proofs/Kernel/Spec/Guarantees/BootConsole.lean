import Kernel.Spec.Guarantees.BootConsoleStep
import Kernel.Spec.Guarantees.KernelImage

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- Not claimed: that the report is complete at `FirstUser`, or a cap on silent UART status
polls. -/
def BootConsolePolicy (pin : KernelArtifact) (d : Destination) : Prop :=
  KernelImage pin d ∧
  ∀ w env b₀, Booted pin w env b₀ →
    ∀ (sig : SignalSchedule) (n : Nat), CoveredPrefix env sig b₀ n →
      BootConsoleStep d w env (traceWith env sig b₀) (obsWith env sig b₀) n
        (CoveredPrefix env sig b₀ (n + 1))

end Kernel.Spec.Guarantees.Definitions
