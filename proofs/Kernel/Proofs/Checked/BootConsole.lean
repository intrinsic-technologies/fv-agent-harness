import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.BootConsoleStep
import Kernel.Spec.Guarantees.KernelImage
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Checked
open X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Elf Kernel.Spec.Layout Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

def BootConsolePolicy (pin : KernelArtifact) (d : Destination) : Prop :=
  KernelImage pin d ∧
  ∀ w env b₀, Booted pin w env b₀ →
    ∀ (sig : SignalSchedule) (n : Nat), CoveredPrefix env sig b₀ n →
      BootConsoleStep d w env (traceWith env sig b₀) (obsWith env sig b₀) n
        (CoveredPrefix env sig b₀ (n + 1))

def selectedBootConsolePolicy : Prop :=
  BootConsolePolicy Kernel.Proofs.selectedKernel Kernel.Proofs.selectedDestination

end Kernel.Proofs.Checked
