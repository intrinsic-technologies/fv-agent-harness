import Kernel.Spec.GrubBoot.Preparation
import Kernel.Spec.Guarantees.KernelImage

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- Covers `long_entry` `0x2001da` to `kernel_entry` `0x208000`.

Not claimed. Trusts GRUB Multiboot1 loading, the 32-bit `_start32` bootstrap prior to
`long_entry`, the firmware memory-type registers read on one physical AWS `c6i.metal` host by
our read-only boot probe (hosts with different firmware values are outside every statement),
single-CPU execution, and unmodeled platform preconditions: no host `SMRR`/`PRMRR` protected
range overlapping kernel, DMA, MMIO, or user memory, no overlapping PCI decoders, no prior
pending DMA, and a 2900 MHz invariant TSC. -/
def BootPreparation (pin : KernelArtifact) (d : Destination) : Prop :=
  KernelImage pin d ∧ GrubBoot.Preparation pin

end Kernel.Spec.Guarantees.Definitions
