import Kernel.Spec.Guarantees.Destination
import Kernel.Spec.Statement

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- `bootLayoutReserved` is an unused layout ABI field. IDT vector 2 is the NMI. -/
def KernelImage (pin : KernelArtifact) (d : Destination) : Prop :=
  let lm := KernelLinkMap.pinned
  pin.layout = c6iMetalLayout ∧ pin.netCfg = d.filter ∧
  pin.kernelEntryRip = lm.kernelEntryPc ∧
  pin.bootHaltRip = lm.bootHaltPc ∧
  pin.bootMbMagicAddr = lm.bootMbMagicAddr ∧
  pin.bootMbInfoAddr = lm.bootMbInfoAddr ∧
  pin.idtEntries 2 = lm.nmiIretqPc ∧
  ∃ ram, loadElf64 pin.kernelBytes c6iMetalLayout.kernelCode {} = some (ram, lm.elfEntryPc) ∧
    ramReadU64 ram lm.bootLayoutReserved = 0xfe000000#64 ∧
    ramReadBytes ram lm.filterReservedZeroAddr 24 = littleEndianBytes 0 24 ∧
    ramReadBytes ram lm.filterCfgAddr 24 = d.bytes ∧
    ramReadU64 ram lm.tscMhzAddr = 2900#64

end Kernel.Spec.Guarantees.Definitions
