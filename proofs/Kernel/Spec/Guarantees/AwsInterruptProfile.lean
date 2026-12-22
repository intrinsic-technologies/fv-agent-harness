import Kernel.Spec.Guarantees.NmiFrame

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees

/-- NMI profile: 4 KiB IST2 stack at `0x0120_8000`, 2-step bound. -/
def awsInterruptProfile : InterruptProfile :=
  ⟨⟨0x01208000#64, 4096⟩, 2⟩

end Kernel.Spec.Guarantees.Definitions
