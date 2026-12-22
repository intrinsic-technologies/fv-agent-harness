import Kernel.Spec.Elf
import Kernel.Spec.PacketFilter

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees

/-- The service starts with a v1 header and the MAC at offset 1056.
The MAC is zero offline. All reserved bytes are zero. -/
def startPage (deviceMac : MacAddr) (online : Bool) : ByteArray :=
  let zeros := fun n => ByteArray.mk (Array.replicate n (0 : UInt8))
  littleEndianBytes 1 4 ++ zeros 1052 ++
    (if online then deviceMac else zeroMac).toBytes ++ zeros 3034

end Kernel.Spec.Guarantees.Definitions
