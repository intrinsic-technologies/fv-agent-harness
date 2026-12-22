import Kernel.Spec.Elf
import Kernel.Spec.PacketFilter

namespace Kernel.Spec.Guarantees.Definitions
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees

/-- IPv4 addresses are stored in host-integer big-endian byte order matching `PacketFilter`. -/
structure Destination where
  router  : MacAddr
  localIp : UInt32
  peerIp  : UInt32
  peerPort : UInt16

/-- The hardware MAC is adopted at boot from ENA. -/
def Destination.filter (d : Destination) : FilterConfig :=
  ⟨d.router, zeroMac, d.localIp, d.peerIp, d.peerPort⟩

/-- TEST-NET-3 addresses; never a production destination. -/
def testDestination : Destination :=
  ⟨⟨2, 0, 0, 3, 0, 2⟩, 0x0a21000a, 0xcb00712a, 443⟩

/-- The in-memory C `struct filter_cfg`. -/
def Destination.bytes (d : Destination) : ByteArray :=
  d.router.toBytes ++ zeroMac.toBytes ++ littleEndianBytes d.localIp.toNat 4 ++
  littleEndianBytes d.peerIp.toNat 4 ++ littleEndianBytes d.peerPort.toNat 2 ++ littleEndianBytes 0 2

end Kernel.Spec.Guarantees.Definitions
