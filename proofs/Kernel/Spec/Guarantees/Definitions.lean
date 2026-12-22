import Kernel.Spec.Guarantees.Destination
import Kernel.Spec.Platform

namespace Kernel.Spec.Guarantees.Definitions

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open Kernel.Spec.Guarantees

private def hexDigits (x n : Nat) : String :=
  String.ofList (((List.range n).reverse).map fun i =>
    let digit := x >>> (4 * i) &&& 15
    Char.ofNat (if digit < 10 then digit + 48 else digit + 87))

private def hexMac (m : MacAddr) : String :=
  String.join (m.toBytes.data.toList.map fun b => hexDigits b.toNat 2)

def Destination.portText (d : Destination) : String :=
  ":" ++ hexDigits d.peerPort.toNat 4

/-- Emitted by `kernel/src/console.c:metal_boot_report`: 280 ASCII bytes online, 228 offline. -/
def bootReport (d : Destination) (deviceMac : MacAddr) (hv online : Bool) (commands : Nat) :
    List Uart.Write :=
  let config : List Uart.Write :=
    [⟨3, 3, false⟩, ⟨1, 0, false⟩, ⟨3, 0x80, false⟩, ⟨0, 1, false⟩,
     ⟨1, 0, false⟩, ⟨3, 3, false⟩, ⟨2, 0xc7, false⟩, ⟨4, 3, false⟩]
  let text := "FV metal c6i hv=" ++ (if hv then "1" else "0") ++
    " RAM=1+252GiB modules=normalized\r\n" ++
    "PCI 2e:01.0 30:00.0 a8000000 a8004000 22fffd000000 c1:00.0 ea600000\r\n" ++
    "filter hex " ++ hexMac (if online then deviceMac else zeroMac) ++ " " ++ hexDigits d.localIp.toNat 8 ++
    " -> " ++ hexMac d.router ++ " " ++ hexDigits d.peerIp.toNat 8 ++ d.portText ++
    "\r\nENA submitted hex=" ++ hexDigits commands 2 ++
    (if online then " online link observed RX=32 SQ/CQ TX=0/0 RX=0/1 db=1040/1044" else " offline") ++
    "\r\nBOOT LOG END\r\n"
  config ++ text.toUTF8.data.toList.map fun b => ⟨0, b, true⟩

end Kernel.Spec.Guarantees.Definitions
