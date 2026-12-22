import Harness.Spec.Channel.Harness.Tools
import Kernel.Spec.PacketFilter

set_option autoImplicit false
namespace JobChannel.Network
open Kernel.Spec.PacketFilter

def fixture : FilterConfig where
  nextHopMac := ⟨0x52, 0x54, 0x00, 0xaa, 0xbb, 0xcc⟩
  nicMac := ⟨0x52, 0x54, 0x00, 0x12, 0x34, 0x56⟩
  localIpBe := 0x0a00020f
  providerIpBe := 0x0a000202
  providerPort := 8443

end JobChannel.Network
