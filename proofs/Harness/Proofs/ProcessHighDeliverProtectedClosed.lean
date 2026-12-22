import Harness.Proofs.ProcessHighDeliverProtected
import Harness.Proofs.HighResponseProtectedClosed
import Harness.Proofs.ProcessService.HighHistoryProtected
import Harness.Proofs.HighText

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine

theorem certProtectedDeliver : ProtectedDeliver :=
  protectedDeliver Transport.certProtectedResponse Decode.protectedHistory protectedText

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
