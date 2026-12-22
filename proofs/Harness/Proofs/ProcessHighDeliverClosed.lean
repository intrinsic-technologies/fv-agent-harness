import Harness.Proofs.ProcessHighDeliver
import Harness.Proofs.HighResponseClosed
import Harness.Proofs.ProcessService.HighHistory
import Harness.Proofs.HighText

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine

theorem certDeliver : HighDeliver :=
  highDeliver Transport.certResponse Decode.highHistory highText

theorem certDeliverLocated : HighDeliverLocated :=
  highDeliverLocated Transport.certResponse Decode.highHistory highText

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
