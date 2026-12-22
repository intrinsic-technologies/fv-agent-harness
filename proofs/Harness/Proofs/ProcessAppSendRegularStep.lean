import Harness.Proofs.ProcessAppSendRegularPath

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open _root_.Harness.Proofs.ProcessScrub (ServiceCallThrough Regular AtCall)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem regularStep (one : ServiceCallThrough) : RegularStep := by
  intro r k i t s u run ki it here edge low write target last
  exact one run.horizon run.view run.forms edge target write low ki it here last

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
