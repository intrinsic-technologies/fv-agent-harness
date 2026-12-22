import Harness.Proofs.ProcessTransportFormAckSpec
import Harness.Proofs.ProcessTransportFormAck

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

theorem ackFormsOf (steps : AckSteps) (helpers : AckHelpers) : AckForms := by
  intro r k t p view
  exact ackSites steps helpers p view

end JobChannel.HTTPS.Agent.ServiceElf.Transport
