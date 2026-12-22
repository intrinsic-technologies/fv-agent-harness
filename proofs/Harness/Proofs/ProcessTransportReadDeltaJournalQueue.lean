import Harness.Proofs.ProcessTransportReadDeltaJournalQueueSpec

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem journalFreshOffer : JournalFreshOffer := by
  intro start r k n t cfg z p s session
  obtain ⟨input,reach,network⟩ :=
    freshNetworkOffer session.link.reach session.online session.network
  exact ⟨input,session.link.model reach,session.online,network⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
