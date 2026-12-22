import Harness.Proofs.ProcessServiceCallsClockProof

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem helperClock : ServiceTrace.HelperClockThrough :=
  ServiceTrace.helperClockThrough

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
