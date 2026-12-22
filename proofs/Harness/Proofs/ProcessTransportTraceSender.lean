import Harness.Proofs.ProcessTransportProtectedEncoder
import Harness.Proofs.ProcessTransportTraceSegment
import Harness.Proofs.ProcessServiceCallsClockProof

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.ProcessScrub (CertQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

theorem protectedEncoder : ProtectedEncoder := by
  intro s d vs cfg stamp bs frame access route fields args room
  obtain ⟨u,q,w,_,writes,delta,rcv⟩ :=
    SendTrace.encode (n := d) frame access route fields args (by omega)
  exact ⟨u,q,w,.ofChange delta (.inr (.inr (by decide))) rcv,writes,route.keep delta (by decide),
    Http.Cpu.loadBefore delta Global.state 32 (by decide) (by decide),
    Http.Cpu.loadBefore delta Global.net_stats 64 (by decide) (by decide)⟩

theorem traceSendSegmentDepth (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) :
    TraceSendSegmentDepth :=
  traceSendOfEncoderDepth advanceSteps quiet protectedEncoder

theorem tracePushActiveDepth (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) :
    TracePushOnlineDepth :=
  tracePushOnlineDepth advanceSteps quiet (traceSendSegmentDepth advanceSteps quiet)

theorem traceSendSegment (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) : TraceSendSegment :=
  traceSendOfEncoder advanceSteps quiet protectedEncoder

theorem tracePushActive (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) : TracePushOnline :=
  TracePushOnlineDepth.forget (tracePushActiveDepth advanceSteps quiet)

theorem tracePushSkipped (advanceSteps : ServiceTrace.AdvanceThrough) (quiet : CertQuiet) : TracePushIdle :=
  tracePushIdle advanceSteps quiet stablePush

end JobChannel.HTTPS.Agent.ServiceElf.Transport
