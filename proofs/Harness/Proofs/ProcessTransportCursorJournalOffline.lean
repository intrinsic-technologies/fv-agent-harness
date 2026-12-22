import Harness.Proofs.ProcessTransportReadDeltaFrame
import Harness.Proofs.ProcessTransportCursorJournalCalls
import Harness.Proofs.ProcessTransportReadDeltaJournalAdvance

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open _root_.Harness.Spec.Headline
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem journalOfflineCalls (advance : JournalAdvance) : JournalOfflineCalls := by
  intro r ed k n t cfg z s f pin cut view lib forms initial pending outer without
  have excluded : ¬ mbedBioCapable f := by
    rintro (handshake | write | read | close)
    · exact without.2.2.1 handshake
    · exact without.2.1 write
    · exact without.1 read
    · exact without.2.2.2 close
  cases advance pin cut view lib forms initial pending outer (fun h => (excluded h).elim) with
  | cut quiet calls => exact .inl ⟨quiet,calls⟩
  | @returned m v later link same changes ready back result resume calls =>
    have frame := InvocationFrame.ofChanges (i := k+n) initial.toBoundary link.toBoundary
      changes ready back result
    exact .inr ⟨m,v,later,link,same,frame.returned initial.toBoundary link.toBoundary,resume,calls⟩
  | bio _ _ capable _ _ _ _ _ => exact (excluded capable).elim

end JobChannel.HTTPS.Agent.ServiceElf.Transport
