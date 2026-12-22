import Harness.Proofs.Guarantees.SegmentAdvance

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (TlsPending)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

private theorem noBio {f : SecureForeign} (offline : WithoutBio f) (cap : mbedBioCapable f) :
    False := by
  obtain ⟨read,write,handshake,close⟩ := offline
  exact cap.elim handshake (fun h => h.elim write (fun h => h.elim read close))

theorem offline : TlsTraceOffline := by
  intro r k t i cfg z s f run it start _ live outer without _
  rcases advance run it start live outer with cut |
    ⟨m,lo,mt,path,u,later,dest,ready,same,delta,region,out⟩
  · exact .inl cut
  rcases out with ⟨cap,_⟩ | ⟨back,result⟩
  · exact (noBio without cap).elim
  have frame := InvocationFrame.ofChanges (i := i) start dest delta ready back result
  have pending : TlsPending r i (m-1) := by
    intro x ix xm user ret
    have site := region x ix (by omega) user
    exact outer (ret.1 ▸ site)
  exact .inr ⟨m,lo,mt,path,u,later,dest,same,frame.returned start dest,pending,back,
    fun x ix xm => region x ix xm⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
