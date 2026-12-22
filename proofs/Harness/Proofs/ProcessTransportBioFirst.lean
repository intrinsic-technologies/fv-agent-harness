import Harness.Proofs.ProcessTransportBioFirstSpec
import Harness.Proofs.ProcessTransportBioReenter

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem Session.sendFirst : SendFirst := by
  intro r i k n t s u cfg z peer rest f session p view lib pending outer lt dest here input run push poll
  have net := session.network
  rcases libraryRoundTripFirst session.link p view lib pending session.online outer lt dest here
      net.sock net.peer net.route input run push poll with
    done | ⟨m,v,z',time,next,quiet,inside,back,first,finish⟩
  · exact .inl done
  obtain ⟨peer',remote⟩ := finish.remote
  refine .inr ⟨m,z',peer',v,time,⟨next,finish.online,finish.socket,remote,finish.route,
    .backed (next.backed view)⟩,quiet,inside,back,finish,?_,
    fun live => (first live).below⟩
  intro dead
  have same := (session.link.libraryGuest p lib pending session.online lt dest outer (.inl here.ip)).1
  obtain ⟨stopped,eq,still⟩ := finish.dead (dead.preserve same)
  exact ⟨stopped,eq,same.trans still⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
