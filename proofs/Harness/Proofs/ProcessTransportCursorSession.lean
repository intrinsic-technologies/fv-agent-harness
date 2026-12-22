import Harness.Proofs.ProcessTransportCursorPending
import Harness.Proofs.ProcessTransportCursorStart
import Harness.Proofs.ProcessTransportBioProjection
import Harness.Proofs.ProcessTransportRecvBoundary
import Harness.Proofs.ProcessTransportRecvData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Guarantees Kernel.Spec.PacketFilter Kernel.Spec.Execution
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.Machine (stackTop)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {i j k n m t : Nat} {f : SecureForeign} {s u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

theorem Recv.NetworkAt.preserve (net : Recv.NetworkAt s cfg z peer)
    (reach : Reach cfg z) (same : SameTransport s u) (access : GlobalAccess u) :
    Recv.NetworkAt u cfg z peer :=
  ⟨net.sock.preserve reach.tracked.valid.1 same,net.peer.preserve same,
    net.route.preserve same,access⟩

structure Session (r : KernelRun) (k n t : Nat) (cfg : FilterConfig)
    (z : Socket) (peer : Peer) (s : Slot.CPU) : Prop where
  link : Linked r k n t cfg z s
  online : z.phase = .online
  network : Recv.NetworkAt s cfg z peer

theorem Session.preserve (h : Session r k n t cfg z peer s)
    (view : ViewAt r k t) (link : Linked r k m t cfg z u) (same : SameTransport s u) :
    Session r k m t cfg z peer u :=
  ⟨link,h.online,h.network.preserve link.reach same (.backed (link.backed view))⟩

theorem Session.callback (h : Session r k n t cfg z peer s) {bs : Bytes}
    (view : ViewAt r k t) (link : Linked r k m t cfg (offer z bs) u)
    (same : SameTransport s u) : Session r k m t cfg (offer z bs) peer u := by
  have net := h.network.preserve h.link.reach same (.backed (link.backed view))
  exact ⟨link,h.online,net.sock.observed bs,net.peer,net.route,net.access⟩

theorem Session.library (h : Session r k n t cfg z peer s) (p : Horizon r k t)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t) (pending : InLibrary r k i (k+n) f)
    (lt : k+n < t) (dest : Boundary r (k+n+1) u)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (dst : u.RIP = pcAt ServiceSite.sendBlock ∨ u.RIP = pcAt ServiceSite.receiveBlock) :
    SameTransport s u ∧ (Dead s → Dead u) ∧ bioArguments (slotCpu r (i+1)) (Slot.cpu r (k+n+1)) ∧
    ((NoSend r (k+n) (k+n+1) ∧ Session r k (n+1) t cfg z peer u) ∨
      (callbackEntry r (k+n) = true ∧
        Session r k (n+1) t cfg (offer z (callbackData r (k+n))) peer u)) := by
  obtain ⟨same,args,step⟩ := h.link.libraryGuest p lib pending h.online lt dest outer dst
  refine ⟨same,fun dead => dead.preserve same,args,?_⟩
  rcases step with ⟨quiet,link⟩ | ⟨entry,link⟩
  · exact .inl ⟨quiet,h.preserve view link same⟩
  · exact .inr ⟨entry,h.callback view link same⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport
