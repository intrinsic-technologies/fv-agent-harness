import Harness.Proofs.ProcessTransportBioGuest
import Harness.Proofs.ProcessTransportBioComplete
import Harness.Proofs.ProcessTransportCursorLibrary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {rest : Bytes} {f : SecureForeign}

theorem Arrival.guest {entry : Slot.CPU} (p : Horizon r k t) (view : ViewAt r k t)
    (prior : AtCut r k n cfg z) (online : z.phase = .online) (bound : k+n < t)
    (arrive : callbackEntry r (k+n) = true)
    (boundary : Boundary r (k+n+1) s)
    (args : bioArguments entry (slotCpu r (k+n+1)))
    (here : Http.Cpu.At s 0x1630) :
    Arrival r k (n+1) t cfg z s (callbackData r (k+n)) := by
  have link : Linked r k (n+1) t cfg (offer z (callbackData r (k+n))) s :=
    ⟨boundary,prior.callback p.frames bound online arrive,bound⟩
  have live := link.backed view
  obtain ⟨src,len⟩ := callbackSource arrive args
  have pr := boundary.projection
  have data := pr.source src
  rw [pr.regs 6 (by decide)] at data
  rw [pr.regs 2 (by decide)] at len
  exact ⟨.ofArgs (boundary.arguments args) here live data len,.backed live,online,link⟩

theorem Arrival.fromLibrary (link : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t)
    (pending : InLibrary r k i (k+n) f) (online : z.phase = .online)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (lt : k+n < t) (dest : Boundary r (k+n+1) u) (here : Http.Cpu.At u 0x1630) :
    SameTransport s u ∧ Arrival r k (n+1) t cfg z u (callbackData r (k+n)) := by
  obtain ⟨same,args,_⟩ := link.library p lib pending online lt dest outer (.inl here.ip)
  have arrive : serviceArrival r (k+n) ServiceSite.sendBlock = true :=
    arrival_iff.mpr ⟨serviceUser_iff.mpr link.user,serviceUser_iff.mpr dest.user,
      dest.rip.trans here.ip⟩
  have hit : callbackEntry r (k+n) = true := by
    rw [callbackEntry,arrive,Bool.true_and]
    exact pending.here
  exact ⟨same.trans dest.projection.transport,
    .guest p view link.toAtCut online lt hit dest args here⟩

theorem librarySend (link : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t)
    (pending : InLibrary r k i (k+n) f) (online : z.phase = .online)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (lt : k+n < t) (dest : Boundary r (k+n+1) u) (here : Http.Cpu.At u 0x1630)
    (sock : SocketAt s z) (remote : PeerAt s peer) (route : SendRoute s cfg)
    (input : Dead s ∨ z.q.pending ++ callbackData r (k+n) = callbackData r (k+n) ++ rest)
    (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    Result r k (n+1) t cfg (offer z (callbackData r (k+n))) u (callbackData r (k+n)) rest := by
  obtain ⟨same,entry⟩ := Arrival.fromLibrary link p view lib pending online outer lt dest here
  exact entry.complete (sock.preserve link.reach.tracked.valid.1 same) (remote.preserve same)
    (route.preserve same) (input.imp_left (fun dead => dead.preserve same)) p run view push poll

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
