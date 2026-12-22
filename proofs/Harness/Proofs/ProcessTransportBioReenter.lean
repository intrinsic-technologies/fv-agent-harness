import Harness.Proofs.ProcessTransportBioLibrary
import Harness.Proofs.ProcessTransportBioSample
import Harness.Proofs.ProcessTransportBioRejoin
import Harness.Proofs.ProcessTransportCursorPending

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
open _root_.Harness.Proofs.ServiceObservable (arrival_iff serviceUser_iff)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {i k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {rest : Bytes} {f : SecureForeign}

theorem libraryRoundTripFirst (link : Linked r k n t cfg z s) (p : Horizon r k t)
    (view : ViewAt r k t) (lib : TlsLibraryContractAt r t)
    (pending : InLibrary r k i (k+n) f) (online : z.phase = .online)
    (outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (lt : k+n < t) (dest : Boundary r (k+n+1) u) (here : Http.Cpu.At u 0x1630)
    (sock : SocketAt s z) (remote : PeerAt s peer) (route : SendRoute s cfg)
    (input : Dead s ∨ z.q.pending ++ callbackData r (k+n) = callbackData r (k+n) ++ rest)
    (run : Simulates r k t)
    (push : Callee r k t cfg 0xceb 0xc9f) (poll : Callee r k t cfg 0x75d 0xcbb) :
    WireFromTls r t ∨ ∃ m v z', n+1 < m ∧ Linked r k m t cfg z' v ∧
      NoSend r (k+n+1) (k+m) ∧ InLibrary r k i (k+m) f ∧
      mbedReturn (slotCpu r (k+n+1)) (slotCpu r (k+m)) ∧
      FirstExit r (k+n+1) (k+m) v ∧
      Completed (physicalEnv r k t) u v cfg (offer z (callbackData r (k+n))) z'
        (callbackData r (k+n)) rest := by
  rcases librarySend link p view lib pending online outer lt dest here sock remote route input run push poll
    with done | ⟨m,v,z',time,next,quiet,first,finish⟩
  · exact .inl done
  have args := (link.library p lib pending online lt dest outer (.inl here.ip)).2.1
  have ret := (finish.sampled dest next.toBoundary).1
  have back := (resumeInside args (.inl (dest.rip.trans here.ip)) ret).1
  exact .inr ⟨m,v,z',time,next,quiet,
    pending.throughCallback rfl (by omega) quiet outer back,ret,first,finish⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
