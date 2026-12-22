import Harness.Proofs.ProcessTransportRecvLibrary
import Harness.Proofs.ProcessTransportRecvBoundary
import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ProcessTransportCursorDispatch

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.Headline (WireFromTls bioArguments)
open Kernel.Spec.PacketFilter
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {r : KernelRun} {k n t : Nat} {cfg : FilterConfig}
    {s entry : Slot.CPU} {z : Socket} {p : Peer} {vs : List Word}

theorem Recv.NetworkCalls.withClock (network : Recv.NetworkCalls r k t cfg)
    (cut : Horizon r k t) (view : ViewAt r k t) :
    Recv.Calls (physicalEnv r k t) r k t cfg :=
  ⟨network,fun call h => h.clockQuiet cut view (cut.dispatches view) call⟩

namespace RecvBlock

theorem physical (cut : Horizon r k t) (view : ViewAt r k t)
    (sim : Simulates r k t) (network : Recv.NetworkCalls r k t cfg)
    (link : Linked r k n t cfg z s) (online : z.phase = .online)
    (net : Recv.NetworkAt s cfg z p) (args : bioArguments entry s)
    (here : Http.Cpu.At s 0x1685) :
    WireFromTls r t ∨ ∃ m u z', n < m ∧ Linked r k m t cfg z' u ∧
      Completed s u cfg z z' ∧ NoSend r (k+n) (k+m) := by
  exact run cut sim (network.withClock cut view) link online net args here (link.backed view)

end RecvBlock
end JobChannel.HTTPS.Agent.ServiceElf.Transport
