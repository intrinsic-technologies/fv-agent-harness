import Harness.Proofs.Guarantees.SegmentSend
import Harness.Proofs.Guarantees.SegmentReceive

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open Kernel.Spec.Machine (stackPtr)
open Kernel.Spec.PacketFilter (FilterConfig)
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

theorem callback {r : KernelRun} {k t i m : Nat} {f : SecureForeign} {u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {p : Peer}
    (run : ServiceTrace.Run r k t) (lo : k ≤ m) (mt : m ≤ t)
    (dest : Boundary r m u) (reach : Reach cfg z) (online : z.phase = .online)
    (net : Recv.NetworkAt u cfg z p)
    (site : Http.Cpu.At u 0x1630 ∨ Http.Cpu.At u 0x1685)
    (args : bioArguments (slotCpu r (i+1)) (slotCpu r m)) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) m t fun l =>
      ∃ y q v, Boundary r l v ∧ Reach cfg y ∧ y.phase = .online ∧
        Recv.NetworkAt v cfg y q ∧ y.prior = z.prior ∧
        LibraryChanges f u v (stackPtr (slotCpu r (i+1))).toNat ∧ mbedCode v.RIP := by
  rcases site with send | recv
  · exact traceSend (i := i) (f := f) run lo mt dest reach online net args send
  · exact traceReceive (i := i) (f := f) run lo mt dest reach online net args recv

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
