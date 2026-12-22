import Harness.Proofs.ProcessTransportBioComplete
import Harness.Proofs.ProcessTransportCursorSession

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

def SendFirst : Prop :=
  ∀ {r : KernelRun} {i k n t : Nat} {s u : Slot.CPU} {cfg : FilterConfig}
    {z : Socket} {peer : Peer} {rest : Bytes} {f : SecureForeign}
    (_session : Session r k n t cfg z peer s) (_p : Horizon r k t)
    (_view : ViewAt r k t) (_lib : TlsLibraryContractAt r t)
    (_pending : InLibrary r k i (k+n) f)
    (_outer : ¬ CallbackSite (stackTop (slotCpu r (i+1))))
    (_lt : k+n < t) (_dest : Boundary r (k+n+1) u) (_here : Http.Cpu.At u 0x1630)
    (_input : Dead s ∨ z.q.pending ++ callbackData r (k+n) = callbackData r (k+n) ++ rest)
    (_run : Simulates r k t)
    (_push : Callee r k t cfg 0xceb 0xc9f) (_poll : Callee r k t cfg 0x75d 0xcbb),
    WireFromTls r t ∨ ∃ m z' peer' v, n+1 < m ∧ Session r k m t cfg z' peer' v ∧
      NoSend r (k+n+1) (k+m) ∧ InLibrary r k i (k+m) f ∧
      mbedReturn (slotCpu r (k+n+1)) (slotCpu r (k+m)) ∧
      Completed (physicalEnv r k t) u v cfg (offer z (callbackData r (k+n))) z'
        (callbackData r (k+n)) rest ∧
      (Dead s → Dead v ∧ z' = offer z (callbackData r (k+n)) ∧ SameTransport s v) ∧
      (¬ Dead v →
        ∀ j, k+n+1 ≤ j → j < k+m → serviceUser r j = true → ¬ mbedCode (r.state j).cpu.RIP)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
