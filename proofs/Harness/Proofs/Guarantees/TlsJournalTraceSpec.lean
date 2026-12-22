import Harness.Proofs.ProcessServiceCallsStages
import Harness.Proofs.ProcessTransportCursorCalls
import Harness.Proofs.ProcessTransportActiveSetup

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open Kernel.Spec.Machine (stackTop)
open JobChannel.Startup (Mapped)
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (Regular AtCall)
open _root_.Harness.Proofs.ServiceObservable (TlsPending)
open _root_.Harness.Spec.Headline (serviceUser mbedReturn)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def TlsTraceOnline : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {cfg : FilterConfig} {z : Socket}
    {peer : Peer} {s : Slot.CPU} {f : SecureForeign},
    ServiceTrace.Run r k t → i < t → Boundary r (i+1) s → Reach cfg z →
    InLibrary r k i (i+1) f → ¬ CallbackSite (stackTop (slotCpu r (i+1))) →
    z.phase = .online → Recv.NetworkAt s cfg z peer → Mapped ServiceElf.image s →
    ActiveSetup r k i →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) (i+1) t fun m =>
      ∃ y q u, i+1 < m ∧ Boundary r m u ∧ Reach cfg y ∧ y.phase = .online ∧
        Recv.NetworkAt u cfg y q ∧ y.prior = z.prior ∧ LibraryReturn f s u ∧
        TlsPending r i (m-1) ∧ mbedReturn (slotCpu r (i+1)) (slotCpu r m) ∧
        (∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)

def TlsTraceOffline : Prop :=
  ∀ {r : KernelRun} {k t i : Nat} {cfg : FilterConfig} {z : Socket}
    {s : Slot.CPU} {f : SecureForeign},
    ServiceTrace.Run r k t → i < t → Boundary r (i+1) s → Reach cfg z →
    InLibrary r k i (i+1) f → ¬ CallbackSite (stackTop (slotCpu r (i+1))) →
    WithoutBio f → Mapped ServiceElf.image s →
    ServiceTrace.Through (Regular r k t) (fun j => ¬ AtCall r j) (i+1) t fun m =>
      ∃ u, i+1 < m ∧ Boundary r m u ∧ SameTransport s u ∧ LibraryReturn f s u ∧
        TlsPending r i (m-1) ∧ mbedReturn (slotCpu r (i+1)) (slotCpu r m) ∧
        (∀ x, i < x → x < m → serviceUser r x = true → CallbackSite (slotCpu r x).RIP)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
