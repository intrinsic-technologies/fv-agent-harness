import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceSecureBlock

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.PacketFilter
open Kernel.Spec.Machine (stackPtr stackTop dword)
open JobChannel.Controller (Edition)
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open X86Proofs (ReadyToStep)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

structure LibraryChanges (f : SecureForeign) (s u : Slot.CPU) (top : Nat) : Prop where
  read : Secure.ReadDelta s u top
  ordinary : f ≠ .mbedtls_ssl_read → Secure.Delta s u top
  flags : Secure.SameFlags s u

structure LibraryReturn (f : SecureForeign) (s u : Slot.CPU) : Prop
    extends LibraryChanges f s u (stackPtr s).toNat where
  ready : ReadyToStep u
  back : mbedReturn s u
  result : mbedResult f s u

abbrev WithoutBio (f : SecureForeign) : Prop :=
  f ≠ .mbedtls_ssl_read ∧ f ≠ .mbedtls_ssl_write ∧
    f ≠ .mbedtls_ssl_handshake ∧ f ≠ .mbedtls_ssl_close_notify

def OfflineCalls : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {s : Slot.CPU} {f : SecureForeign},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → Linked r k (n+1) t cfg z s →
    InLibrary r k (k+n) (k+n+1) f → ¬ CallbackSite (stackTop (slotCpu r (k+n+1))) →
    WithoutBio f → WireFromTls r t ∨
      ∃ m u, n+1 < m ∧ Linked r k m t cfg z u ∧ SameTransport s u ∧
        NoSend r (k+n+1) (k+m) ∧ LibraryReturn f s u

def OnlineCalls : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t : Nat} {cfg : FilterConfig}
    {z : Socket} {p : Peer} {s : Slot.CPU} {f : SecureForeign},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t →
    ExecutesForms r t → SendReturns r t → Session r k (n+1) t cfg z p s →
    InLibrary r k (k+n) (k+n+1) f → ¬ CallbackSite (stackTop (slotCpu r (k+n+1))) →
    QueueProof.Eligible r k (n+1) z s →
    (f ≠ .mbedtls_ssl_close_notify → QueueProof.Clear z s) →
    JobChannel.Startup.Mapped ServiceElf.image s →
    WireFromTls r t ∨
      ∃ m y q u, n+1 < m ∧ Session r k m t cfg y q u ∧
        (f ≠ .mbedtls_ssl_close_notify → QueueProof.Eligible r k m y u) ∧
        y.prior = z.prior ∧ z.input <+: y.input ∧
        (Dead s → Dead u) ∧ LibraryReturn f s u ∧
        (f ≠ .mbedtls_ssl_close_notify → (mbedBioCapable f → 0 ≤ (dword u 0).toInt) →
          QueueProof.Clear y u)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
