import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorNetwork
import Harness.Proofs.ProcessTransportQueueProof
import Harness.Proofs.ServiceSecureSend

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (Edition)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def environment (r : KernelRun) (k t : Nat) : Secure.Environment Slot.Mem where
  syscall := (physicalEnv r k t).syscall
  external := fun f s u => f = .mbedtls_ssl_write ∧
    ∃ i j, k ≤ i ∧ i+1 < j ∧ j ≤ t ∧ Boundary r (i+1) s ∧ Boundary r j u ∧
      serviceArrival r i SecureForeign.mbedtls_ssl_write.pc = true ∧
      mbedArguments .mbedtls_ssl_write (slotCpu r (i+1)) ∧
      mbedReturn (slotCpu r (i+1)) (slotCpu r j) ∧
      mbedResult .mbedtls_ssl_write (slotCpu r (i+1)) (slotCpu r j)

def Run : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t ra : Nat} {cfg : FilterConfig} {z : Socket}
    {peer : Peer} {s : Slot.CPU} {xs : Bytes},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    Dispatches r k t → SendReturns r t → TlsLibraryContractAt r t → Main.bootKey r k ≠ none →
    Session r k n t cfg z peer s → QueueProof.Clear z s →
    ra ∈ [0x1bbb,0x1bca] → Secure.Point s 0x16fd 13 [pcAt ra] →
    ByteSource s (gpr s 7) xs → (gpr s 6).toNat = xs.length →
    (gpr s 7).toNat + xs.length ≤ 2^64 →
    ((stackPtr s).toNat ≤ (gpr s 7).toNat ∨
      (0x10016067c ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + xs.length ≤ 0x1013e7db0)) →
    WireFromTls r t ∨ ∃ m y q v ok, n < m ∧ Session r k m t cfg y q v ∧
      QueueProof.Eligible r k m y v ∧ (ok = true → QueueProof.Clear y v) ∧
      Secure.Sent (environment r k t) s v xs ok

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
