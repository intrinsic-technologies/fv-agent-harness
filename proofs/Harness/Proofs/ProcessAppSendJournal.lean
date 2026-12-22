import Harness.Proofs.ProcessAppSendRun
import Harness.Proofs.Guarantees.AuthorizeSend
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend

open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Spec.ServiceSecurity (setupOrder confirmation)
open _root_.Harness.Proofs.ServiceObservable (SendCut PaidWrites)
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (Edition)
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def Recorded (r : KernelRun) (k m start : Nat) (earlier : List TlsExchange)
    (x : TlsExchange) (xs : Bytes) (ok : Bool) : Prop :=
  ∃ ws : List TlsWrite, tlsAttempts r k m = earlier ++ [{x with writes := ws.reverse ++ x.writes}] ∧
    SendCut r start xs ws ∧ (ok = true → PaidWrites r start xs ws [])

def JournalRun : Prop :=
  ∀ {r : KernelRun} {ed : Edition} {k n t ra : Nat} {cfg : FilterConfig} {z : Socket}
    {peer : Peer} {s : Slot.CPU} {xs : Bytes} {start : Nat}
    {earlier : List TlsExchange} {x : TlsExchange},
    PinnedRun r ed → Horizon r k t → ViewAt r k t → TlsLibraryContractAt r t → ExecutesForms r t →
    Main.bootKey r k ≠ none → JournalSession (k+n) r k n t cfg z peer s →
    ra ∈ [0x1bbb,0x1bca] → Secure.Point s 0x16fd 13 [pcAt ra] →
    ByteSource s (gpr s 7) xs → (gpr s 6).toNat = xs.length →
    (gpr s 7).toNat + xs.length ≤ 2^64 →
    ((stackPtr s).toNat ≤ (gpr s 7).toNat ∨
      (0x10016067c ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + xs.length ≤ 0x1013e7db0)) →
    tlsSetupBefore r (k+n+1) start (setupOrder ++ confirmation) →
    memLoad s.external Secure.verifiedAddr 8 = 1 →
    tlsAttempts r k n = earlier ++ [x] → x.tick = start →
    (Recorded r k (t-k) start earlier x xs false ∧ PostCalls r (k+n) t) ∨
      ∃ m y q v ok, n < m ∧ JournalSession (k+m) r k m t cfg y q v ∧
        y.prior = z.prior ∧ Secure.Sent (environment r k t) s v xs ok ∧
        Recorded r k m start earlier x xs ok ∧ PostCalls r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
