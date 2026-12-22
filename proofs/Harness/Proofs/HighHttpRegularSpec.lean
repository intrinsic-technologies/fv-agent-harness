import Harness.Proofs.HighHttpTrace
import Harness.Proofs.HighLinesProtectedSpec

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedParser : Prop :=
  ∀ {A : HighLines.Journal},
    (∀ n, A.span n n []) → A.dest (pcAt 0x1bd6) →
    HighLines.ProtectedOrdinary A → HighLines.ProtectedGetLineTrace A →
    HighLines.ProtectedTakeTrace A →
    ∀ {n : Nat} {z : Socket} {s : Slot.CPU}, A.visit n z s → A.ready z s →
    Http.Cpu.ResponseInput s (pcAt 0x1bd6) → stackPtr s = 0x103fef978 →
    A.cut n ∨ ∃ m y u bs, n < m ∧ A.visit m y u ∧ y.prior = z.prior ∧
      A.span n m bs ∧ Result s u (Http.response bs) ∧ Http.Cpu.AllBlocksUsed bs

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
