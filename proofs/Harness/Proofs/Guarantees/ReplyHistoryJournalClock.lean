import Harness.Proofs.ProcessTransportCursorForms
import Harness.Proofs.ProcessTransportCursorClock
import Harness.Proofs.ProcessTransportCursorJournal

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
open Kernel.Spec.PacketFilter
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ServiceObservable (JournalQuiet)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

abbrev ClockTarget (j : Nat) : Prop :=
  pcAt j ≠ pcAt 0x27b ∧ JournalTarget (pcAt j)

def JournalClock : Prop :=
  ∀ {r : KernelRun} {start k n t i j d : Nat} {cfg : FilterConfig} {z : Socket}
    {s x : Slot.CPU} {vs : List Word},
    JournalLinked start r k n t cfg z s → Horizon r k t → ViewAt r k t → ExecutesForms r t →
    Launch.Machine.Frame s i (d+6) vs → Pushed s x 0x164 (pcAt j) → ServiceStep s x →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → ClockTarget j →
    (JournalQuiet r start t ∧ PostCalls r start t) ∨
      ∃ m a b u value, n < m ∧ JournalLinked start r k m t cfg z u ∧
      (∃ tick, tick+1 = k+m ∧ serviceArrival r tick j = true) ∧
      ClockCall s x a j ∧ (physicalEnv r k t).syscall a b ∧ Clock.Response a b value ∧
      CertClockBack (physicalEnv r k t) s a b u j (d+6) vs value

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppRead
