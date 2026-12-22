import Harness.Proofs.ProcessTransportPollTailInterface
import Harness.Proofs.ProcessTransportPollJournalInterface

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket)
open JobChannel.Startup JobChannel.CoreTransfer
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalTailCall (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Prop :=
  ∀ {origin n d j : Nat} {root s : Slot.CPU} {vs : List CoreTransfer.Word} {z₀ z : Socket},
    JournalLinked origin r k n t cfg z s →
    Launch.Machine.Frame root 0x75d (d+35) (pcAt j :: vs) →
    (Point root s cfg z₀ z 0xab9 (d+26) (pcAt j :: vs) ∨
      Failed root s cfg z₀ z (d+26) (pcAt j :: vs)) →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → JournalTarget (pcAt j) →
    JournalCut r origin t ∨ ∃ m u z', n < m ∧ JournalLinked origin r k m t cfg z' u ∧
      (z₀.phase = .online → Online root u j vs cfg z₀ z') ∧
      (z₀.phase = .sentSyn → j = 0x3b1 → Opening root u vs cfg z₀ z') ∧
      NoSend r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
