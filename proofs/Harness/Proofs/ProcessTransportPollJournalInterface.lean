import Harness.Proofs.ProcessTransportPollResult
import Harness.Proofs.ProcessTransportCursorJournalCut

set_option autoImplicit false

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalOnlineCall (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Prop :=
  ∀ {start n d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word} {z : Socket} {params : Peer},
    JournalLinked start r k n t cfg z s →
    Launch.Machine.Frame s 0x75d (d+35) (pcAt j :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → PeerAt s params → z.phase = .online →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → JournalTarget (pcAt j) →
    JournalCut r start t ∨ ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      Online s u j vs cfg z z' ∧ NoSend r (k+n) (k+m)

def JournalOpeningCall (r : KernelRun) (k t : Nat) (cfg : FilterConfig) : Prop :=
  ∀ {start n d : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word} {z : Socket},
    JournalLinked start r k n t cfg z s →
    Launch.Machine.Frame s 0x75d (d+35) (pcAt 0x3b1 :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → z.phase = .sentSyn →
    (memLoad s.external Global.rcv_len 64).toNat ≤ 65536 →
    JournalCut r start t ∨ ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      Opening s u vs cfg z z' ∧ NoSend r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
