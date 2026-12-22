import Harness.Proofs.ProcessTransportCursorJournalCut
import Harness.Proofs.ProcessTransportSend
import Harness.Proofs.ProcessTransportPush
import Harness.Proofs.ProcessTransportPushSkip

set_option autoImplicit false
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView Kernel.Spec.PacketFilter
open Kernel.Spec.Platform
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

def JournalSendSegment : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {act : _root_.Harness.Proofs.Headline.Transport.Action}
    {stamp : JobChannel.Network.TCP.Stamp} {bs : JobChannel.Bytes},
    JournalLinked start r k n t cfg z s → Horizon r k t → Simulates r k t →
    ViewAt r k t → Dispatches r k t →
    Launch.Machine.Frame s 0x3f4 (d+19) (pcAt j :: vs) →
    GlobalAccess s → SendRoute s cfg → StampAt s stamp → SendArgs s stamp bs →
    Segment cfg z act (JobChannel.Network.TCP.packet cfg stamp bs) →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → JournalTarget (pcAt j) →
    JournalCut r start t ∨ ∃ m u, ∃ ok : Bool, n < m ∧ JournalLinked start r k m t cfg
      (if ok then _root_.Harness.Proofs.Headline.Transport.step cfg z act else z) u ∧
      NoSend r (k+n) (k+m) ∧ SendResult s u j vs cfg ok

def JournalPushIdle : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket},
    JournalLinked start r k n t cfg z s → Horizon r k t → Simulates r k t →
    Launch.Machine.Frame s 0xceb (d+5) (pcAt j :: vs) → DataReadable s netState 4 →
    (memLoad s.external netState 32 ≠ 2 ∧ memLoad s.external netState 32 ≠ 3) →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → JournalTarget (pcAt j) →
    JournalCut r start t ∨ ∃ m u, n < m ∧ JournalLinked start r k m t cfg z u ∧
      NoSend r (k+n) (k+m) ∧ Launch.Machine.Frame u j 0 vs ∧ Kept s u ∧
      stackPtr u = stackPtr s + 8 ∧ gpr u 0 = 0 ∧
      Binary.Change s u ((stackPtr s).toNat-40) (stackPtr s).toNat

def JournalPushOnline : Prop :=
  ∀ {start : Nat} {r : KernelRun} {k n t d j : Nat} {s : Slot.CPU} {vs : List CoreTransfer.Word}
    {cfg : FilterConfig} {z : Socket} {params : Peer},
    JournalLinked start r k n t cfg z s → Horizon r k t → Simulates r k t →
    ViewAt r k t → Dispatches r k t →
    Launch.Machine.Frame s 0xceb (d+25) (pcAt j :: vs) → GlobalAccess s →
    SendRoute s cfg → SocketAt s z → PeerAt s params → z.phase = .online →
    (pcAt j).toNat < 0x100100000 → SafeReturn (pcAt j) → JournalTarget (pcAt j) →
    JournalCut r start t ∨ ∃ m u z', n < m ∧ JournalLinked start r k m t cfg z' u ∧
      Push.Online s u j vs cfg z z' ∧ NoSend r (k+n) (k+m)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
