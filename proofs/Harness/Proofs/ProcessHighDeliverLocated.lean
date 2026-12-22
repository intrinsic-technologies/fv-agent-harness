import Harness.Proofs.ProcessHighDeliverSpec
import Harness.Proofs.Guarantees.ReplyHistoryLocated

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Transport (CertStep CertWalk)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def RoomTest (s t : Slot.CPU) (wire needed : Nat) (accepted : Bool) : Prop :=
  ∃ x y z : Slot.CPU,
    CertWalk s x ∧ x.RIP = pcAt 0x2f06 ∧
    (let room := (dword x 14).toNat
     wire + 1 + room = 4 * replyMax + providerEnd.length ∧
     (if accepted then (dword x 0).toNat = needed ∧ needed ≤ room
      else dword x 0 = 0 ∧ room < needed)) ∧
    CertWalk x y ∧ y.RIP = pcAt 0x2f10 ∧ CertStep y z ∧
    z.RIP = pcAt (if accepted then 0x2f12 else 0x2f1f) ∧ CertWalk z t

def HighDeliverLocated : Prop :=
  ∀ {s : Slot.CPU} {h : History.State} {q raw : Bytes},
    Binary.Site Delivery.code s 0x2bc7 → Entry .receive s (History.check h q).1 raw →
    Decode.Loaded s.external → Decode.Sentinel s.external → stackTop s = pcAt 0x4aff →
    (History.check h q).2 ≠ [] →
    _root_.Harness.Proofs.ReplyHistory.Reached (History.check h q).1 raw →
    let result := History.reply Decode.fn (History.check h q).1 raw
    ∃ t, Body .receive s t result ∧ CertWalk s t ∧
      RoomTest s t (History.check h q).2.length (Decode.fn raw).2.length (!result.2.isEmpty)

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
