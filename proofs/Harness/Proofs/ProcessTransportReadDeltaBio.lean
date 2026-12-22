import Harness.Proofs.ProcessTransportCursorChanges
import Harness.Proofs.ProcessTransportRecvProtection
import Harness.Proofs.ProcessTransportBioDelta

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open Kernel.Spec.Machine (stackPtr)
open _root_.Harness.Spec.Headline
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {f : SecureForeign} {u : Slot.CPU}

theorem LibraryChanges.ofSend {entry v : Slot.CPU}
    (writes : SendWrites u v (stackPtr u).toNat 376)
    (room : Secure.globalEnd + 376 ≤ (stackPtr u).toNat)
    (args : bioArguments entry u) (out : Http.Cpu.At u 0x1630) :
    LibraryChanges f u v (stackPtr entry).toNat := by
  obtain ⟨delta,flags⟩ := Bio.callbackDelta writes room
  have d : Secure.Delta u v (stackPtr u).toNat := ⟨writes.toChange,delta.keep⟩
  have hi := (args (.inl out.ip)).2.2.2.2.2.1
  change (stackPtr u).toNat + 8 ≤ (stackPtr entry).toNat at hi
  exact .ofDelta (d.widen (by omega)) flags

theorem LibraryChanges.ofReceive {entry v : Slot.CPU}
    (writes : Recv.CallbackOutput u u v)
    (room : Secure.globalEnd + 360 ≤ (stackPtr u).toNat)
    (args : bioArguments entry u) (receive : Http.Cpu.At u 0x1685) :
    LibraryChanges f u v (stackPtr entry).toNat := by
  have kept := Recv.Writes.preserves writes args receive.ip
  exact .ofDelta (kept.delta room) kept.flags

end JobChannel.HTTPS.Agent.ServiceElf.Transport
