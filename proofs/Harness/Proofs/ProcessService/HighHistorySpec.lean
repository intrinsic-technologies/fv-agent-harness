import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecodeFunction
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def HighHistory : Prop :=
  ∀ {s : Slot.CPU} {raw : Bytes} {pair : Bytes × Bytes},
    FunctionData s.external raw pair → pair.1 ≠ [] →
    Binary.Site historyCode s 0x3fbe → HistoryArgs s →
    Resident s.external (gpr s 7) raw → raw.length = (dword s 6).toNat →
    stackTop s = pcAt 0x2f06 →
    ∃ t, HistoryDone s t (if pair.2.length ≤ (dword s 1).toNat then pair.2 else []) ∧
      Transport.CertWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.Decode
