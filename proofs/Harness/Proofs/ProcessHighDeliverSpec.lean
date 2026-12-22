import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecode
import Harness.Proofs.ServiceHistoryDelivery
import Harness.Proofs.ServiceHistoryFinished
import Harness.Proofs.ServiceHistoryQuote
import Harness.Proofs.ServiceStepsWindow

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport (CertWalk SafeReturn)

open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def HighDeliver : Prop :=
  ∀ {s : Slot.CPU} {book : History.State} {raw : Bytes},
    Binary.Site Delivery.code s 0x2bc7 → Entry .receive s book raw →
    Decode.Loaded s.external → Decode.Sentinel s.external → stackTop s = pcAt 0x4aff →
    ∃ t, Body .receive s t (History.reply Decode.fn book raw) ∧ CertWalk s t

def HighFinished : Prop :=
  ∀ {s : Slot.CPU}, Binary.Site finishedCode s 0x2f48 → ToolsArgs.LibLayout finishedCode s →
    statePtr.toNat + 4 ≤ (pushAddr s).toNat → DataReadable s statePtr 4 →
    ∀ history : History.State, memLoad s.external statePtr 32 = history.mode.word →
    stackTop s = pcAt 0x4ba2 →
    ∃ t, ToolsArgs.Returned finishedCode s t (ToolsArgs.libSpill s)
        (if finished history then 1 else 0) ∧ CertWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
