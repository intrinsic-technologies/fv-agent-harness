import Harness.Proofs.HighResponseSpec
import Harness.Proofs.ProcessScrubWalk

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

def ProtectedResponse : Prop :=
  ∀ {s : Slot.CPU} {raw : Bytes}, Binary.Site Decode.entryCode s 0x3040 →
    Decode.ReplyArgs s → Decode.Constants s.external → Decode.Sentinel s.external →
    Resident s.external Decode.rawBase raw → raw.length = (dword s 6).toNat →
    SafeReturn (stackTop s) →
    (stackTop s ≠ pcAt 0x49b8 ∧ stackTop s ≠ pcAt 0x1a82 ∧ stackTop s ≠ pcAt 0x18cc) →
    ∃ t, Decode.ReplyDone s t (Decode.fn raw).1 ∧
      Decode.FunctionData t.external raw (Decode.fn raw) ∧ ProtectedWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.Transport
