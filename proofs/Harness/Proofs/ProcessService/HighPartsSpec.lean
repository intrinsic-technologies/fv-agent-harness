import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecodeParts
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (SafeReturn CertWalk)

def HighParts : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s ancestor : X86.State σ} {tab : Table} {obj addr : Nat} {expected : Bytes}
    {mode : Bool} {items : List Item},
    Binary.Site partsCode s 0x472c → Args s ancestor → Contains s.external tab →
    obj < tab.limit → dword s 7 = BitVec.ofNat 32 obj →
    Fields.CName addr expected → gpr s 6 = pcAt addr →
    (gpr s 2 = if mode then frameAt ancestor 480 else 0) →
    Batch ancestor s.external items → SafeReturn (stackTop s) →
    ∃ u, Result s u ancestor (parts tab mode expected obj items) ∧ CertWalk s u

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Parts
