import Harness.Proofs.ProcessTransportCursorWalk
import Harness.Proofs.ServiceDecodeUnpack
import Harness.Proofs.HighResponseScope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (SafeReturn CertWalk)

def HighUnpack : Prop :=
  ∀ {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] [Separate σ] [StackModel σ]
    {s : X86.State σ} {obj n : Nat} {vs : List Fields.Member},
    Binary.Site unpackCode s 0x43fb → Fields.Args s →
    dword s 7 = BitVec.ofNat 32 obj → Fields.ObjectInput s.external obj n vs →
    SafeReturn (stackTop s) →
    ∃ t, Fields.Result s t (Fields.unpack obj n vs) ∧ CertWalk s t

end JobChannel.HTTPS.Agent.ServiceElf.Decode
