import Harness.Proofs.ServiceHttpCountLoop
import Harness.Proofs.ServiceHttpChunkHeader
import Harness.Proofs.ServiceHttpChunkStore
import Harness.Proofs.ServiceHttpStatus
import Harness.Proofs.ServiceSecureSession
import Harness.Proofs.ServiceHttpResult

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Environment Disclosure)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {ra : Word} {env : Environment σ}
    {d : Disclosure σ} {key body xs : Bytes} {k : Nat} {m : Mode}
    [StackModel σ] [Separate σ]

def AllBlocksUsed (bs : List Bytes) : Prop :=
  ∀ mode mid raw last, readHead ⟨[],bs,0⟩ = some (mode,mid) →
    entity mode mid = some (raw,last) → last.blocks = []

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
