import Harness.Proofs.ServiceHttpLineLoop

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Point Delta SameFlags flags_same)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] {s t u root : X86.State σ} {ra : Word}

def lineBank (root : X86.State σ) (ra : Word) : List Word := [gpr root 0,gpr root 3,gpr root 14,gpr root 15,gpr root 5,ra]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
