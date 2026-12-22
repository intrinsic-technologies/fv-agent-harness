import Harness.Proofs.ServiceSecureArena
import Harness.Proofs.ServiceElfOpsPlatform
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u root : X86.State σ} {env : Environment σ}
    {i j k n : Nat} {vs : List Word} {v a : Word} {c : Region}

variable [StackModel σ] {ra : Word}

def startBank (root : X86.State σ) (ra : Word) : List Word := [gpr root 3,gpr root 12,gpr root 13,gpr root 14,gpr root 15,gpr root 5,ra]

end JobChannel.HTTPS.Agent.ServiceElf.Secure
