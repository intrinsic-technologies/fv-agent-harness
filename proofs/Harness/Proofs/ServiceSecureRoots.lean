import Harness.Proofs.ServiceSecureAnchors
import Harness.Proofs.ServiceSecureSequence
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

namespace Setup
variable [StackModel σ] [Separate σ] {first : Bool}

def localOrder : List SetupOp :=
  [.arena,.stream,.config,.roots,.crypto,.defaults,.r1,.r4,.auth,.chain,.rng,.protocols,
    .setup,.hostname,.bio]

end Setup
end JobChannel.HTTPS.Agent.ServiceElf.Secure
