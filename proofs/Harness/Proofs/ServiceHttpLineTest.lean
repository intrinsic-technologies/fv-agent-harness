import Harness.Proofs.ServiceHttpTake
import Harness.Proofs.ServiceHttpReady

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

def charSite : Option UInt8 → Nat
  | none => 0x2254
  | some c => if c = 13 then 0x2242 else if lineChar c then 0x2230 else 0x2254

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {byte : Option UInt8}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
