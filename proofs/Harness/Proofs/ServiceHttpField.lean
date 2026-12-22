import Harness.Proofs.ServiceHttpHandler
import Harness.Proofs.ServiceHttpJsonPlain
import Harness.Proofs.ServiceHttpJsonSpaced
import Harness.Proofs.ServiceHttpInline

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Harness (literal)
open ServiceElf.Ops
open Secure (Environment)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {n k : Nat} {h : Fields}
    {name v xs ys : Bytes} {env : Environment σ}

def nextFields (h : Fields) (xs : Bytes) : Option Fields :=
  (splitField xs).bind fun pair => field h pair.1 pair.2

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
