import Harness.Proofs.ServiceHttpNameTest
import Harness.Proofs.ServiceHttpLength
import Harness.Proofs.ServiceElfUlib
import Harness.Proofs.ServiceElfOpsUlib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Harness (literal)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (globalEnd)
open ToolsArgs (libSpill CStringAt)

abbrev punctuation := literal "!#$%&'*+-.^_`|~"

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [StackModel σ] [Separate σ] {s t u : X86.State σ} {x : UInt8}
    {i j n k : Nat} {xs ys : Bytes}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
