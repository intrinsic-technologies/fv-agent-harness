import Harness.Proofs.ServiceHttpLocals
import Harness.Proofs.ServiceElfUlib
import Harness.Proofs.ServiceElfOpsUlib
import Harness.Proofs.ServiceHttpLength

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
open Secure (globalEnd Point Environment dataStart)
open ToolsArgs (libSpill CStringAt)

abbrev statusText := literal "HTTP/1.1 200 "

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {ra x : Word} {env : Environment σ}
    {i j n k lo hi : Nat} {xs ys raw : Bytes} {bs ds : List Bytes} {ans : Option Bytes}

variable [Separate σ] [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
