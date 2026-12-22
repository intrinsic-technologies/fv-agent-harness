import Harness.Proofs.ServiceHttpInline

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
open ToolsArgs (CStringAt)
open Ulib (cByte cMove)

def fieldPC (name : Bytes) : Nat :=
  if equal name (literal "content-type") then 0x1ed3
  else if equal name (literal "content-length") then 0x1f6f
  else if equal name (literal "transfer-encoding") then 0x1fbc
  else if equal name (literal "content-encoding") then 0x2038
  else 0x1e82

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {x : UInt8} {xs ys name value : Bytes} {i j k : Nat}

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
