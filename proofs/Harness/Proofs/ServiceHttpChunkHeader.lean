import Harness.Proofs.ServiceHttpChunkState
import Harness.Proofs.ServiceHttpChunkEnd
import Harness.Proofs.ServiceHttpDelimit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Environment)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n k i j : Nat} {h : Fields}
    {xs pre : Bytes} {bs : List Bytes} {env : Environment σ}
    {ys : Bytes} {c : UInt8} {b : Option UInt8}
    {num : Nat}

def positiveChunk (fuel used len : Nat) (s : Input) : Option (Bytes × Input) :=
  match data len s with
  | none => none
  | some (bs,u) => delimit (fun w =>
    (chunks fuel (used+len) w).map fun (cs,z) => (bs ++ cs,z)) u

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
