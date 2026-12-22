import Harness.Proofs.ServiceHttpHeaders
import Harness.Proofs.SpecSupport.Service.HttpStream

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
    {xs pre raw : Bytes} {bs : List Bytes} {env : Environment σ}

abbrev EntityParser := List Bytes → Option (Bytes × Input)

def complete (pre : Bytes) : Option (Bytes × Input) → Bytes
  | none => []
  | some (bytes,last) => if last.pending = [] then pre ++ bytes else []

variable {pos : Nat} {ys part written : Bytes}

def bodyOutput (pre : Bytes) (result : Option (Bytes × Input)) : Bytes × List Bytes :=
  (complete pre result, match result with
    | none => []
    | some (_,last) => last.blocks)

variable [StackModel σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
