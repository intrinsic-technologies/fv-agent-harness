import Harness.Proofs.ServiceHttpLineStep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (Point Environment Mixed MbedTlsContract globalEnd)
open ServiceElf.Ops

abbrev Parser (α : Type) := Input → Option (α × Input)

def Matches {α : Type} (f : Parser α) (xs : Bytes) (k : Nat) (bs : List Bytes)
    (ans : Option α) (rest : Bytes) (k' : Nat) :=
  ∀ more, f ⟨xs,bs ++ more,k⟩ = ans.map fun v => (v, (⟨rest,more,k'⟩ : Input))

def lf : Parser Bytes := fun t =>
  match Http.take t with
  | some (10,u) => some ([],u)
  | _ => none

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs ys pre : Bytes} {vs : List Word}
    {i j n k : Nat} {c : UInt8} {env : Environment σ}
    {bs ds : List Bytes} {f : Parser Bytes}

structure LineData (s : X86.State σ) (line rest : Bytes) (k : Nat) : Prop where
  src : ToolsArgs.CStringAt s lineBuf line
  room : line.length < 8193
  ahead : ReadAhead s rest
  count : metaCount s = k
  limit : k ≤ 65536

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
