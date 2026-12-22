import Harness.Proofs.ServiceDecodeProjectRootKinds
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection
variable {tab : Table} {f : Fields.Index}

def CheckedRoot (s : X86.State σ) (raw : Bytes) (tab : Table) (chunks : List Bytes)
    (result : Option (Nat × List Bytes)) : Prop :=
  match result with
  | none => Reject s
  | some (a,seen) => ∃ u, Located s u raw tab a seen ∧ LiveSpans u.external tab raw chunks

variable [Separate σ] [StackModel σ]

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
