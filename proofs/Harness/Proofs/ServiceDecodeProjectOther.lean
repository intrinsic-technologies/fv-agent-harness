import Harness.Proofs.ServiceDecodeProjectReason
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

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}
variable {next : List Bytes} {out : List Item} {addr : Nat} {expected : Bytes}

def reasoning (tab : Table) (f : Fields.Index) (seen : List Bytes) (items : List Item) :
    Option (List Bytes × List Item) := do
  guard (f.bits &&& 0xffffc5de = 0)
  let interim ← Parts.parts tab false (literal "summary_text") (f.get 12) items
  let out ← Parts.parts tab false (literal "reasoning_text") (f.get 11) interim
  guard (Parts.textValid true (tab.row (f.get 13)).string)
  return (seen,out)

def message (tab : Table) (f : Fields.Index) (seen : List Bytes) (items : List Item) :
    Option (List Bytes × List Item) := do
  guard (f.bits &&& 0xfffffdde = 0xc00)
  guard ((tab.row (f.get 10)).string = some (literal "assistant"))
  let out ← Parts.parts tab true (literal "output_text") (f.get 11) items
  return (seen,out)

variable [Separate σ] [StackModel σ]

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
