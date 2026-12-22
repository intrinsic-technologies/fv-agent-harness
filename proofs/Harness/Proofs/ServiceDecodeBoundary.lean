import Harness.Proofs.ServiceDecodeProjection
import Harness.Proofs.ServiceDecodeUtf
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

structure Start (s t : X86.State σ) (raw : Bytes) (tab : Table) : Prop
    extends InReply s t 0x3784 0 where
  input : Input s raw
  constants : Constants s.external
  reset : Cleared t.external
  table : Contains t.external tab
  root : 1 < tab.limit
  base : gpr t 14 = rawBase
  model : gpr t 13 = modelBase
  out : gpr t 1 = batchBase
  sizeReg : gpr t 11 = BitVec.ofNat 64 raw.length
  rows : gpr t 10 = values

structure Finish (s t : X86.State σ) (raw : Bytes) (a stop : Nat)
    (chunks : List Bytes) (items : List Item) : Prop extends InReply s t 0x3e80 0 where
  table : gpr t 12 = values
  zero : dword t 15 = 0
  output : memLoad t.external (frameAt s 120) 64 = batchBase
  batch : Batch s t.external items
  selected : Selected s t.external raw a stop chunks (serialize items).length
  nonempty : items ≠ []

def Spans (m : σ) (tab : Table) (raw : Bytes) (chunks : List Bytes) : Prop :=
  ∀ a items, project tab (Controller.owner .primeCounting).model = some (a,items) →
    Chain m raw (tab.row a).next (a+1) true 0 chunks

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
