import Harness.Proofs.ServiceDecodeBoundary
import Harness.Proofs.ServiceDecodeRootOps
import Harness.Proofs.ServiceDecodeItemOps
import Harness.Proofs.ServiceDecodeCallOps
import Harness.Proofs.ServiceDecodeMoreOps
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

structure Located (s u : X86.State σ) (raw : Bytes) (tab : Table) (a : Nat)
    (seen : List Bytes) : Prop extends InReply s u 0x3936 0 where
  table : Contains u.external tab
  names : Seen u.external seen
  rows : gpr u 12 = values
  base : gpr u 14 = rawBase
  out : memLoad u.external (frameAt s 120) 64 = batchBase
  count : memLoad u.external (frameAt s 104) 64 = BitVec.ofNat 64 raw.length
  array : field32 u.external (frameAt s 476) a
  pos : 0 < a
  live : a < tab.limit

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
