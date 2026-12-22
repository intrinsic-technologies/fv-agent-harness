import Harness.Proofs.ServiceDecodeAtomQuotedSave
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
open _root_.JobChannel.Harness.Tools (ws whitespace)
variable {b z : UInt8} {tail left rest : Bytes} {bits : Nat} {y : Word}

namespace Doc
namespace Atom

variable {d : Nat}

structure AfterQuote (s t u v : X86.State σ) (n i j k : Nat) (xs : Bytes) : Prop extends
    Quoted s u v (cell i 12) 0x3463 n j k (34::xs) where
  sizeSlot : memLoad v.external (frameAt s 104) 64 = BitVec.ofNat 64 n
  modelSlot : memLoad v.external (frameAt s 56) 64 = modelBase
  last : memLoad v.external (frameAt s 80) 64 = rawAt n
  out : gpr v 12 = batchBase
  rows : gpr v 13 = values
  raw : gpr v 14 = rawBase
  idx : gpr v 15 = rowIndex i
  fit : n ≤ 4194304
  diff : Changed t.external v.external (QuoteWrite s i j)

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
