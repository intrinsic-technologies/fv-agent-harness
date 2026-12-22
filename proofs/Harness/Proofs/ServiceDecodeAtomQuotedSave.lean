import Harness.Proofs.ServiceDecodeDocQuoted
import Harness.Proofs.ServiceDecodeMemberQuote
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

def SavedWords (s : X86.State σ) (k : Nat) :=
  SpanAt (frameAt s 104) 8 k ∨ SpanAt (frameAt s 56) 8 k

structure BeforeQuote (s t u : X86.State σ) (n i : Nat) : Prop extends
    Track s u t.external 0x345e (SavedWords s) where
  sizeSlot : memLoad u.external (frameAt s 104) 64 = BitVec.ofNat 64 n
  modelSlot : memLoad u.external (frameAt s 56) 64 = modelBase
  out : gpr u 12 = batchBase
  rows : gpr u 13 = values
  raw : gpr u 14 = rawBase
  idx : gpr u 15 = rowIndex i
  cur : gpr u 7 = frameAt s 96
  dest : gpr u 6 = cell i 12

variable [Separate σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
