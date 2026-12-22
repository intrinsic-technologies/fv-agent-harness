import Harness.Proofs.ServiceDecodeDocMark
import Harness.Proofs.ServiceDecodeMemberRanges
import Harness.Proofs.ServiceDecodeMemberSpace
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

namespace Doc.Member

variable {names : List Bytes} {name key : Bytes} {parent idx fuel : Nat}

def Saves (s : X86.State σ) (l : Nat) :=
  SpanAt (frameAt s 56) 8 l ∨ SpanAt (frameAt s 120) 24 l

structure Saved (s t u : X86.State σ) (n j parent : Nat) (xs : Bytes) : Prop
    extends Track s u t.external 0x31ff (Saves s) where
  regs : Flags u n
  cursor : Scan s u j xs
  model : Slots s u.external n
  base : memLoad u.external (frameAt s 96) 64 = rawBase
  last : memLoad u.external (frameAt s 80) 64 = rawAt n
  top : gpr u 12 = BitVec.ofNat 64 parent

end Doc.Member
end JobChannel.HTTPS.Agent.ServiceElf.Decode
