import Harness.Proofs.ServiceDecodeDocLiteral
import Harness.Proofs.ServiceDecodeDocRow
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

variable {kind : Nat}

structure Arrived (s t : X86.State σ) (n i j kind : Nat) (xs : Bytes) : Prop
    extends Core s t 0x3602 n j xs where
  idx : gpr t 15 = rowIndex i
  kindReg : dword t 7 = BitVec.ofNat 32 kind

def TagWrite (s : X86.State σ) (i k : Nat) := SpanAt (cell i 0) 4 k ∨ Moved s k

structure Tagged (s t u : X86.State σ) (n i kind : Nat) (xs : Bytes) : Prop
    extends Core s u 0x362a n (n-xs.length) xs where
  idx : gpr u 15 = rowIndex i
  kindReg : dword u 7 = BitVec.ofNat 32 kind
  tag : field32 u.external (cell i 0) kind
  diff : Changed t.external u.external (TagWrite s i)

variable [Separate σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
