import Harness.Proofs.ServiceDecodeDocArchive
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

def Protected (i n j k : Nat) :=
  (0x1008a7750 + i*20 ≤ k ∧ k < 0x1008a7750 + n*20) ∨
  (0x1009e7770 ≤ k ∧ k < 0x1009e7770 + j)

structure DataAt (m : σ) (i a j kind : Nat) (str : Option Bytes) : Prop where
  tag : field32 m (cell i 0) kind
  start : kind ≠ 3 → field32 m (cell i 12) a
  data : ∀ bs, str = some bs → a+1+bs.length < j ∧ field32 m (cell i 12) (a+1) ∧
    CText m (tokenAt a) bs

structure Row (m : σ) (r : Node) : Prop where
  base : DataAt m r.index r.start r.stop r.kind r.string
  link : Close.Link m r.index r.next r.stop
  names : r.kind = 1 → ∀ k ∈ r.kids, Name m r.stop k.index k.key

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
