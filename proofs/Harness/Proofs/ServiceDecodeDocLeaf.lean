import Harness.Proofs.ServiceDecodeDocPublish
import Harness.Proofs.ServiceDecodeCloseFinish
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
variable {book book' : Archive} {fs : List Parent} {f : Parent} {key : Bytes}
  {r : Kid} {again : Resume} {o : Atom.Output}

omit [Bindings] in
theorem Atom.Sound.node (p : Position raw j xs) (ok : Atom.Sound xs o)
    (no : o.descend = false) (i : Nat) (key : Bytes) (depth : fs.length < 64) :
    Shape raw (o.node raw.length i j key) ∧
    Leaf raw j (raw.length-o.rest.length) o.value (64-fs.length) := by
  obtain ⟨_,span,lt⟩ := p.atom ok
  obtain ⟨deep,tokens,obj,arr⟩ := ok.leaf no
  refine ⟨⟨Nat.lt_succ_self _,lt,Nat.sub_le ..,ok.meaning,.nil,?_,arr⟩,
    ⟨by rw [span]; exact tokens,?_⟩⟩
  · intro one
    obtain ⟨v,seg⟩ := obj one
    refine ⟨v,.nil,?_⟩
    change History.Segment (slice raw j (raw.length-o.rest.length)) o.value.render
    rw [span]
    exact seg
  · rw [show 64-fs.length = 63-fs.length+1 by omega]
    exact deep _

variable [Separate σ]

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
