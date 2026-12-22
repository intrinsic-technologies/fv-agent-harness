import Harness.Proofs.ServiceDecodePendingFrame
import Harness.Proofs.ServiceDecodeStackMove
import Harness.Proofs.ServiceDecodeKeep
import Harness.Proofs.ServiceDecodeLexValue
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
variable {d kind parent depth : Nat} {kids : List Kid} {book : Archive} {key : Bytes}

variable {f : Parent} {fs : List Parent}

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem skipIntro (pos : Position raw j xs) :
    j ≤ skip j xs ∧ skip j xs = raw.length - (ws xs).length ∧
    Position raw (skip j xs) (ws xs) ∧ ws (slice raw j (skip j xs)) = [] := by
  obtain ⟨pad,cut,w,valid⟩ := Atom.padSplit pos.valid
  have len := congrArg List.length cut
  rw [List.length_append] at len
  have eq : skip j xs = j + pad.length := by unfold skip; omega
  have := pos.len
  rw [eq]
  exact ⟨by omega,by omega,pos.advance cut valid,by
    rw [slice,pos.suffix,cut,Nat.add_sub_cancel_left,List.take_left,w]⟩

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
