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

structure Position (raw : Bytes) (j : Nat) (xs : Bytes) : Prop where
  len : j + xs.length = raw.length
  suffix : raw.drop j = xs
  valid : text xs = true

omit [Bindings] in
theorem Position.advance (p : Position raw j xs) (cut : xs = bs ++ tail)
    (valid : text tail = true) : Position raw (j+bs.length) tail := by
  have len := p.len
  rw [cut,List.length_append] at len
  exact ⟨by omega,by rw [← List.drop_drop,p.suffix,cut,List.drop_left],valid⟩

omit [Bindings] in
theorem Position.atom (p : Position raw j xs) {o : Atom.Output} (ok : Atom.Sound xs o) :
    Position raw (raw.length-o.rest.length) o.rest ∧
      slice raw j (raw.length-o.rest.length) = xs.take (xs.length-o.rest.length) ∧
      j < raw.length-o.rest.length := by
  have := p.len
  have := ok.shorter
  have post := p.advance ok.split ok.suffix
  rw [List.length_take,Nat.min_eq_left (by omega),
    show j+(xs.length-o.rest.length) = raw.length-o.rest.length by omega] at post
  exact ⟨post,by rw [slice,p.suffix,show raw.length-o.rest.length-j = xs.length-o.rest.length
    by omega],by omega⟩

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
