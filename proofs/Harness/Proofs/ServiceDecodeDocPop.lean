import Harness.Proofs.ServiceDecodeDocPublish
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

theorem PostedChild.pop (p : PostedChild s t raw book i (f::fs) r xs)
    (eq : ws xs = Close.delimiter f.kind :: tail)
    (pu : Close.Posted s t u raw.length i (skip r.stop xs+1) fs.length f.index tail) :
    let node := f.close r (skip r.stop xs+1)
    PostedChild s u raw (book.record node) i fs node.toKid tail := by
  let j := skip r.stop xs+1
  have more : r.stop < j := by have := ws_len xs; unfold j skip; omega
  have h := p.attach more
  have kind := h.shell.kind
  have lt := h.shell.lt
  have step := p.step
  have start := h.prior.le
  have stop := p.lt
  have pos := p.pos.punct eq (by unfold Close.delimiter; split <;> decide)
    (by unfold Close.delimiter; split <;> decide)
  have bound : j ≤ raw.length := Nat.le.intro pos.len
  have depth := p.closed.more
  rw [List.length_cons] at depth
  obtain ⟨leaf,object⟩ := h.prior.finish (child := r) kind p.leaf stop p.pos eq
  rw [show 64 - (fs.length+1) + 1 = 64 - fs.length by omega] at leaf
  have shape : Shape raw (f.close r j) := by
    refine ⟨show f.index < r.next by omega,show f.start < j by omega,bound,
      ?_,h.kids.ordered,?_,?_⟩
    · change Atom.Meaning f.kind none _
      exact ⟨by omega,⟨fun h => by omega,fun h => by cases h⟩,(fun _ e => by cases e),
        fun e => by omega,fun e => by omega⟩
    · intro one
      change f.kind = 1 at one
      exact ⟨ite_eq_left one,object one⟩
    · intro two
      change f.kind = 2 at two
      exact ite_eq_right (by omega)
  have data : DataAt t.external f.index f.start j f.kind none :=
    ⟨h.shell.data.tag,h.shell.data.start,fun _ e => by cases e⟩
  exact publish (node := f.close r j) pu p.next pos h.up data shape leaf h.kids h.forest

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
