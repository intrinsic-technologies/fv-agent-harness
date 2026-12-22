import Harness.Proofs.ServiceDecodeDocTag
import Harness.Proofs.ServiceDecodeDocQuoted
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

variable {kind d : Nat} {o : Output}

def Writes (s : X86.State σ) (i j k : Nat) := QuoteWrite s i j k ∨ SpanAt (cell i 0) 4 k

def pcFor (o : Output) := if o.descend then 0x370f else 0x365c

structure Post (s t u : X86.State σ) (n i j : Nat) (o : Output) : Prop
    extends AtGate s u (pcFor o) n i (n-o.rest.length) o.rest where
  diff : Changed t.external u.external (Writes s i j)
  data : DataAt u.external i j (n-o.rest.length) o.kind o.string

def Updated (s : X86.State σ) (i j k : Nat) :=
  Marked s i k ∨ Writes s i j k

structure Finish (s t u : X86.State σ) (n i j d : Nat) (o : Output) : Prop
    extends Close.Base s u (pcFor o) n i (n-o.rest.length) d o.rest where
  diff : Changed t.external u.external (Updated s i j)
  data : DataAt u.external i j (n-o.rest.length) o.kind o.string
  idx : gpr u 15 = rowIndex i

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] [PhysicalMemory σ] in
theorem widenWrites (s : X86.State σ) (i j k : Nat) :
    Number.Writes s i k → Writes s i j k := by
  intro h
  rcases h with cursor|scratch|tag
  · exact .inl (.inr (.inr (.inr (.inl cursor))))
  · exact .inl (.inr (.inr (.inl scratch)))
  · exact .inr tag

theorem postPlain (h : Saved s t.external n i j d) (gate : AtGate s u (pcFor o) n i
    (n-o.rest.length) o.rest) (tag : field32 u.external (cell i 0) o.kind)
    (diff : Changed t.external u.external (Number.Writes s i))
    (noneStr : o.string = none) : Post s t u n i j o := by
  have := h.high
  have := gate.args.depth
  have := gate.args.localNat 56 (by decide)
  have := gate.args.localNat 88 (by decide)
  have := cell_nat h.high (k := 0) (by decide)
  have := cell_nat h.high (k := 12) (by decide)
  have first : field32 u.external (cell i 12) j :=
    (diff.load _ _ (by omega) (by unfold Number.Writes SpanAt; intros; omega)).trans h.start
  exact ⟨gate,diff.widen (widenWrites _ _ _),tag,fun _ => first,
    fun _ eq => by rw [noneStr] at eq; cases eq⟩

theorem transfer (h : Saved s u.external n i j d) (step : Changed t.external u.external (Marked s i))
    (p : Post s u v n i j o) : Finish s t v n i j d o := by
  have := h.high
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 104 (by decide)
  have := p.args.localNat 56 (by decide)
  have := p.args.localNat 88 (by decide)
  have := cell_nat h.high (k := 0) (by decide)
  have := cell_nat h.high (k := 12) (by decide)
  have keep (k : Nat) (keep : k = 48 ∨ k = 64 ∨ k = 72 ∨ k = 80 ∨ k = 96) :
      memLoad v.external (frameAt s k) 64 = memLoad u.external (frameAt s k) 64 := by
    have := p.args.localNat k (by omega)
    exact p.diff.load _ _ (by omega) (by
      unfold Writes QuoteWrite Moved pos SpanAt; intros; omega)
  have reset := keepCleared h.fixed.reset p.diff (by
    unfold Writes QuoteWrite Moved pos SpanAt; intros; omega)
  have fixed : Fixed s v.external n :=
    ⟨reset,(keep 96 (by decide)).trans h.fixed.base,(keep 80 (by decide)).trans h.fixed.last⟩
  exact ⟨⟨p.toCore,fixed,(keep 48 (by decide)).trans h.row,(keep 64 (by decide)).trans h.next,
    p.dep.trans ((keep 72 (by decide)).trans h.dep),h.low,h.high,h.more⟩,
    (step.widen (fun _ x => Or.inl x)).trans (p.diff.widen (fun _ x => Or.inr x)),p.data,p.idx⟩

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
