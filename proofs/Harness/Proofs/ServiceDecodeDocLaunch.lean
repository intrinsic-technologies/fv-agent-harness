import Harness.Proofs.ServiceDecodeDocMark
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

structure Saved (s : X86.State σ) (m : σ) (n i j d : Nat) : Prop where
  fixed : Fixed s m n
  row : memLoad m (frameAt s 48) 64 = BitVec.ofNat 64 i
  dep : memLoad m (frameAt s 72) 64 = BitVec.ofNat 64 d
  more : d < 64
  low : 0 < i
  high : i ≤ 65536
  next : memLoad m (frameAt s 64) 64 = BitVec.ofNat 64 (i+1)
  start : field32 m (cell i 12) j

def Marked (s : X86.State σ) (i k : Nat) :=
  SpanAt (cell i 12) 4 k ∨ SpanAt (frameAt s 64) 8 k

theorem Start.save (p : Start s t n i j d xs)
    (diff : Changed t.external m (Marked s i))
    (next : memLoad m (frameAt s 64) 64 = BitVec.ofNat 64 (i+1))
    (mark : field32 m (cell i 12) j) : Saved s m n i j d := by
  have := p.high
  have := cell_nat (k := 12) p.high (by decide)
  have := p.args.localNat 64 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have keep (k : Nat) (le : k ≤ 96) (ok : k ≤ 56 ∨ 72 ≤ k) :
      memLoad m (frameAt s k) 64 = memLoad t.external (frameAt s k) 64 := by
    have := p.args.localNat k (by omega)
    exact diff.load _ _ (by omega) (by unfold Marked SpanAt; intros; omega)
  exact ⟨⟨keepCleared p.fixed.reset diff (by unfold Marked SpanAt; intros; omega),
    (keep 96 (by decide) (by decide)).trans p.fixed.base,
    (keep 80 (by decide) (by decide)).trans p.fixed.last⟩,
    (keep 48 (by decide) (by decide)).trans p.row,
    (keep 72 (by decide) (by decide)).trans p.dep,p.more,p.low,p.high,next,mark⟩

variable [Separate σ] [StackModel σ]

end Atom
end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
