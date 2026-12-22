import Harness.Proofs.ServiceDecodeMemberIndex
import Harness.Proofs.ServiceDecodeMemberContent
import Harness.Proofs.ServiceDecodeMemberSpacePending
import Harness.Proofs.ServiceDecodeMemberSpaceReload
import Harness.Proofs.ServiceDecodeRow
import Harness.Proofs.ServiceDecodeFamilyPrepare
import Harness.Proofs.ServiceDecodeForest
import Harness.Proofs.ServiceDecodeKids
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

theorem Begin.memberFrame (p : Begin s t n i j depth xs)
    (ch : Changed t.external m (Member.Writes s i j)) :
    Fixed s m n ∧ memLoad m (frameAt s 48) 64 = BitVec.ofNat 64 i ∧
      memLoad m (frameAt s 72) 64 = BitVec.ofNat 64 depth := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 48 (by decide)
  have := p.args.localNat 64 (by decide)
  have := p.args.localNat 72 (by decide)
  have := p.args.localNat 80 (by decide)
  have := p.args.localNat 88 (by decide)
  have := p.args.localNat 96 (by decide)
  have := p.args.localNat 120 (by decide)
  have := p.args.localNat 224 (by decide)
  have := p.low
  have rowBound := p.high
  have := cell_nat (k := 8) p.high (by decide)
  refine ⟨⟨keepCleared p.fixed.reset ch ?_,?_,?_⟩,?_,?_⟩
  · unfold Member.Writes Moved pos SpanAt; intros; omega
  · rw [ch.load _ _ (by omega) (by unfold Member.Writes Moved pos SpanAt; intros; omega),
      p.fixed.base]
  · rw [ch.load _ _ (by omega) (by unfold Member.Writes Moved pos SpanAt; intros; omega),
      p.fixed.last]
  · rw [ch.load _ _ (by omega) (by unfold Member.Writes Moved pos SpanAt; intros; omega),p.row]
  · rw [ch.load _ _ (by omega) (by unfold Member.Writes Moved pos SpanAt; intros; omega),p.dep]

theorem Begin.atom (p : Begin s t n i j depth xs)
    (after : Core s u 0x3335 n l tail) (ch : Changed t.external u.external (Member.Writes s i j)) :
    Atom.Start s u n i l depth tail := by
  obtain ⟨f,r,dep⟩ := p.memberFrame ch
  exact ⟨after,f,r,dep,p.more,p.low,p.high⟩

omit [PhysicalMemory σ] [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem memberAdvance (le : j ≤ k) (s : X86.State σ) :
    ∀ a, Member.Writes s i k a → Member.Writes s i j a := by
  unfold Member.Writes Moved pos SpanAt; intros; omega

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
