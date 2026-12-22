import Harness.Proofs.ServiceDecodeBoundary
import Harness.Proofs.ServiceDecodeDecimal
import Harness.Proofs.ServiceDecodeDecimalOps
import Harness.Proofs.ServiceDecodeDocInitOps
import Harness.Proofs.ServiceDecodeMemberOps
import Harness.Proofs.ServiceDecodeAtomOps
import Harness.Proofs.ServiceDecodeReduceOps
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

structure Track (s t : X86.State σ) (m : σ) (pc : Nat) (P : Nat → Prop) : Prop
    extends InReply s t pc 0 where
  diff : Changed m t.external P

theorem Track.init (p : InReply s t pc 0) (P : Nat → Prop) :
    Track s t t.external pc P := ⟨p,Changed.refl⟩

theorem Track.later (p : Track s t m i P) (q : Cursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3) :
    Track s u m j P := ⟨p.toInReply.later q bp sp len,q.mem.symm ▸ p.diff⟩

theorem Track.slot (p : Track s t m pc P) (k : Nat)
    (fit : k ≤ 480) (size : bits/8 ≤ k) (off : ∀ j, SpanAt (frameAt s k) (bits/8) j → ¬ P j) :
    memLoad t.external (frameAt s k) bits = memLoad m (frameAt s k) bits := by
  have := p.args.localNat k fit
  have := p.args.room.2
  exact p.diff.load _ _ (by omega) (fun j lo hi => off j ⟨lo,hi⟩)

theorem Track.address (p : Track s t m pc P) (k : Nat) :
    gpr t 5 + (-BitVec.ofNat 64 k) = frameAt s k := by rw [p.bp]; rfl

variable [Separate σ]

theorem Track.wr (p : Track s t m pc P) {k : Nat} (eq : x = frameAt s k)
    (fit : k ≤ 480) (size : n ≤ k) : DataWritable t x n := by
  have := p.args.localNat k fit
  have := p.args.depth
  have := p.args.room.2
  exact p.loaded.write (.inr (.inl (by rw [eq]; omega)))

theorem Track.save (p : Track s t m pc P) (w : PutBlock t u j x y)
    (eq : x = frameAt s k) (fit : k ≤ 480) (size : 48 ≤ k)
    (inc : ∀ j, SpanAt (frameAt s k) 8 j → P j) :
    Track s u m j P ∧ memLoad u.external (frameAt s k) 64 = y := by
  have := p.args.localNat k fit
  have := p.args.depth
  have := p.args.room.2
  rw [eq] at w
  have d : Changed t.external u.external (SpanAt (frameAt s k) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  refine ⟨⟨p.put w (by omega) (by unfold ReplyLocal SpanAt; intros; omega),
    p.diff.trans (d.widen inc)⟩,?_⟩
  rw [w.mem]; exact p.loaded.self (s := t) _ _ (.inr (.inl (by omega))) (by decide) (by decide)

theorem Track.setField {v : BitVec 32} (p : Track s t m pc P) (w : PutBlock t u j x v)
    (eq : x = cell i k) (lo : 0 < i) (hi : i ≤ 65536) (slot : k ≤ 16)
    (inc : ∀ j, SpanAt (cell i k) 4 j → P j) :
    Track s u m j P ∧ memLoad u.external (cell i k) 32 = v := by
  have := cell_nat hi slot
  rw [eq] at w
  obtain ⟨pu,d,self⟩ := p.fieldStore w (by omega)
  exact ⟨⟨pu,p.diff.trans (d.widen inc)⟩,self⟩

end Doc
end JobChannel.HTTPS.Agent.ServiceElf.Decode
