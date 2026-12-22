import Harness.Proofs.ServiceDecodeProjectOther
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
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

variable {items : List Item} {item : Item} {num : Nat}

namespace Projection

variable {tab : Table} {f : Fields.Index} {cnt : Nat} {total : BitVec 32}
variable {next : List Bytes} {out : List Item} {addr : Nat} {expected : Bytes}

theorem Parsed.scratch {val : BitVec n} (p : Parsed s t m pc tab seen items f)
    (q : InReply s u j 0) (w : PutBlock t u j x val) (ch : Changed t.external u.external P)
    (loc : ∀ l, P l → (stackPtr s).toNat ≤ l+144 ∧ l+128 < (stackPtr s).toNat) :
    Parsed s u m j tab seen items f := by
  have := p.args.depth
  have := p.args.localNat 224 (by decide)
  exact ⟨p.toAt.store q w ch (by intro l h; have := loc l h; unfold LocalStep; omega),
    p.changes.trans (ch.widen (fun l h => .inr (.inl (loc l h)))),
    p.grid.move ch (by have := p.args.room.2; omega)
      (by intro l hl bad; have := loc l bad; unfold SpanAt at hl; omega),p.below⟩

theorem Parsed.str (p : Parsed s t m pc tab seen items f)
    (eq : (tab.row (f.get k)).string = some bs) : StringRow t.external (f.get k) bs := by
  have r := p.table.string _ (p.below k)
  rw [eq] at r
  cases r; assumption

theorem Parsed.present (p : Parsed s t m pc tab seen items f)
    (eq : (tab.row (f.get k)).string = some bs) : f.get k ≠ 0 := by
  have r := p.table.string _ (p.below k)
  rw [eq] at r
  intro z
  rw [z] at r
  have missing := p.table.tag _ p.table.live
  rw [p.table.zero] at missing
  cases r with
  | string kind _ =>
    have no := (show memLoad _ _ 32 = _ from kind).symm.trans missing
    contradiction

structure Calling (s t : X86.State σ) (m : σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) : Prop extends Parsed s t m pc tab seen items f where
  key : memLoad t.external (frameAt s 128) 64 = BitVec.ofNat 64 (f.get 14)
  payload : memLoad t.external (frameAt s 136) 64 = BitVec.ofNat 64 (f.get 16)

theorem Calling.spills (p : Calling s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (Spills t k)) (le : k ≤ 34) :
    Calling s u m j tab seen items f := by
  have := p.args.depth
  have := p.args.room.2
  have := p.spNat
  have := p.args.localNat 128 (by decide)
  have := p.args.localNat 136 (by decide)
  exact ⟨p.toParsed.spills r ch le,
    (ch.load _ _ (by omega) (by unfold Spills; intros; omega)).trans p.key,
    (ch.load _ _ (by omega) (by unfold Spills; intros; omega)).trans p.payload⟩

theorem Calling.remembered (p : Calling s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (RememberChanges t))
    (ids : Seen u.external next) : Calling s u m j tab next items f := by
  have := p.args.depth
  have := p.args.room.2
  have := p.spNat
  have := p.args.localNat 128 (by decide)
  have := p.args.localNat 136 (by decide)
  exact ⟨p.toParsed.remembered r ch ids,
    (ch.load _ _ (by omega) (by unfold RememberChanges Spills; intros; omega)).trans p.key,
    (ch.load _ _ (by omega) (by unfold RememberChanges Spills; intros; omega)).trans p.payload⟩

theorem moveText (src : CText m x bs) (ch : Changed m m' P) (off : TableAway P) :
    CText m' x bs := by
  have := src.lo
  have := src.hi
  exact ⟨src.lo,src.hi,src.clean,ch.bytes src.bytes
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    (by simp only [List.length_append,List.length_cons,List.length_nil]
        intro k lo hi; exact off k (by omega) (by omega))⟩

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
