import Harness.Proofs.ServiceDecodeProjectAdvance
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

structure Parsed (s t : X86.State σ) (m : σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) (f : Fields.Index) : Prop extends At s t pc tab seen items where
  changes : Changed m t.external (Writes s)
  grid : Fields.Grid t.external (frameAt s 224) f
  below : Fields.Below f tab.limit

theorem Parsed.later (p : Parsed s t m pc tab seen items f) (q : Cursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (rows : gpr u 12 = gpr t 12) (zero : gpr u 15 = gpr t 15) :
    Parsed s u m j tab seen items f :=
  ⟨p.toAt.later q bp sp len rows zero,q.mem.symm ▸ p.changes,q.mem.symm ▸ p.grid,p.below⟩

theorem Parsed.field (p : Parsed s t m pc tab seen items f) (k l : Nat) (hk : k < 20)
    (eq : l+4*k = 224) :
    memLoad t.external (gpr t 5 + (-BitVec.ofNat 64 l)) 32 = BitVec.ofNat 32 (f.get k) := by
  have := p.args.localNat l (by omega)
  have := p.args.localNat 224 (by decide)
  have := p.args.depth
  have := p.args.room.2
  have := Fields.slot_nat (x := frameAt s 224) (by omega) hk
  have loc : frameAt s l = Fields.slot (frameAt s 224) k := BitVec.eq_of_toNat_eq (by omega)
  rw [p.bp]
  change field32 t.external (frameAt s l) (f.get k)
  rw [loc]; exact p.grid k hk

theorem Parsed.small (p : Parsed s t m pc tab seen items f) (k : Nat) : f.get k ≤ 65536 := by
  have := p.below k
  have := p.table.bound
  omega

theorem Parsed.wideField (p : Parsed s t m pc tab seen items f) (k l : Nat) (hk : k < 20)
    (eq : l+4*k = 224) :
    (memLoad t.external (gpr t 5 + (-BitVec.ofNat 64 l)) 32).setWidth 64 =
    BitVec.ofNat 64 (f.get k) := by
  have := p.small k
  rw [p.field k l hk eq,u32_widen (by omega)]

def Inner (s : X86.State σ) (j : Nat) :=
  (stackPtr s).toNat ≤ j+2048 ∧ j+320 < (stackPtr s).toNat

theorem Parsed.resume (p : Parsed s t m pc tab seen items f)
    (q : InReply s u j 0) (keep : Parts.Kept t u)
    (ch : Changed t.external u.external P) (bound : ∀ l, P l → Writes s l)
    (off : ∀ l, SpanAt (frameAt s 224) 80 l → ¬ P l)
    (ids : Seen u.external next) (batch : Batch s u.external out) :
    Parsed s u m j tab next out f := by
  have := p.args.localNat 224 (by decide)
  have := p.args.room.2
  have d := ch.widen bound
  exact ⟨⟨q,(keep 12 (by decide)).trans p.rows,by rw [dword,keep 15 (by decide)]; exact p.zero,
    p.table.move d (Writes.away p.args),ids,batch,p.ro⟩,
    p.changes.trans d,p.grid.move ch (by omega) off,p.below⟩

theorem Parsed.spills (p : Parsed s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (Spills t k)) (le : k ≤ 34) :
    Parsed s u m j tab seen items f := by
  have := p.args.depth
  have := p.spNat
  have := p.args.localNat 224 (by decide)
  refine p.resume (p.afterSpills r ch le) r.saved ch (by unfold Writes Spills; intros; omega)
    (by unfold SpanAt Spills; intros; omega) (p.names.transport ch (by unfold Spills; intros; omega))
    (p.batch.move p.args ch (by unfold TableAway Spills; intros; omega)
      (by unfold BatchArea Spills; intros; omega))

theorem Parsed.remembered (p : Parsed s t m pc tab seen items f)
    (r : After t u j x) (ch : Changed t.external u.external (RememberChanges t))
    (ids : Seen u.external next) : Parsed s u m j tab next items f := by
  have := p.args.depth
  have := p.spNat
  have := p.args.localNat 224 (by decide)
  exact p.resume (p.afterRemember r ch) r.saved ch
    (by unfold Writes RememberChanges Spills; intros; omega)
    (by unfold SpanAt RememberChanges Spills; intros; omega) ids
    (p.batch.move p.args ch (by unfold TableAway RememberChanges Spills; intros; omega)
      (by unfold BatchArea RememberChanges Spills; intros; omega))

end Projection
end JobChannel.HTTPS.Agent.ServiceElf.Decode
