import Harness.Proofs.HighProjectFrame

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertWalk SafeReturn)
open Projection (LiveSpans RootKept)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {i j k a pc : Nat} {x : Word}
  {raw bs : Bytes} {chunks : List Bytes}

variable {P : Nat → Prop} {c : Region} {n : Nat}
  {seen : List Bytes} {items : List Item} {tab : Table} {f : Fields.Index}
  {cnt : Nat} {total : BitVec 32}

structure SavedRoot (s t : X86.State σ) (pc : Nat) (tab : Table) (raw : Bytes)
    (chunks : List Bytes) : Prop extends toChecked : InReply s t pc 0 where
  table : Contains t.external tab
  chains : LiveSpans t.external tab raw chunks
  constants : Constants s.external
  base : gpr t 14 = rawBase
  model : gpr t 13 = modelBase
  rows : gpr t 12 = values
  out : memLoad t.external (frameAt s 120) 64 = batchBase
  count : memLoad t.external (frameAt s 104) 64 = BitVec.ofNat 64 raw.length

structure ScanRoot (s t : X86.State σ) (pc : Nat) (tab : Table) (raw : Bytes)
    (chunks : List Bytes) (f : Fields.Index) (seen : List Bytes) : Prop
    extends SavedRoot s t pc tab raw chunks where
  grid : Fields.Grid t.external (frameAt s 480) f
  below : Fields.Below f tab.limit
  names : Seen t.external seen

theorem SavedRoot.next (p : SavedRoot s t pc tab raw chunks) (h : CertCursor rootCode t u j)
    (k : RootKept t u) : SavedRoot s u j tab raw chunks :=
  ⟨p.toChecked.later h (k 5 (by decide)) (k 4 (by decide)) (k 3 (by decide)),
   h.mem.symm ▸ p.table,h.mem.symm ▸ p.chains,p.constants,(k 14 (by decide)).trans p.base,
   (k 13 (by decide)).trans p.model,(k 12 (by decide)).trans p.rows,by rw [h.mem,p.out],
   by rw [h.mem,p.count]⟩

theorem ScanRoot.next (p : ScanRoot s t pc tab raw chunks f seen) (h : CertCursor rootCode t u j)
    (k : RootKept t u) : ScanRoot s u j tab raw chunks f seen :=
  ⟨p.toSavedRoot.next h k,h.mem.symm ▸ p.grid,p.below,h.mem.symm ▸ p.names⟩

theorem SavedRoot.afterCall (p : SavedRoot s t pc tab raw chunks)
    (q : InReply s u j 0) (r : After t u j x) (ch : Changed t.external u.external P)
    (away : TableAway P) (localFree : ∀ l, (stackPtr s).toNat ≤ l+128 → l < (stackPtr s).toNat → ¬ P l) :
    SavedRoot s u j tab raw chunks := by
  have := p.args.localNat 120 (by decide)
  have := p.args.localNat 104 (by decide)
  have := p.args.depth
  have := p.args.room.2
  refine ⟨q,p.table.move ch away,p.chains.move p.table ch away,p.constants,
    (r.saved 14 (by decide)).trans p.base,(r.saved 13 (by decide)).trans p.model,
    (r.saved 12 (by decide)).trans p.rows,?_,?_⟩
  · exact (ch.load _ _ (by omega) (fun l lo hi => localFree l (by omega) (by omega))).trans p.out
  · exact (ch.load _ _ (by omega) (fun l lo hi => localFree l (by omega) (by omega))).trans p.count

theorem ScanRoot.afterLib (p : ScanRoot s t pc tab raw chunks f seen)
    (r : After t u j x) (ch : Changed t.external u.external (Spills t 2)) (walk : CertWalk t u) :
    ScanRoot s u j tab raw chunks f seen := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 480 (by decide)
  have := p.spNat
  exact ⟨p.toSavedRoot.afterCall ⟨p.afterSpills r ch (by decide),p.safe,p.cert.join walk⟩ r ch
    (by unfold TableAway Spills; intros; omega) (by unfold Spills; intros; omega),
    p.grid.move ch (by omega) (by unfold Spills SpanAt; intros; omega),p.below,
    p.names.transport ch (by unfold Spills; intros; omega)⟩

theorem ScanRoot.afterName {ysList : List Bytes} (p : ScanRoot s t pc tab raw chunks f seen)
    (r : After t u j x) (ch : Changed t.external u.external (RememberChanges t))
    (names : Seen u.external ysList) (walk : CertWalk t u) : ScanRoot s u j tab raw chunks f ysList := by
  have := p.args.depth
  have := p.args.room.2
  have := p.args.localNat 480 (by decide)
  have := p.spNat
  exact ⟨p.toSavedRoot.afterCall ⟨p.afterRemember r ch,p.safe,p.cert.join walk⟩ r ch
    (by unfold TableAway RememberChanges Spills; intros; omega)
    (by unfold RememberChanges Spills; intros; omega),
    p.grid.move ch (by omega) (by unfold RememberChanges Spills SpanAt; intros; omega),p.below,names⟩

theorem ScanRoot.index (p : ScanRoot s t pc tab raw chunks f seen) (k : Nat) :
    f.get k ≤ 65536 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (p.below k) p.table.bound)

theorem ScanRoot.kind (p : ScanRoot s t pc tab raw chunks f seen) (k : Nat) :
    (tab.row (f.get k)).kind < 2^32 := by
  by_cases eq : f.get k = 0
  · rw [eq,p.table.zero]; decide
  exact Nat.lt_trans (p.table.link _ (Nat.pos_of_ne_zero eq) (p.below k)).small (by decide)

theorem ScanRoot.lookup (p : ScanRoot s t pc tab raw chunks f seen) (k : Nat) (le : k < 20) :
    (memLoad t.external (gpr t 5 + (-BitVec.ofNat 64 (480-k*4))) 32).setWidth 64 =
      BitVec.ofNat 64 (f.get k) := by
  have off : ∀ i : Fin 20, -BitVec.ofNat 64 (480-i.val*4) =
      -BitVec.ofNat 64 480 + BitVec.ofNat 64 (i.val*4) := by decide +kernel
  have slot : gpr t 5 + (-BitVec.ofNat 64 (480-k*4)) = Fields.slot (frameAt s 480) k := by
    rw [p.bp,off ⟨k,le⟩,← BitVec.add_assoc,Fields.slot_eq]; rfl
  have val : memLoad t.external (Fields.slot (frameAt s 480) k) 32 = _ := p.grid k le
  have := p.index k
  rw [slot,val,u32_widen (by omega)]

theorem ScanRoot.isText (p : ScanRoot s t pc tab raw chunks f seen) (k : Nat) :
    (tab.row (f.get k)).kind = 3 ↔ ∃ bs, (tab.row (f.get k)).string = some bs := by
  have tag := p.table.tag _ (p.below k)
  unfold field32 at tag
  have maybe := p.table.string _ (p.below k)
  generalize (tab.row (f.get k)).string = opt at maybe ⊢
  cases maybe with
  | other ne =>
    refine iff_of_false ?_ (by simp)
    intro eq
    exact ne (by rw [tag,eq]; rfl)
  | string kind _ =>
    refine iff_of_true ?_ ⟨_,rfl⟩
    have eq := congrArg BitVec.toNat (tag.symm.trans kind)
    rw [u32_nat (p.kind k),u32_nat (by decide)] at eq
    exact eq

theorem ScanRoot.text (p : ScanRoot s t pc tab raw chunks f seen) (k : Nat)
    (eq : (tab.row (f.get k)).string = some bs) : StringRow t.external (f.get k) bs := by
  have maybe := p.table.string _ (p.below k)
  rw [eq] at maybe
  cases maybe with
  | string _ text => exact text

theorem rejectEarlier [Separate σ] [StackModel σ] (exit : HighEpilogue)
    (p : InReply s t 0x3fa6 0) : Reject s :=
  p.reject exit

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Checked.Project
