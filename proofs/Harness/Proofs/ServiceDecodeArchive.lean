import Harness.Proofs.ServiceDecodeArchiveModel
import Harness.Proofs.ServiceDecodeEnvelope

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
open _root_.JobChannel.Harness X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Provider (Value)
variable {σ : Type} [PhysicalMemory σ] {m : σ} {raw : Bytes} {book : Archive}
  {i j k a stop limit : Nat} {ks : List Kid} {r : Kid}

open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer

private def Visited (tab : Table) (stop i : Nat) : Prop :=
  i < stop → ∃ fuel seen items out, Projection.loop tab stop fuel i seen items = some out

private theorem Visited.step {tab : Table} (p : Visited tab stop i) (lt : i < stop) :
    (tab.row i).kind = 1 ∧ Visited tab stop (tab.row i).next := by
  obtain ⟨fuel,seen,items,out,run⟩ := p lt
  cases fuel with
  | zero => rw [Projection.loop] at run; contradiction
  | succ n =>
    rw [Projection.loop] at run
    obtain ⟨⟨nextSeen,nextItems⟩,item,last⟩ := Option.bind_eq_some_iff.mp run
    refine ⟨?_,?_⟩
    · unfold Projection.item at item
      obtain ⟨_,fields,_⟩ := Option.bind_eq_some_iff.mp item
      unfold Table.fields Fields.unpack at fields
      split at fields
      · assumption
      · contradiction
    · intro more
      dsimp only at last
      rw [ite_eq_left more] at last
      exact ⟨n,nextSeen,nextItems,out,last⟩

private theorem ChildAt.objectSpan (p : ChildAt book limit r) (c : Complete m raw book limit)
    (obj : ((book.table limit).row r.index).kind = 1) :
    r.start < r.stop ∧ r.stop ≤ raw.length ∧
    field32 m (cell r.index 12) r.start ∧ field32 m (cell r.index 16) r.stop ∧
    Piece (r.chunk raw) r.value := by
  rw [Archive.row p.pos] at obj
  change (book r.index).kind = 1 at obj
  have h := c.shape r.index p.pos p.live
  have d := c.stored r.index p.pos p.live
  have low := h.nonempty
  have high := h.bound
  have start := d.start (by rw [obj]; decide)
  have last := d.link.stopField
  have seg := (h.obj obj).2.2
  rw [p.same] at low high start last seg
  exact ⟨low,high,start,last,seg⟩

private theorem Ordered.slices {low : Nat} {first : Bool}
    (ord : Ordered i stop a ks) (c : Complete m raw book limit)
    (good : ∀ r ∈ ks, ChildAt book limit r)
    (room : low + (if first then 0 else 1) ≤ a)
    (run : Visited (book.table limit) stop i) :
    Chain m raw stop i first low (ks.map fun k => k.chunk raw) ∧
    Pieces (ks.map fun k => k.chunk raw) (ks.map Kid.value) := by
  induction ord generalizing low first with
  | nil => exact ⟨.nil,.nil⟩
  | @cons i n a r rs idx space tailRows ih =>
    subst i
    have p := good r (.head _)
    have hd := p.header c
    have tail : ∀ k ∈ rs, ChildAt book limit k := fun k hk => good k (.tail _ hk)
    have le := (tailRows.children c tail).range.1
    obtain ⟨obj,more⟩ := run.step (Nat.lt_of_lt_of_le hd.step le)
    rw [p.next] at more
    obtain ⟨bounds,fit,start,last,seg⟩ := p.objectSpan c obj
    obtain ⟨chain,pieces⟩ := ih (low := r.stop) (first := false) tail (Nat.le_refl _) more
    exact ⟨.cons hd.step le (Nat.le_trans room space) bounds fit hd.next start last chain,
      .cons seg pieces⟩

theorem Complete.spans {items : List Item} {vs : List Value}
    (c : Complete m raw book limit)
    (ok : Projection.project (book.table limit) (Controller.owner .primeCounting).model = some (a,items))
    (lo : 0 < a) (hi : a < limit) (kind : ((book.table limit).row a).kind = 2)
    (val : book.tree a = .arr vs) :
    Chain m raw ((book.table limit).row a).next (a+1) true 0 (book.chunks raw a) ∧
    Pieces (book.chunks raw a) vs := by
  unfold Projection.project at ok
  obtain ⟨⟨j,seen⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  obtain ⟨out,run,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,ok⟩ := Projection.guarded ok
  cases ok
  rw [Archive.row lo] at kind run ⊢
  have same : vs = (book a).kids.map Kid.value :=
    Value.arr.inj (val.symm.trans ((c.shape a lo hi).arr kind))
  rw [same]
  exact (c.order lo hi).slices c (fun _ h => c.childAt lo hi h) (Nat.le_refl _)
    (fun _ => ⟨128,seen,[],items,run⟩)

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
