import Harness.Proofs.ServiceDecodePureTable
import Harness.Proofs.ServiceDecodeOutputResult

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
open _root_.JobChannel.Harness
open Provider (Value)
variable {raw : Bytes} {book : Archive} {i a stop limit : Nat} {ks : List Kid} {r : Kid}

private theorem ArchiveValid.child (h : ArchiveValid raw book limit) (lo : 0 < i) (hi : i < limit)
    (mem : r ∈ (book i).kids) : ChildAt book limit r := by
  obtain ⟨l,u,same⟩ := h.kids i lo hi r mem
  exact ⟨Nat.lt_trans lo l,Nat.lt_of_lt_of_le u (h.below i lo hi),same⟩

private theorem ArchiveValid.children (h : ArchiveValid raw book limit) (lo : 0 < i) (hi : i < limit) :
    Ordered (i+1) (book i).next 0 (book i).kids := by
  have rows := (h.shape i lo hi).ordered
  rw [h.index i lo hi] at rows
  exact rows

private theorem ArchiveValid.rows (h : ArchiveValid raw book limit)
    (ord : Ordered i stop a ks) (good : ∀ k ∈ ks, ChildAt book limit k) :
    i ≤ stop ∧ ArrayRows (book.table limit) book.tree stop i (ks.map Kid.value) ∧
    (∀ fuel seen items out, Projection.loop (book.table limit) stop fuel i seen items = some out →
      Pieces (ks.map fun k => k.chunk raw) (ks.map Kid.value)) := by
  induction ord with
  | nil => exact ⟨Nat.le_refl _,.nil,fun _ _ _ _ _ => .nil⟩
  | @cons i n a r rs idx _ _ ih =>
    subst i
    have p := good r (.head _)
    obtain ⟨le,rows,emit⟩ := ih (fun k hk => good k (.tail _ hk))
    have hd := h.shape _ p.pos p.live
    have inc := hd.advance
    rw [p.same] at inc
    refine ⟨Nat.le_trans (Nat.le_of_lt inc) le,?_,?_⟩
    · rw [List.map_cons,← p.value]
      refine .cons ?_ ?_ ?_ <;> rw [p.next] <;> assumption
    intro fuel seen items out run
    cases fuel with
    | zero => rw [Projection.loop] at run; contradiction
    | succ fuel =>
      rw [Projection.loop] at run
      obtain ⟨⟨seen',items'⟩,item,last⟩ := Option.bind_eq_some_iff.mp run
      have tag : (book r.index).kind = 1 := by
        unfold Projection.item at item
        obtain ⟨_,fields,_⟩ := Option.bind_eq_some_iff.mp item
        unfold Table.fields Fields.unpack at fields
        split at fields
        · rename_i obj
          rw [Archive.row p.pos] at obj
          exact obj
        · contradiction
      have seg := (hd.obj tag).2.2
      rw [p.same] at seg
      refine .cons seg ?_
      dsimp only at last
      rw [p.next] at last
      by_cases more : r.next < n
      · rw [ite_eq_left more] at last
        exact emit fuel seen' items' out last
      · have empty := Projection.emptyRows rows (by omega)
        have nil : rs = [] := List.map_eq_nil_iff.mp empty
        rw [nil]
        exact .nil

private theorem ArchiveValid.model (h : ArchiveValid raw book limit) :
    TableModel (book.table limit) book.tree := by
  refine ⟨h.lower,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i lo hi
    have inc := (h.shape i lo hi).advance
    rw [h.index i lo hi] at inc
    rw [Archive.row lo]
    exact ⟨inc,h.below i lo hi⟩
  · intro i lo hi obj
    rw [Archive.row lo] at obj ⊢
    obtain ⟨val,nodup,_⟩ := (h.shape i lo hi).obj obj
    refine ⟨val.trans ?_,?_,?_⟩
    · unfold objectValue Decode.objectFields
      dsimp only
      rw [List.map_map]
      apply congrArg Value.obj
      apply List.map_congr_left
      intro k mem
      change (k.key,k.value) = (k.key,book.tree k.index)
      rw [(h.child lo hi mem).value]
    · dsimp only
      rw [List.map_map]
      exact nodup
    · intro x mem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
      obtain ⟨l,u,same⟩ := h.kids i lo hi k hk
      refine ⟨l,u,?_⟩
      change k.kind = ((book.table limit).row k.index).kind
      rw [Archive.row (Nat.lt_trans lo l)]
      exact (congrArg Kid.kind same).symm
  · intro i lo hi arr
    rw [Archive.row lo] at arr ⊢
    exact ⟨_,(h.shape i lo hi).arr arr,
      (h.rows (h.children lo hi) (fun _ mem => h.child lo hi mem)).2.1⟩
  · intro i lo hi bs str
    rw [Archive.row lo] at str
    exact (h.shape i lo hi).meaning.textValue bs str
  · intro i lo hi nul
    rw [Archive.row lo] at nul
    exact (h.shape i lo hi).meaning.nullValue nul
  · intro i lo hi dis
    rw [Archive.row lo] at dis
    exact (h.shape i lo hi).meaning.disabled dis

theorem ArchiveValid.output (h : ArchiveValid raw book limit) (size : fits (4*replyMax) raw.length) :
    History.Decoded (Controller.owner .primeCounting).model raw (Doc.output raw book limit) := by
  unfold Doc.output
  cases ok : Projection.project (book.table limit) (Controller.owner .primeCounting).model with
  | none => exact ⟨fun ne => (ne rfl).elim⟩
  | some pair =>
    obtain ⟨i,items⟩ := pair
    obtain ⟨vs,answer,tree,lo,hi,kind⟩ := Projection.sound size h.parsed h.model ok
    have spans : Pieces (book.chunks raw i) vs := by
      unfold Projection.project at ok
      obtain ⟨⟨j,seen⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,ok⟩ := Projection.guarded ok
      obtain ⟨out,run,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,ok⟩ := Projection.guarded ok
      cases ok
      rw [Archive.row lo] at kind run
      have same := Value.arr.inj (tree.symm.trans ((h.shape i lo hi).arr kind))
      rw [same]
      exact (h.rows (h.children lo hi) (fun _ mem => h.child lo hi mem)).2.2 128 seen [] items run
    refine ⟨fun _ => ⟨⟨vs,items⟩,answer,rfl,fun _ nz => ⟨?_,fragment_segments spans⟩⟩⟩
    change vs ≠ []
    intro empty
    rw [empty] at spans
    generalize eq : book.chunks raw i = chunks at spans
    cases spans
    apply nz
    change fragment true (book.chunks raw i) = []
    rw [eq]; rfl

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc.Pure
