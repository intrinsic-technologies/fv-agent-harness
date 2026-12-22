import Harness.Proofs.ServiceDecodeArchiveContains
import Harness.Proofs.ServiceDecodeProjection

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

theorem ChildAt.next (p : ChildAt book limit r) :
    ((book.table limit).row r.index).next = r.next := by
  rw [Archive.row p.pos]
  exact congrArg Kid.next p.same

theorem ChildAt.value (p : ChildAt book limit r) : book.tree r.index = r.value :=
  congrArg Kid.value p.same

theorem Ordered.arrayRows (ord : Ordered i stop a ks) (c : Complete m raw book limit)
    (good : ∀ r ∈ ks, ChildAt book limit r) :
    ArrayRows (book.table limit) book.tree stop i (ks.map Kid.value) := by
  induction ord with
  | nil => exact .nil
  | @cons i n a r rs idx _ tailRows ih =>
    subst i
    have p := good r (.head _)
    have tail : ∀ k ∈ rs, ChildAt book limit k := fun k hk => good k (.tail _ hk)
    rw [List.map_cons,← p.value]
    refine .cons ?_ ?_ ?_
    · rw [p.next]
      exact (p.header c).step
    · rw [p.next]
      exact (tailRows.children c tail).range.1
    · rw [p.next]
      exact ih tail

theorem Complete.objectFields (c : Complete m raw book limit) (lo : 0 < i) (hi : i < limit) :
    objectValue (book i).kids =
      .obj (Decode.objectFields book.tree ((book i).kids.map book.member)) := by
  unfold objectValue Decode.objectFields
  rw [List.map_map]
  apply congrArg Value.obj
  apply List.map_congr_left
  intro k mem
  change (k.key,k.value) = (k.key,book.tree k.index)
  rw [(c.childAt lo hi mem).value]

theorem Complete.model (c : Complete m raw book limit) :
    TableModel (book.table limit) book.tree := by
  refine ⟨c.lower,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro i lo hi
    exact ⟨(c.contains.link i lo hi).step,c.contains.top i lo hi⟩
  · intro i lo hi obj
    rw [Archive.row lo] at obj ⊢
    obtain ⟨val,nodup,_⟩ := (c.shape i lo hi).obj obj
    refine ⟨val.trans (c.objectFields lo hi),?_,?_⟩
    · dsimp only
      rw [List.map_map]
      exact nodup
    · intro x mem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
      obtain ⟨l,u,same⟩ := c.kids i lo hi k hk
      refine ⟨l,u,?_⟩
      change k.kind = ((book.table limit).row k.index).kind
      rw [Archive.row (Nat.lt_trans lo l)]
      exact (congrArg Kid.kind same).symm
  · intro i lo hi arr
    rw [Archive.row lo] at arr ⊢
    exact ⟨_,(c.shape i lo hi).arr arr,
      (c.order lo hi).arrayRows c (fun _ h => c.childAt lo hi h)⟩
  · intro i lo hi bs str
    rw [Archive.row lo] at str
    exact (c.shape i lo hi).meaning.textValue bs str
  · intro i lo hi nul
    rw [Archive.row lo] at nul
    exact (c.shape i lo hi).meaning.nullValue nul
  · intro i lo hi dis
    rw [Archive.row lo] at dis
    exact (c.shape i lo hi).meaning.disabled dis

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Doc
