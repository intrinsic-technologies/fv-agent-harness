import Harness.Proofs.ServiceDecodeLook

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

structure Object (tab : Table) (tree : Nat → Provider.Value) (i : Nat) (f : Index)
    (ms : List Member) : Prop where
  spec : TableModel tab tree
  shape : tree i = .obj (objectFields tree ms)
  distinct : (ms.map Member.name).Nodup
  rows : ∀ m ∈ ms, 0 < m.index ∧ m.index < tab.limit ∧ m.kind = (tab.row m.index).kind
  done : reduce i empty ms = some f

theorem object (h : TableModel tab tree) (pos : 0 < i) (lim : i < tab.limit)
    (ok : tab.fields i = some f) : Object tab tree i f (tab.row i).members := by
  unfold Table.fields unpack at ok
  split at ok
  · next e =>
    obtain ⟨shape,nd,links⟩ := h.obj i pos lim e
    refine ⟨h,shape,nd,?_,ok⟩
    intro m hm
    obtain ⟨a,b,c⟩ := links m hm
    have bound := (h.next i pos lim).2
    exact ⟨by omega,by omega,c⟩
  · contradiction

variable {fs : Provider.Members}

structure Field (tab : Table) (tree : Nat → Provider.Value) (fs : Provider.Members)
    (name : String) (j : Nat) : Prop where
  spec : TableModel tab tree
  bound : j < tab.limit
  lookup : Provider.get fs name = if j = 0 then none else some (tree j)

theorem Object.read (h : Object tab tree i f ms) (k : Nat) (name : String)
    (eq : key k = literal name) (lt : k < 20) (special : i ≠ 1 ∨ k ≠ 17) :
    Field tab tree (objectFields tree ms) name (f.get k) := by
  by_cases present : key k ∈ ms.map Member.name
  · obtain ⟨m,mem,same⟩ := List.mem_map.mp present
    rw [foundField h.done h.distinct lt special mem same]
    obtain ⟨pos,lim,_⟩ := h.rows m mem
    exact ⟨h.spec,lim,by rw [ite_eq_right (Nat.ne_of_gt pos)]; exact fieldLookup tree mem (same.trans eq) h.distinct⟩
  · rw [unchangedField h.done lt special present]
    exact ⟨h.spec,Nat.lt_trans Nat.zero_lt_one h.spec.root,
      lookupMissing tree (eq ▸ present)⟩

theorem Field.missing (h : Field tab tree fs name j) (zero : j = 0) :
    Provider.get fs name = none := by rw [h.lookup,ite_eq_left zero]

theorem Field.hit (h : Field tab tree fs name j) (ne : j ≠ 0) :
    Provider.get fs name = some (tree j) := by rw [h.lookup,ite_eq_right ne]

theorem Field.str (h : Field tab tree fs name j) (ok : (tab.row j).string = some bs) :
    Provider.get fs name = some (.str bs) ∧ text bs = true ∧ j ≠ 0 := by
  have ne : j ≠ 0 := by rintro rfl; rw [h.spec.absent] at ok; contradiction
  obtain ⟨row,t⟩ := h.spec.str j (Nat.pos_of_ne_zero ne) h.bound bs ok
  exact ⟨by rw [h.hit ne,row],t,ne⟩

theorem Field.string (h : Field tab tree fs name j) (ok : (tab.row j).string = some bs) :
    Provider.string fs name = some bs := by rw [Provider.string,(h.str ok).1]

theorem Field.optStr (h : Field tab tree fs name j)
    (ok : j = 0 ∨ (tab.row j).string = some bs) :
    Provider.optional fs name (Provider.same bs) = true := by
  rcases ok with z|s
  · rw [Provider.optional,h.missing z]
  · rw [Provider.optional,(h.str s).1]; simp [Provider.same]

theorem Field.optNull (h : Field tab tree fs name j) (ok : j = 0 ∨ (tab.row j).kind = 4) :
    Provider.optional fs name Provider.isNull = true := by
  by_cases z : j = 0
  · rw [Provider.optional,h.missing z]
  · rw [Provider.optional,h.hit z,h.spec.null j (Nat.pos_of_ne_zero z) h.bound (ok.resolve_left z)]
    rfl

theorem Field.arr (h : Field tab tree fs name j) (kind : (tab.row j).kind = 2) :
    0 < j ∧ ∃ vs, tree j = .arr vs ∧ ArrayRows tab tree (tab.row j).next (j+1) vs ∧
      Provider.get fs name = some (.arr vs) := by
  have ne : j ≠ 0 := by rintro rfl; rw [h.spec.zero] at kind; contradiction
  obtain ⟨vs,e,rest⟩ := h.spec.arr j (Nat.pos_of_ne_zero ne) h.bound kind
  exact ⟨Nat.pos_of_ne_zero ne,vs,e,rest,by rw [h.hit ne,e]⟩

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
