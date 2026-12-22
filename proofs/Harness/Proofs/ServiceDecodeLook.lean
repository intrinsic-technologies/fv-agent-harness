import Harness.Proofs.ServiceDecodeProjection

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
open _root_.JobChannel.Harness Fields
variable {tab : Table} {tree : Nat → Provider.Value} {i j k n stop : Nat}
  {f g : Index} {ms : List Member} {m : Member} {bs : Bytes}
  {name : String} {items out : List Item} {seen seen' : List Bytes}
  {vs : List Provider.Value}

theorem searchFound (names : Nat → Bytes) (xs : Bytes) (n start : Nat)
    (h : search names xs n start < start+n) :
    xs = names (search names xs n start) := by
  induction n generalizing start with
  | zero => rw [search] at h; omega
  | succ n ih =>
    rw [search] at h ⊢
    split at h
    · next eq => simpa only [ite_eq_left eq] using eq
    · next ne => rw [ite_eq_right ne]; exact ih (start+1) (by omega)

theorem searchKey (lt : k < 20) :
    search key bs 20 0 = k ↔ bs = key k := by
  constructor
  · intro eq
    have e := searchFound key bs 20 0 (by omega)
    rwa [eq] at e
  · rintro rfl
    exact (show ∀ u : Fin 20, search key (key u.val) 20 0 = u.val by decide +kernel) ⟨k,lt⟩

theorem nextField (ok : Fields.advance i f m = some g) (lt : k < 20) (special : i ≠ 1 ∨ k ≠ 17) :
    g.get k = if m.name = key k then m.index else f.get k := by
  simp only [← searchKey lt]
  unfold Fields.advance Fields.select at ok
  split at ok
  · next eq =>
    rw [ite_eq_right (by omega)]
    split at ok <;> try contradiction
    split at ok <;> cases ok
    rfl
  · split at ok
    · next h =>
      rw [ite_eq_right (by omega)]
      split at ok <;> cases ok
      rfl
    · cases ok; simp only [put,eq_comm]

theorem unchangedField (ok : reduce i f ms = some g)
    (lt : k < 20) (special : i ≠ 1 ∨ k ≠ 17) (absent : key k ∉ ms.map Member.name) :
    g.get k = f.get k := by
  induction ms generalizing f with
  | nil => rw [reduce] at ok; cases ok; rfl
  | cons v vs ih =>
    rw [reduce] at ok
    obtain ⟨a,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.map_cons,List.mem_cons,not_or] at absent
    rw [ih rest absent.2,nextField step lt special,ite_eq_right (Ne.symm absent.1)]

theorem foundField (ok : reduce i f ms = some g) (unique : (ms.map Member.name).Nodup)
    (lt : k < 20) (special : i ≠ 1 ∨ k ≠ 17) (mem : m ∈ ms) (eq : m.name = key k) :
    g.get k = m.index := by
  induction ms generalizing f with
  | nil => contradiction
  | cons v vs ih =>
    rw [reduce] at ok
    obtain ⟨a,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [unchangedField rest lt special (by rw [← eq]; exact unique.1),
          nextField step lt special,ite_eq_left eq]
    · exact ih rest unique.2 tail

theorem fieldLookup (tree : Nat → Provider.Value)
    (mem : m ∈ ms) (same : m.name = bs) (unique : (ms.map Member.name).Nodup) :
    (objectFields tree ms).lookup bs = some (tree m.index) := by
  induction ms with
  | nil => contradiction
  | cons v vs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    change ((v.name,tree v.index) :: objectFields tree vs).lookup bs = _
    rw [List.lookup_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [same]
    · have ne : v.name ≠ bs := fun e => unique.1 (List.mem_map.mpr ⟨m,tail,same.trans e.symm⟩)
      rw [show (bs == v.name) = false from beq_eq_false_iff_ne.mpr (Ne.symm ne)]; exact ih tail unique.2

theorem lookupMissing (tree : Nat → Provider.Value) (absent : bs ∉ ms.map Member.name) :
    (objectFields tree ms).lookup bs = none := by
  induction ms with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.mem_cons,not_or] at absent
    change ((v.name,tree v.index) :: objectFields tree vs).lookup bs = _
    rw [List.lookup_cons]
    rw [show (bs == v.name) = false from beq_eq_false_iff_ne.mpr absent.1]; exact ih absent.2

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Projection
