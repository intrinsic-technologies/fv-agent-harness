import Harness.Spec.Channel.Harness.Workspace.Files

set_option autoImplicit false
namespace JobChannel.Harness.Workspace

/-- Outer none leaves the old version alone. Some none invalidates it. -/
def Edit.impact (size : Nat) (i : Inode) (k : Nat) : Edit → Option (Option UInt8)
  | .keep => none
  | .clear j => if i = j then some none else none
  | .patch j pos data =>
    if i = j then
      if k < pos then (if size ≤ k then some (some 0) else none)
      else if k < pos + data.length then some data[k - pos]? else none
    else none

def Event.impact (e : Event) (i : Inode) (k : Nat) := e.edit.impact e.prior.length i k

def Untouched (es : List Event) (i : Inode) (k : Nat) : Prop :=
  ∀ e ∈ es, e.impact i k = none

def Latest (es : List Event) (i : Inode) (k : Nat) (v : Option UInt8) : Prop :=
  ∃ left e right, es = left ++ e :: right ∧ e.impact i k = some v ∧ Untouched right i k

def Produced (origin : Store) (es : List Event) (i : Inode) (k : Nat) (v : Option UInt8) : Prop :=
  ((origin i)[k]? = v ∧ Untouched es i k) ∨ Latest es i k v

theorem splice_byte (old data : Bytes) (pos k : Nat) :
    (splice old pos data)[k]? =
      if k < pos then (if old.length ≤ k then some 0 else old[k]?)
      else if k < pos + data.length then data[k - pos]? else old[k]? := by
  have pad : (old.take pos ++ List.replicate (pos - old.length) (0 : UInt8)).length = pos := by
    simp only [List.length_append, List.length_take, List.length_replicate]
    omega
  unfold splice
  rw [List.getElem?_append, List.length_append, pad]
  by_cases hp : k < pos
  · rw [ite_eq_left (by omega), List.getElem?_append_left (by omega), ite_eq_left hp]
    split
    · rw [List.getElem?_append_right, List.length_take, List.getElem?_replicate_of_lt]
      · omega
      · rw [List.length_take]; omega
    · rw [List.getElem?_append_left, List.getElem?_take_of_lt hp]
      rw [List.length_take]
      omega
  · rw [ite_eq_right hp]
    split
    · rw [List.getElem?_append_right (by omega), pad]
    · rw [List.getElem?_drop, Nat.add_sub_of_le (by omega)]

private theorem prior_patch {s : State} {r : Request} {i : Inode} {pos : Nat} {data : Bytes}
    (h : (observe s r).edit = .patch i pos data) : (observe s r).prior = s.files i := by
  simp only [observe, Event.edit] at h ⊢
  split at h
  · split at h <;> contradiction
  · rename_i fd b n t hop ht
    split at h
    · contradiction
    · cases h
      rw [ht]
  · contradiction

theorem step_byte (s : State) (r : Request) (i : Inode) (k : Nat) :
    ((step s r).files i)[k]? = ((observe s r).impact i k).getD ((s.files i)[k]?) := by
  change (applyEdit s.files (observe s r).edit i)[k]? = _
  unfold Event.impact
  cases h : (observe s r).edit with
  | keep => rfl
  | clear j =>
    by_cases he : i = j <;> simp [applyEdit, put, Edit.impact, he]
  | patch j pos data =>
    rw [prior_patch h]
    by_cases he : i = j
    · subst i
      simp only [applyEdit, put, ite_true, Edit.impact, splice_byte]
      split <;> split <;> rfl
    · simp [applyEdit, put, Edit.impact, he]

private theorem Produced.next {origin : Store} {es : List Event} {i : Inode} {k : Nat}
    {v : Option UInt8} (h : Produced origin es i k v) (e : Event) :
    Produced origin (es ++ [e]) i k ((e.impact i k).getD v) := by
  cases hit : e.impact i k with
  | some value => exact .inr ⟨es, e, [], rfl, hit, by simp [Untouched]⟩
  | none =>
    have extend : ∀ xs, Untouched xs i k → Untouched (xs ++ [e]) i k := by
      intro xs hx y hy
      rcases List.mem_append.mp hy with here | last
      · exact hx y here
      · rwa [List.mem_singleton.mp last]
    rcases h with ⟨hv, hu⟩ | ⟨l, x, r, rfl, hx, hr⟩
    · exact .inl ⟨hv, extend es hu⟩
    · exact .inr ⟨l, x, r ++ [e], by simp, hx, extend r hr⟩

private theorem preserve (origin : Store) (pre : List Event) (s : State)
    (h : ∀ i k, Produced origin pre i k ((s.files i)[k]?)) (rs : List Request) :
    ∀ i k, Produced origin (pre ++ events s rs) i k (((run s rs).files i)[k]?) := by
  induction rs generalizing pre s with
  | nil => simpa [events, run]
  | cons r rs ih =>
    have h' : ∀ i k, Produced origin (pre ++ [observe s r]) i k (((step s r).files i)[k]?) := by
      intro i k
      rw [step_byte]
      exact (h i k).next _
    simpa [events, run] using ih _ _ h'

theorem versions (s : State) (rs : List Request) (i : Inode) (k : Nat) :
    Produced s.files (events s rs) i k (((run s rs).files i)[k]?) := by
  simpa using preserve s.files [] s (fun _ _ => .inl ⟨rfl, by simp [Untouched]⟩) rs i k

theorem requests (s : State) (rs : List Request) : (events s rs).map Event.request = rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simp [events, ih, observe]

theorem events_append (s : State) (xs ys : List Request) :
    events s (xs ++ ys) = events s xs ++ events (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons r rs ih => simp [events, ih, run]

theorem event_at {s : State} {rs : List Request} {pre post : List Event} {e : Event}
    (h : events s rs = pre ++ e :: post) :
    events s (pre.map Event.request) = pre ∧
    observe (run s (pre.map Event.request)) e.request = e := by
  have eq := requests s rs
  rw [h, List.map_append, List.map_cons] at eq
  rw [← eq, events_append, events] at h
  have len : (events s (pre.map Event.request)).length = pre.length := by
    simpa using congrArg List.length (requests s (pre.map Event.request))
  obtain ⟨l, r⟩ := List.append_inj h len
  exact ⟨l, (List.cons.inj r).1⟩

def Source (init : Initial) (pre : List Event) (i : Inode) (k : Nat) (b : UInt8) : Prop :=
  (∃ id, i = .initial id ∧ (init.bytes id)[k]? = some b ∧ Untouched pre i k) ∨
  Latest pre i k (some b)

def Explained (init : Initial) (pre : List Event) (rd : Read) : Prop :=
  rd.data = slice ((run (boot init) (pre.map Event.request)).files rd.file.inode)
      rd.file.pos rd.want ∧
  ∀ j b, rd.data[j]? = some b → Source init pre rd.file.inode (rd.file.pos+j) b

private theorem snapshot {s : State} {r : Request} {rd : Read}
    (h : (observe s r).read? = some rd) :
    rd.data = slice (s.files rd.file.inode) rd.file.pos rd.want := by
  simp only [observe, Event.read?] at h
  split at h
  · rename_i fd n t hop ht
    cases h
    rw [ht]
  · rename_i p args t hop ht
    cases h
    rw [ht]
  · contradiction

theorem read_source {init : Initial} {rs : List Request} {pre post : List Event} {e : Event}
    {rd : Read} (h : events (boot init) rs = pre ++ e :: post) (read : e.read? = some rd) :
    Explained init pre rd := by
  obtain ⟨earlier, here⟩ := event_at h
  have data := snapshot (r := e.request) (here.symm ▸ read : (observe
    (run (boot init) (pre.map Event.request)) e.request).read? = some rd)
  refine ⟨data, ?_⟩
  intro j b atByte
  rw [data, slice, List.getElem?_take, List.getElem?_drop] at atByte
  split at atByte
  · have version := versions (boot init) (pre.map Event.request) rd.file.inode (rd.file.pos+j)
    rw [earlier, atByte] at version
    rcases version with ⟨old, clean⟩ | new
    · left
      cases hi : rd.file.inode with
      | initial id => exact ⟨id, rfl, by rw [hi] at old; exact old, hi ▸ clean⟩
      | created tick => simp [boot, Initial.files, hi] at old
    · exact .inr new
  · contradiction

end JobChannel.Harness.Workspace
