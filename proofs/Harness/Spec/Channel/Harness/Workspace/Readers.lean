import Harness.Spec.Channel.Harness.Workspace.Children

/-! This statement is intentionally specific to direct file reads. A child can
read from inherited, duplicated or renamed descriptions. -/
set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

private def AtPath (s : State) (p : Name) : Prop :=
  ∀ h, s.table.get .tools 2 = some h → h.openedAs = p ∧ h.flags.read = true

private def opening (i : Nat) (p : Name) := Request.direct i ⟨.openFile 2 p {} 0, true⟩
private def reading (i : Nat) := Request.direct i ⟨.read 2 8192, true⟩

private theorem opened (s : State) (i : Nat) (p : Name) : AtPath (step s (opening i p)) p := by
  intro h hh
  cases hp : s.table.lookup p <;>
    simp [step, observe, resolve, hp, advance, Table.create, Table.bind, Table.get, put,
      opening, Request.owner, action, Request.attempt] at hh
  subst h
  exact ⟨rfl, rfl⟩

private theorem read_step {s : State} {p : Name} (hp : AtPath s p) (i : Nat) :
    AtPath (step s (reading i)) p ∧
    ∀ rd, (observe s (reading i)).read? = some rd → rd.file.openedAs = p := by
  have op : action s.table (reading i) = some (.read 2 8192) := rfl
  have who : (reading i).owner = .tools := rfl
  cases hh : s.table.get .tools 2 with
  | none =>
    simp [AtPath, step, observe, op, who, resolve, advance, hh, Event.read?]
  | some h =>
    obtain ⟨path, read⟩ := hp h hh
    simp [AtPath, step, observe, op, who, resolve, advance, hh, Event.read?, get_position,
      path, read]

private theorem read_loop {s : State} {p : Name} (hp : AtPath s p) (i : Nat) (k : Nat)
    {e : Event} {rd : Read} (mem : e ∈ events s (List.replicate k (reading i)))
    (got : e.read? = some rd) : rd.file.openedAs = p := by
  induction k generalizing s with
  | zero => contradiction
  | succ k ih =>
    rw [List.replicate_succ, events] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact (read_step hp i).2 rd got
    · exact ih (read_step hp i).1 later

private theorem project {s : State} {rs : List Request} {e : Event}
    (mem : e ∈ events s rs) : e.request ∈ rs := by
  rw [← requests s rs]
  exact List.mem_map_of_mem mem

private theorem in_browse {s : State} {p : Name} {c : Choices} {i : Nat} {e : Event}
    (mem : e ∈ events s ((browse p (.read 2 8192) c).map (.direct i)))
    (req : e.request = reading i) {rd : Read} (got : e.read? = some rd) :
    rd.file.openedAs = p := by
  by_cases ok : c.opened = true
  · rw [browse, ite_eq_left ok, ok, List.map_cons, events] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · contradiction
    rw [List.map_append, List.map_append, events_append, events_append] at later
    rcases List.mem_append.mp later with first | last
    · rcases List.mem_append.mp first with good | bad
      · rw [List.map_replicate] at good
        exact read_loop (opened s i p) i c.reads good got
      · have no := project bad
        split at no <;> simp [req, reading] at no
    · have no := project last
      simp [req, reading] at no
  · have no := project mem
    simp [browse, ok, req, reading] at no

private theorem in_invocation {s : State} {a : Action} {c : Choices} {i : Nat} {e : Event}
    (mem : e ∈ events s ((invoke a c).map (.direct i))) (req : e.request = reading i)
    {rd : Read} (got : e.read? = some rd) : a.tool = .readFile ∧ rd.file.openedAs = work a.first := by
  have inCall := project mem
  rw [req] at inCall
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp inCall
  cases eq
  have arg := direct_args hx
  have tool : a.tool = .readFile := by
    cases ha : a.tool <;> simp [Direct, ha, Replacement, WriteArg] at arg ⊢
  rw [invoke, tool] at mem
  exact ⟨tool, in_browse mem req got⟩

private theorem in_loop {s : State} {cfg : Scenario} {fs : List Frame} {j i : Nat}
    {e : Event} (mem : e ∈ events s (loop cfg j fs)) (req : e.request = reading i)
    {rd : Read} (got : e.read? = some rd) :
    ∃ k f a, i = j+k ∧ fs[k]? = some f ∧ prepare f = some a ∧
      a.tool = .readFile ∧ rd.file.openedAs = work a.first := by
  induction fs generalizing s j with
  | nil => contradiction
  | cons f fs ih =>
    rw [loop, events_append] at mem
    rcases List.mem_append.mp mem with current | later
    · rw [block, events_append, events] at current
      rcases List.mem_append.mp current with first | last
      · rcases List.mem_cons.mp first with rfl | eff
        · contradiction
        rw [effects] at eff
        split at eff
        · contradiction
        · rename_i a ha
          rw [events_append] at eff
          rcases List.mem_append.mp eff with direct | children
          · have yes := project direct
            rw [req] at yes
            obtain ⟨x, _, hx⟩ := List.mem_map.mp yes
            have eq : j = i := (Request.direct.inj hx).1
            subst j
            exact ⟨0, f, a, rfl, rfl, ha, in_invocation direct req got⟩
          · have no := project children
            split at no <;> simp [req, reading] at no
      · have no := project last
        simp [req, reading] at no
    · split at later
      · obtain ⟨k, g, a, eq, hg, rest⟩ := ih later
        exact ⟨k+1, g, a, by omega, hg, rest⟩
      · contradiction

theorem direct_read (init : Initial) {s : Scenario} {seen fs : List Frame}
    (h : seen <+: fs) (n : Nat) {e : Event} {rd : Read} {i : Nat} {x : Attempt} {fd : Nat}
    (mem : e ∈ trace init s seen n) (req : e.request = .direct i x)
    (got : e.read? = some rd) (via : rd.via = .descriptor fd) :
    ∃ f a, fs[i]? = some f ∧ prepare f = some a ∧ ValidAction f a ∧
      a.tool = .readFile ∧ rd.file.openedAs = work a.first ∧ fd = 2 ∧ rd.want = chunkMax := by
  have verified := prefix_provenance (s := s) init h n
  have auth := verified.origin e mem
  rw [req] at auth
  obtain ⟨f, a, hf, ha, _, hx⟩ := auth
  have arg := direct_args hx
  have read := got
  unfold Event.read? at read
  split at read
  · rename_i d want b hop _
    cases read
    have act := verified.applied e mem _ hop
    rw [req] at act
    cases Option.some.inj act
    have matchArgs : d = 2 ∧ want = 8192 := by
      cases ha : a.tool <;> simp [Direct, ha, Replacement, WriteArg] at arg <;> exact arg
    obtain ⟨rfl, rfl⟩ := matchArgs
    cases via
    have whole : e ∈ events (boot init) (program s seen) := by
      obtain ⟨extra, eq⟩ := List.take_prefix n (program s seen)
      rw [← eq, events_append]
      exact List.mem_append_left _ mem
    rw [program, events_append] at whole
    rcases List.mem_append.mp whole with setup | cmds
    · have no := project setup
      simp [startup, req] at no
    · split at cmds
      · obtain ⟨k, g, a', eq, found, accepted, tool, path⟩ := in_loop cmds req got
        rw [Nat.zero_add] at eq
        subst k
        obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
        exact ⟨_, _, List.prefix_iff_getElem?.mp h i hi, accepted, prepare_safe accepted,
          tool, path, rfl, rfl⟩
      · contradiction
  · cases read
    contradiction
  · contradiction

def BoundRead (s : State) (e : Event) (rd : Read) : Prop :=
  match rd.via with
  | .descriptor fd =>
    s.table.get e.request.owner fd = some rd.file ∧ rd.file.flags.read = true ∧
    ∃ n, e.op = some (.read fd n) ∧ rd.want = min n chunkMax
  | .image =>
    ∃ p args, e.op = some (.exec p args) ∧ s.table.lookup p = some rd.file.inode ∧
      rd.file.openedAs = p ∧ rd.file.pos = 0 ∧ rd.data = s.files rd.file.inode

private theorem bound_observe {s : State} {q : Request} {rd : Read}
    (got : (observe s q).read? = some rd) : BoundRead s (observe s q) rd := by
  simp only [observe, Event.read?] at got
  split at got
  · rename_i fd n obj hop target
    cases got
    rw [hop, resolve] at target
    obtain ⟨file, found, ok⟩ := Option.bind_eq_some_iff.mp target
    split at ok
    · cases ok
      exact ⟨found, by assumption, n, hop, rfl⟩
    · contradiction
  · rename_i p args obj hop target
    cases got
    obtain ⟨i, found, eq⟩ := Option.map_eq_some_iff.mp
      (show existing s.table p = some obj by rwa [hop] at target)
    cases eq
    refine ⟨p, args, hop, found, rfl, rfl, ?_⟩
    simp [target, slice]
  · contradiction

theorem read_binding {s : State} {rs : List Request} {pre post : List Event}
    {e : Event} {rd : Read} (part : events s rs = pre ++ e :: post) (got : e.read? = some rd) :
    BoundRead (run s (pre.map Event.request)) e rd := by
  have eq := (event_at part).2
  rw [← eq] at got ⊢
  exact bound_observe got

end JobChannel.Harness.Workspace
