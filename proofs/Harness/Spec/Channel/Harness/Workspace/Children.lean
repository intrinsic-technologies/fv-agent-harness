import Harness.Spec.Channel.Harness.Workspace.Parameters

set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

def Launch (e : Event) (i : Nat) : Prop :=
  ∃ x p args, e.request = .direct i x ∧ e.op = some (.exec p args) ∧ e.target.isSome = true

private theorem position_live (t : Table) (who : Owner) (fd pos : Nat) :
    (t.position who fd pos).live = t.live := by
  unfold Table.position
  split <;> rfl

private theorem create_live (t : Table) (b : Binding) (m : Nat) :
    (t.create b m).live = t.live := by
  unfold Table.create
  split <;> rfl

private theorem step_live {s : State} {r : Request} {i pid : Nat}
    (active : (step s r).table.live (.child i pid) = true) :
    (∃ parent, s.table.live (.child i parent) = true) ∨ Launch (observe s r) i := by
  let e := observe s r
  change (advance s.table s.clock e).live (.child i pid) = true at active
  unfold advance at active
  split at active <;> try exact .inl ⟨pid, active⟩
  all_goals try simp only [Table.bind, position_live, create_live] at active
  all_goals try exact .inl ⟨pid, active⟩
  · rename_i child hop
    unfold put at active
    split at active
    · rename_i eq
      have ok : action s.table r = some (.fork child) := hop
      have live := (action_ok ok).2
      change Owner.child i pid = Owner.child (r.rank - 1) child at eq
      change (r.owner != .tools) = true at active
      cases r <;> simp [Request.owner, Request.rank] at active eq live
      rw [eq.1]
      exact .inl ⟨_, live⟩
    · exact .inl ⟨pid, active⟩
  · rename_i p args b hop hb
    split at active
    · rename_i j x hj
      simp only [put] at active
      split at active
      · rename_i eq
        cases eq
        exact .inr ⟨x, p, args, hj, hop, by rw [show (observe s r).target = _ from hb]; rfl⟩
      · exact .inl ⟨pid, active⟩
    · exact .inl ⟨pid, active⟩

private theorem run_live {s : State} {rs : List Request} {i pid : Nat}
    (active : (run s rs).table.live (.child i pid) = true) :
    (∃ parent, s.table.live (.child i parent) = true) ∨ ∃ e ∈ events s rs, Launch e i := by
  induction rs generalizing s with
  | nil => exact .inl ⟨pid, active⟩
  | cons r rs ih =>
    rcases ih (s := step s r) active with ⟨parent, live⟩ | ⟨e, he, start⟩
    · rcases step_live live with before | here
      · exact .inl before
      · exact .inr ⟨_, List.mem_cons_self, here⟩
    · exact .inr ⟨e, List.mem_cons_of_mem _ he, start⟩

theorem child_launch {init : Initial} {rs : List Request} {pre post : List Event}
    {e : Event} {i pid : Nat} {x : Attempt} {op : Op}
    (h : events (boot init) rs = pre ++ e :: post) (who : e.request = .child i pid x)
    (ok : e.op = some op) : ∃ launch ∈ pre, Launch launch i := by
  obtain ⟨earlier, here⟩ := event_at h
  have live := (action_ok ((congrArg Event.op here).trans ok)).2
  rw [who] at live
  change Owner.child i pid = .tools ∨ _ at live
  rcases run_live (i := i) (pid := pid) (live.resolve_left (by simp)) with
    ⟨parent, start⟩ | past
  · contradiction
  · rwa [earlier] at past

def Justified (s : Scenario) (fs : List Frame) (pre : List Event) (r : Request) (op : Op) : Prop :=
  match r with
  | .setup i _ => ∃ f, s.files[i]? = some f ∧ Setup f op
  | .direct i _ => ∃ f a, fs[i]? = some f ∧ prepare f = some a ∧ ValidAction f a ∧ Direct a op
  | .child i _ _ =>
    ∃ f a, fs[i]? = some f ∧ prepare f = some a ∧ ValidAction f a ∧ a.tool = .run ∧
      ∃ start ∈ pre, start.request = .direct i ⟨.exec compiler (argv a), true⟩ ∧
        start.op = some (.exec compiler (argv a)) ∧ start.target.isSome = true
  | _ => False

theorem effect_origin (init : Initial) {s : Scenario} {seen fs : List Frame}
    (h : seen <+: fs) (n : Nat) {pre post : List Event} {e : Event} {op : Op}
    (part : trace init s seen n = pre ++ e :: post) (active : e.op = some op) :
    Justified s fs pre e.request op := by
  have verified := prefix_provenance (s := s) init h n
  have mem : e ∈ trace init s seen n := by rw [part]; simp
  have src := verified.origin e mem
  have applied := verified.applied e mem op active
  cases who : e.request <;> rw [who] at src applied
  case setup i x =>
    obtain ⟨f, hf, call⟩ := src
    cases Option.some.inj applied
    exact ⟨f, hf, setup_args call⟩
  case direct i x =>
    obtain ⟨f, a, hf, ha, valid, call⟩ := src
    cases Option.some.inj applied
    exact ⟨f, a, hf, ha, valid, direct_args call⟩
  case child i pid x =>
    obtain ⟨f, a, hf, ha, valid, run, _⟩ := src
    obtain ⟨start, before, y, p, args, req, launch, target⟩ := child_launch part who active
    have prior : start ∈ trace init s seen n := by rw [part]; simp [before]
    have auth := verified.origin start prior
    have act := verified.applied start prior _ launch
    rw [req] at auth act
    obtain ⟨g, a', hg, ha', _, exec⟩ := auth
    have eq : f = g := Option.some.inj (hf.symm.trans hg)
    subst g
    have eq : a = a' := Option.some.inj (ha.symm.trans ha')
    subst a'
    cases Option.some.inj act
    have direct := direct_args exec
    simp [Direct, run] at direct
    obtain ⟨rfl, rfl⟩ := direct
    exact ⟨f, a, hf, ha, valid, run, start, before, req, launch, target⟩
  all_goals contradiction

end JobChannel.Harness.Workspace
