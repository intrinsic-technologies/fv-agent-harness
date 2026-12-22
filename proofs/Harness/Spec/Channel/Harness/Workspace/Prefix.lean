import Harness.Spec.Channel.Harness.Workspace.Origin
import Harness.Spec.Channel.Harness.Workspace.Versions

set_option autoImplicit false
namespace JobChannel.Harness.Workspace

theorem action_ok {t : Table} {r : Request} {op : Op} (h : action t r = some op) :
    r.attempt = some ⟨op, true⟩ ∧ (r.owner = .tools ∨ t.live r.owner = true) := by
  obtain ⟨⟨x, ok⟩, found, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i yes
    simp at yes
    cases h
    exact ⟨by simpa [yes.1] using found, yes.2⟩
  · contradiction

theorem event_action {s : State} {rs : List Request} {e : Event} {op : Op}
    (mem : e ∈ events s rs) (h : e.op = some op) : e.request.attempt = some ⟨op, true⟩ := by
  obtain ⟨pre, post, he⟩ := List.append_of_mem mem
  have eq := (event_at he).2
  have active := congrArg Event.op eq
  exact (action_ok (active.trans h)).1

structure Verified (init : Initial) (s : Scenario) (fs : List Frame) (es : List Event) : Prop where
  ordered : Ordered (es.map Event.request)
  origin : ∀ e ∈ es, Authorized s fs e.request
  applied : ∀ e ∈ es, ∀ op, e.op = some op → e.request.attempt = some ⟨op, true⟩
  reads : ∀ pre e post rd, es = pre ++ e :: post → e.read? = some rd → Explained init pre rd
  contents : ∀ i k, Produced init.files es i k
    (((run (boot init) (es.map Event.request)).files i)[k]?)

theorem prefix_provenance (init : Initial) {s : Scenario} {seen fs : List Frame}
    (h : seen <+: fs) (n : Nat) : Verified init s fs (trace init s seen n) := by
  obtain ⟨order, orig⟩ := prefix_origin (s := s) h n
  unfold trace
  refine ⟨by rwa [requests], ?_, fun _ he _ => event_action he, fun _ _ _ _ => read_source, ?_⟩
  · intro e he
    apply orig
    rw [← requests (boot init) (cut s seen n)]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · rw [requests]
    exact versions (boot init) _

end JobChannel.Harness.Workspace
