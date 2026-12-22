import Harness.Spec.Channel.Harness.Workspace.Refinement
import Harness.Spec.Channel.Harness.Workspace.Children

set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

def commandIndex : Request → Option Nat
  | .direct i _ | .child i _ _ => some i
  | _ => none

theorem call_origin (init : Initial) {s : Scenario} {seen : List Frame} {cs : List Call}
    (h : seen <+: cs.map Call.frame) (n : Nat) {e : Event} {i : Nat}
    (mem : e ∈ trace init s seen n) (idx : commandIndex e.request = some i) :
    ∃ c a, cs[i]? = some c ∧ prepare c.frame = some a ∧ ValidAction c.frame a ∧
      c.tool = a.tool ∧ c.args = c.frame.body := by
  have origin := (prefix_provenance (s := s) init h n).origin e mem
  suffices ∃ f a, (cs.map Call.frame)[i]? = some f ∧ prepare f = some a by
    obtain ⟨f, a, found, parsed⟩ := this
    rw [List.getElem?_map] at found
    obtain ⟨c, atIndex, rfl⟩ := Option.map_eq_some_iff.mp found
    have valid := prepare_safe parsed
    have tag := valid.tool
    rw [Call.frame, Tool.decode_tag] at tag
    exact ⟨c, a, atIndex, parsed, valid, Option.some.inj tag, rfl⟩
  cases eq : e.request <;> rw [eq] at idx origin <;> try contradiction
  all_goals
    cases idx
    obtain ⟨f, a, found, parsed, _⟩ := origin
    exact ⟨f, a, found, parsed⟩

end JobChannel.Harness.Workspace
