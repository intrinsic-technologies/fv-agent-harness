import Harness.Proofs.Startup.Topology
import Harness.Spec.Agent.Roles

set_option autoImplicit false
namespace JobChannel.HTTPS
open _root_.JobChannel.Harness.Isolation Gate

theorem port_iff (s fd : Nat) (e : End) :
    port s fd = some e ↔ owner e = some s ∧ e.fd = fd := by
  constructor
  · intro h
    unfold port at h
    split at h <;> cases h <;> exact ⟨rfl, rfl⟩
  · rintro ⟨own, rfl⟩
    cases e with
    | read f | write f => cases f <;> simp [owner] at own <;> subst s <;> rfl

private theorem finite_check :
    ∀ s : Fin 3, ∀ fd : Fin 4, handoff s fd = (port s fd).map marked := by decide

theorem resolve_boot (s fd : Nat) : handoff s fd = (port s fd).map marked := by
  by_cases h : s < 3 ∧ fd < 4
  · exact finite_check ⟨s,h.1⟩ ⟨fd,h.2⟩
  have zero : fdAt s fd = 0 := by unfold fdAt; split <;> first | rfl | omega
  have empty : port s fd = none := by unfold port; split <;> first | rfl | omega
  simp only [handoff,flagsAt,zero,empty]
  rfl

end JobChannel.HTTPS
