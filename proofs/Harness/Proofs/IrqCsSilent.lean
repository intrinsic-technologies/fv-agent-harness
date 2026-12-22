import Harness.Proofs.IrqCsTerminal

set_option autoImplicit false
set_option Elab.async false

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime

variable {ε α β : Type}

def Silent (a : SpecM ε ICpu α) : Prop :=
  ∀ s t, Related s t → ∃ x u v, a.run s = (.ok x,u) ∧ a.run t = (.ok x,v) ∧ Related u v

theorem Silent.terminalFrom {a : SpecM ε ICpu α} (ha : Silent a)
    (s t : ICpu) (h : Related s t) : ∃ v, a.run t = ((a.run s).1,v) ∧
    Outcome (a.run s).1 (a.run s).2 v := by
  obtain ⟨x,u,v,e,f,g⟩ := ha s t h
  rw [e]
  exact ⟨v,f,g⟩

theorem Silent.terminal {a : SpecM ε ICpu α} (ha : Silent a) : Terminal a := by
  intro s t h
  obtain ⟨x,u,v,e,f,g⟩ := ha s t h.weak
  rw [e]
  exact ⟨v, f, g⟩

theorem Silent.ret (x : α) : Silent (ε := ε) (pure x) :=
  fun s t h => ⟨x,s,t,rfl,rfl,h⟩

theorem Silent.bind {a : SpecM ε ICpu α} {k : α → SpecM ε ICpu β}
    (ha : Silent a) (hk : ∀ x, Silent (k x)) : Silent (a >>= k) := by
  intro s t rel
  obtain ⟨x,u,v,e,f,h⟩ := ha s t rel
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont]
    at e f ⊢
  rw [e, f]
  exact hk x u v h

theorem Silent.inspect {k : ICpu → SpecM ε ICpu α}
    (same : SameRead k) (hk : ∀ s, Silent (k s)) : Silent (get >>= k) := by
  intro s t rel
  change ∃ x u v, (k s).run s = (.ok x,u) ∧ (k t).run t = (.ok x,v) ∧ Related u v
  have eq : k t = k s := by
    cases rel with
    | same => rfl
    | refresh s a lo hi => exact same s a lo hi
  rw [eq]
  exact hk s s t rel

theorem Terminal.tail {a : SpecM ε ICpu α} {k : α → SpecM ε ICpu β}
    (ha : Terminal a) (hk : ∀ x, Silent (k x)) : Terminal (a >>= k) := by
  intro s t rel
  obtain ⟨v, h, h'⟩ := ha s t rel
  rcases run : a.run s with ⟨r,u⟩
  rw [run] at h h'
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont]
    at run h ⊢
  rw [run, h]
  cases r with
  | ok x => exact (hk x).terminalFrom u v h'
  | error e => exact ⟨v, rfl, Outcome.error (e := e) (α := α) (s := u) h'⟩

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
