import Harness.Proofs.IrqCsRules

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime

variable {ε α β γ : Type}

def Outcome (r : Except (Runtime.Error ε) α) (s t : ICpu) : Prop :=
  match r with
  | .error (.raised _) => Aligned s t
  | _ => Related s t

def Terminal (a : SpecM ε ICpu α) : Prop :=
  ∀ s t, Aligned s t → ∃ u, a.run t = ((a.run s).1, u) ∧
    Outcome (a.run s).1 (a.run s).2 u

def PartialTerminal (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ rev s t, Aligned (orient rev s t) (orient rev t s) → ∀ r u, a.run s = some (r,u) →
    ∃ v, a.run t = some (r,v) ∧ Outcome r (orient rev u v) (orient rev v u)

theorem Aligned.outcome {s t : ICpu} (h : Aligned s t)
    (r : Except (Runtime.Error ε) α) : Outcome r s t := by
  cases r with
  | ok => exact h.weak
  | error e => cases e <;> first | exact h | exact h.weak

theorem Outcome.error {e : Runtime.Error ε} {s t : ICpu}
    (h : Outcome (α := α) (.error e) s t) : Outcome (α := β) (.error e) s t := by
  cases e <;> exact h

theorem Stable.terminal {a : SpecM ε ICpu α} (h : Stable a) : Terminal a := by
  intro s t live
  obtain ⟨v,run,ok⟩ := h s t live
  exact ⟨v,run,ok.outcome _⟩

theorem PartialStable.terminal {a : PartialSpecM ε ICpu α} (h : PartialStable a) :
    PartialTerminal a := by
  intro rev s t live r u run
  obtain ⟨v,step,ok⟩ := h rev s t live _ _ run
  exact ⟨v,step,ok.outcome _⟩

theorem Terminal.bind {a : SpecM ε ICpu α} {k : α → SpecM ε ICpu β}
    (ha : Stable a) (hk : ∀ x, Terminal (k x)) : Terminal (a >>= k) := by
  intro s t rel
  obtain ⟨v, h, h'⟩ := ha s t rel
  rcases run : a.run s with ⟨r,u⟩
  rw [run] at h h'
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont]
    at run h ⊢
  rw [run, h]
  cases r with
  | ok x => exact hk x u v h'
  | error e => exact ⟨v, rfl, h'.outcome _⟩

theorem Terminal.inspect {k : ICpu → SpecM ε ICpu α}
    (same : SameRead k) (hk : ∀ s, Terminal (k s)) : Terminal (get >>= k) := by
  intro s t rel
  change ∃ u, (k t).run t = (((k s).run s).1, u) ∧ Outcome ((k s).run s).1 ((k s).run s).2 u
  rw [same.eq rel]
  exact hk s s t rel

theorem Terminal.update (f : ICpu → ICpu)
    (kept : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (cs : ∀ s, (f s).CS = s.CS) : Terminal (ε := ε) (modify f) :=
  fun _ t rel => ⟨f t, rfl, rel.weak.update f kept cs⟩

theorem PartialTerminal.lift {m : SpecM ε ICpu α} (h : Terminal m) :
    PartialTerminal (liftTotal m) := by
  intro rev s t rel r u run
  have eq : m.run s = (r,u) := Option.some.inj run
  cases rev
  · obtain ⟨v, h', p⟩ := h s t rel
    rw [eq] at h' p
    exact ⟨v, congrArg some h', p⟩
  · obtain ⟨v, h', p⟩ := h t s rel
    rw [eq] at h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
    exact ⟨(m.run t).2, rfl, p⟩

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
