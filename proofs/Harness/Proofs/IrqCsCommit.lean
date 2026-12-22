import Harness.Proofs.IrqCsSilent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime

variable {ε α β γ : Type}

namespace Terminal

theorem finish {a : SpecM ε ICpu Unit} (ha : Terminal a) :
    Terminal (a >>= fun _ => pure ()) := tail ha (fun _ => Silent.ret ())

theorem branch (c : Prop) [Decidable c] {x y : SpecM ε ICpu α}
    (hx : c → Terminal x) (hy : ¬ c → Terminal y) : Terminal (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end Terminal

namespace PartialTerminal

variable {a : PartialSpecM ε ICpu α}

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialStable a)
    (hk : ∀ x, PartialTerminal (k x)) : PartialTerminal (a >>= k) := by
  intro rev s t rel r u run
  change (a.run s >>= _) = some (r,u) at run
  change ∃ v, (a.run t >>= _) = some (r,v) ∧ Outcome r (orient rev u v) (orient rev v u)
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,w⟩ := pair
    obtain ⟨z,h,h'⟩ := ha rev s t rel _ _ eq
    rw [eq] at run
    rw [h]
    cases y with
    | ok x => exact hk x rev w z h' _ _ run
    | error e =>
      change some (.error e, w) = some (r,u) at run
      cases run
      exact ⟨z, rfl, h'.outcome _⟩

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : SameRead k) (hk : ∀ s, PartialTerminal (k s)) :
    PartialTerminal (get >>= k) := by
  intro rev s t rel r u run
  change ∃ v, (k t).run t = some (r,v) ∧ Outcome r (orient rev u v) (orient rev v u)
  rw [same.oriented rev rel]
  exact hk s rev s t rel _ _ run

theorem fromTotal (a : SpecM ε ICpu α) (h : Terminal a) :
    PartialTerminal (ε := ε) (liftM a) := lift h

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialTerminal x) (hy : ¬ c → PartialTerminal y) : PartialTerminal (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem dependentIf (c : Prop) [Decidable c]
    (x : c → PartialSpecM ε ICpu α) (y : ¬ c → PartialSpecM ε ICpu α)
    (hx : ∀ h, PartialTerminal (x h)) (hy : ∀ h, PartialTerminal (y h)) :
    PartialTerminal (dite c x y) := by
  split
  · apply hx
  · apply hy

end PartialTerminal

theorem PartialTerminal.opcode {ι ε α : Type} {x y : ι}
    (a : PartialSpecM ε ICpu α) (h : y = x) (ha : PartialTerminal a) :
    PartialTerminal
      (Eq.ndrec_symm (motive := fun _ : ι => PartialSpecM ε ICpu α) a h) := by
  cases h
  exact ha

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
