import Harness.Proofs.IrqNextIPRules

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.NextIP.PartialWeak
open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Machine.Hardware

variable {ε α β : Type} {a : PartialSpecM ε ICpu α}

theorem ofStable (ha : PartialStable a) : PartialWeak a := by
  intro s v
  cases eq : a.run s with
  | none => exact .inl (ha.none v eq)
  | some pair =>
    obtain ⟨y,t⟩ := pair
    exact .inr ⟨y,t,rfl,ha s v _ _ eq⟩

theorem call {k : α → PartialSpecM ε ICpu β} (ha : PartialDone a) :
    PartialWeak (a >>= k) := by
  intro s v
  rcases PartialDone.post (k := k) ha s v with eq|⟨e,t,eq,hit⟩
  · exact .inl eq
  · exact .inr ⟨.error e,t,eq,hit⟩

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialStable a)
    (hk : ∀ x, PartialWeak (k x)) : PartialWeak (a >>= k) := by
  intro s v
  cases eq : a.run s with
  | none =>
    have h := ha.none v eq
    left
    change (a.run (putIP v s) >>= _) = (a.run s >>= _)
    rw [h,eq]
  | some pair =>
    obtain ⟨y,t⟩ := pair
    have h := ha s v _ _ eq
    simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at h eq ⊢
    rw [h,eq]
    cases y with
    | ok x => exact hk x t v
    | error e => exact .inr ⟨.error e,t,rfl,rfl⟩

theorem after {k : α → PartialSpecM ε ICpu β} (ha : PartialWeak a)
    (hk : ∀ x, PartialStable (k x)) : PartialWeak (a >>= k) := by
  intro s v
  have h := ha s v
  simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at h ⊢
  rcases h with eq|⟨y,t,eq,hit⟩
  · left; rw [eq]
  · rw [eq,hit]
    cases y with
    | ok x => exact ofStable (hk x) t v
    | error e => exact .inr ⟨.error e,t,rfl,rfl⟩

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : ∀ s v, k (putIP v s) = k s) (hk : ∀ s, PartialWeak (k s)) :
    PartialWeak (get >>= k) := by
  intro s v
  change (k (putIP v s)).run (putIP v s) = (k s).run s ∨
    ∃ y t, (k s).run s = some (y,t) ∧ (k (putIP v s)).run (putIP v s) = some (y,putIP v t)
  rw [same]
  exact hk s s v

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialWeak x) (hy : ¬ c → PartialWeak y) : PartialWeak (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : PartialWeak a)
    (hk : ∀ e, PartialStable (k e)) : PartialWeak (tryCatch a k) := by
  intro s v
  have h := ha s v
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at h ⊢
  rcases h with eq|⟨y,t,eq,hit⟩
  · left; rw [eq]
  · rw [eq,hit]
    cases y with
    | error e => exact ofStable (hk e) t v
    | ok x => exact .inr ⟨.ok x,t,rfl,rfl⟩

end JobChannel.HTTPS.Agent.Low.NextIP.PartialWeak
