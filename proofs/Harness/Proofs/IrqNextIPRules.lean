import Harness.Proofs.IrqNextIPStable

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.NextIP
open X86 X86.Machine X86.Helpers X86.Runtime
open scoped X86.Machine.Hardware

variable {ε α β γ : Type}

def Done (a : SpecM ε ICpu α) : Prop :=
  ∀ s ip, a.run (putIP ip s) = a.run s ∨
    ∃ e t, a.run s = (.error e,t) ∧ a.run (putIP ip s) = (.error e,putIP ip t)

def PartialDone (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s ip, a.run (putIP ip s) = a.run s ∨
    ∃ e t, a.run s = some (.error e,t) ∧ a.run (putIP ip s) = some (.error e,putIP ip t)

def PartialWeak (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s ip, a.run (putIP ip s) = a.run s ∨
    ∃ x t, a.run s = some (x,t) ∧ a.run (putIP ip s) = some (x,putIP ip t)

theorem PartialStable.none {a : PartialSpecM ε ICpu α} (h : PartialStable a) {s : ICpu}
    (ip : BitVec 64) (src : a.run s = none) : a.run (putIP ip s) = none := by
  cases eq : a.run (putIP ip s) with
  | none => rfl
  | some pair =>
    obtain ⟨r,t⟩ := pair
    have back := h _ s.Next_IP _ _ eq
    rw [show putIP s.Next_IP (putIP ip s) = s from rfl,src] at back
    contradiction

namespace Done
variable {a : SpecM ε ICpu α}

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putIP v s) = f s) :
    Done (ε := ε) (modify f) := by
  intro s v
  left
  exact congrArg (fun x => (Except.ok (),x)) (h s v)

theorem assignment (x : BitVec 64) : Done (Next_IP.assign x) :=
  update _ (fun _ _ => rfl)

theorem bind {k : α → SpecM ε ICpu β} (ha : Stable a) (hk : ∀ x, Done (k x)) :
    Done (a >>= k) := by
  intro s v
  have h := ha s v
  simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at h ⊢
  rw [h]
  cases a s with
  | mk r t =>
    cases r with
    | ok x => exact hk x t v
    | error e => exact .inr ⟨e,t,rfl,rfl⟩

theorem post {k : α → SpecM ε ICpu β} (ha : Done a) : Done (a >>= k) := by
  intro s v
  have h := ha s v
  simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at h ⊢
  rcases h with eq|⟨e,t,eq,hit⟩
  · left; rw [eq]
  · right; rw [eq,hit]; exact ⟨e,t,rfl,rfl⟩

theorem handle {k : Runtime.Error ε → SpecM ε ICpu α} (ha : Done a)
    (hk : ∀ e, Done (k e)) : Done (tryCatch a k) := by
  intro s v
  have h := ha s v
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at h ⊢
  rcases h with eq|⟨e,t,eq,hit⟩
  · left; rw [eq]
  · rw [eq,hit]; exact hk e t v

theorem fail (e : Runtime.Error ε) : Done (α := α) (ε := ε) (throw e) :=
  fun s _ => .inr ⟨e,s,rfl,rfl⟩

theorem inspect {k : ICpu → SpecM ε ICpu α}
    (same : ∀ s v, k (putIP v s) = k s) (hk : ∀ s, Done (k s)) :
    Done (get >>= k) := by
  intro s v
  change (k (putIP v s)).run (putIP v s) = (k s).run s ∨
    ∃ e t, (k s).run s = (.error e,t) ∧ (k (putIP v s)).run (putIP v s) = (.error e,putIP v t)
  rw [same]
  exact hk s s v

theorem unimplemented (msg : String) : Done (Unimplemented_Feature msg false true) :=
  fun s _ => .inr ⟨.externalFailure s!"unimplemented feature: {msg}",s,rfl,rfl⟩

theorem invalid : Done (ε := X86.Exception) (liftM (Report_Invalid_Opcode (α := Unit))) :=
  fun s _ => .inr ⟨.raised (.Exception_Info ⟨UD_Exception,0,0⟩),s,rfl,rfl⟩

theorem branch (c : Prop) [Decidable c] {x y : SpecM ε ICpu α}
    (hx : c → Done x) (hy : ¬ c → Done y) : Done (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem pair (x : α × β) (f : α → β → SpecM ε ICpu γ)
    (h : Done (f x.1 x.2)) : Done (Prod.casesOn x f) := by cases x; exact h

end Done

namespace PartialDone
variable {a : PartialSpecM ε ICpu α}

theorem lift {a : SpecM ε ICpu α} (ha : Done a) : PartialDone (liftTotal a) := by
  intro s v
  rcases ha s v with eq|⟨e,t,h,g⟩
  · exact .inl (congrArg some eq)
  · exact .inr ⟨e,t,congrArg some h,congrArg some g⟩

theorem invalid : PartialDone (ε := X86.Exception) (liftM (Report_Invalid_Opcode (α := Unit))) :=
  fun s _ => .inr ⟨.raised (.Exception_Info ⟨UD_Exception,0,0⟩),s,rfl,rfl⟩

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putIP v s) = f s) :
    PartialDone (ε := ε) (modify f) := lift (Done.update f h)

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialStable a)
    (hk : ∀ x, PartialDone (k x)) : PartialDone (a >>= k) := by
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
    | error e => exact .inr ⟨e,t,rfl,rfl⟩

theorem post {k : α → PartialSpecM ε ICpu β} (ha : PartialDone a) :
    PartialDone (a >>= k) := by
  intro s v
  have h := ha s v
  simp only [Bind.bind,ExceptT.bind,ExceptT.run,ExceptT.mk,StateT.bind,ExceptT.bindCont] at h ⊢
  rcases h with eq|⟨e,t,eq,hit⟩
  · left; rw [eq]
  · right; rw [eq,hit]; exact ⟨e,t,rfl,rfl⟩

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : ∀ s v, k (putIP v s) = k s) (hk : ∀ s, PartialDone (k s)) :
    PartialDone (get >>= k) := by
  intro s v
  change (k (putIP v s)).run (putIP v s) = (k s).run s ∨
    ∃ e t, (k s).run s = some (.error e,t) ∧ (k (putIP v s)).run (putIP v s) = some (.error e,putIP v t)
  rw [same]
  exact hk s s v

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialDone x) (hy : ¬ c → PartialDone y) : PartialDone (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem dependentIf (c : Prop) [Decidable c]
    (x : c → PartialSpecM ε ICpu α) (y : ¬ c → PartialSpecM ε ICpu α)
    (hx : ∀ h, PartialDone (x h)) (hy : ∀ h, PartialDone (y h)) : PartialDone (dite c x y) := by
  split
  · apply hx
  · apply hy

theorem pair (x : α × β) (f : α → β → PartialSpecM ε ICpu γ)
    (h : PartialDone (f x.1 x.2)) : PartialDone (Prod.casesOn x f) := by cases x; exact h

theorem opcode {ι ε α : Type} {x y : ι}
    (a : PartialSpecM ε ICpu α) (h : y = x) (ha : PartialDone a) :
    PartialDone (Eq.ndrec_symm (motive := fun _ : ι => PartialSpecM ε ICpu α) a h) := by
  cases h
  exact ha

end PartialDone
end JobChannel.HTTPS.Agent.Low.NextIP
