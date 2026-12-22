import Harness.Proofs.IrqCsHardware

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh.Prefix
open Lean.Order X86 X86.Machine X86.Runtime X86.Helpers
open scoped X86.Machine.Hardware

abbrev Scan := Instruction_Context × InitializedBits 8 × Int × Bool
abbrev PM (α : Type) := PartialSpecM X86.Exception ICpu α
abbrev M (α : Type) := SpecM X86.Exception ICpu α

def Continue : ForInStep Scan → Prop
  | .done _ => True
  | .yield i => i.1.is_mode64 = true

def Scanned (m : PM (ForInStep Scan)) : Prop :=
  ∀ rev s t, Aligned (orient rev s t) (orient rev t s) → ∀ r u, m.run s = some (r,u) →
    ∃ v, m.run t = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u) ∧ ∀ x, r = .ok x → Continue x

theorem loop (i : Scan) (body : Unit → Scan → PM (ForInStep Scan))
    (initial : i.1.is_mode64 = true)
    (good : ∀ b : Scan, b.1.is_mode64 = true → Scanned (body () b)) :
    PartialStable (forIn PartialLoop.mk i body) := by
  suffices ∀ b : Scan, b.1.is_mode64 = true →
      PartialStable (PartialLoop.forIn b body) from this i initial
  refine PartialLoop.forIn.fixpoint_induct body
    (fun k => ∀ b : Scan, b.1.is_mode64 = true → PartialStable (k b))
    (admissible_pi_apply (fun (b : Scan) m => b.1.is_mode64 = true → PartialStable m) ?_) ?_
  · intro b chain hc IH hb
    exact admissibleStable chain hc fun m hm => IH m hm hb
  intro k ih b hb
  intro rev s t rel r u run
  change ((body () b).run s >>= _) = some (r,u) at run
  change ∃ v, ((body () b).run t >>= _) = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u)
  cases eq : (body () b).run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨x,w⟩ := pair
    obtain ⟨z,e,h,hx⟩ := good b hb rev s t rel _ _ eq
    rw [eq] at run
    rw [e]
    cases x with
    | error err =>
      change some (.error err,w) = some (r,u) at run
      cases run
      exact ⟨z,rfl,h⟩
    | ok x =>
      cases x with
      | done d =>
        change some (.ok d,w) = some (r,u) at run
        cases run
        exact ⟨z,rfl,h⟩
      | yield d => exact ih d (hx _ rfl) rev w z h _ _ run

variable {α β : Type}

theorem Scanned.ret (x : ForInStep Scan) (good : Continue x) : Scanned (pure x) := by
  intro rev s t rel r u run
  change some (.ok x,s) = some (r,u) at run
  cases run
  exact ⟨t,rfl,rel,fun _ eq => by cases eq; exact good⟩

theorem Scanned.bind {m : PM α} {k : α → PM (ForInStep Scan)}
    (h : PartialStable m) (hk : ∀ x, Scanned (k x)) : Scanned (m >>= k) := by
  intro rev s t rel r u run
  change (m.run s >>= _) = some (r,u) at run
  change ∃ v, (m.run t >>= _) = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u) ∧ ∀ x, r = .ok x → Continue x
  cases eq : m.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨x,w⟩ := pair
    obtain ⟨z,e,h'⟩ := h rev s t rel _ _ eq
    rw [eq] at run
    rw [e]
    cases x with
    | error err =>
      change some (.error err,w) = some (r,u) at run
      cases run
      exact ⟨z,rfl,h',by intros; contradiction⟩
    | ok x => exact hk x rev w z h' _ _ run

theorem Scanned.branch (p : Prop) [Decidable p] {a b : PM (ForInStep Scan)}
    (ha : Scanned a) (hb : Scanned b) : Scanned (if p then a else b) := by
  split <;> assumption

private def PrefixResult (m : M (Bool × Instruction_Context)) : Prop :=
  ∀ s t, Aligned s t → ∃ b c, m.run s = (.ok (b,c),s) ∧
    m.run t = (.ok (b,c),t) ∧ c.is_mode64 = true

private theorem segment (x : BitVec 8) (c : Instruction_Context) (mode : c.is_mode64 = true) :
    PrefixResult (Decode_Segment_Prefix x c) := by
  intro s t rel
  unfold Decode_Segment_Prefix
  simp only [mode, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases rel <;> repeat' first | split | exact ⟨_,_,rfl,rfl,mode⟩ | exact ⟨_,_,rfl,rfl,rfl⟩

private theorem legacy (x : BitVec 8) (c : Instruction_Context) (mode : c.is_mode64 = true) :
    PrefixResult (Decode_Legacy_Prefix x c) := by
  intro s t rel
  obtain ⟨b,d,e,f,h⟩ := segment x c mode s t rel
  unfold Decode_Legacy_Prefix
  rw [X86Proofs.specM_bind_run _ _ e, X86Proofs.specM_bind_run _ _ f]
  cases b
  · dsimp only
    repeat' first | split | exact ⟨_,_,rfl,rfl,mode⟩ | exact ⟨_,_,rfl,rfl,h⟩
  · exact ⟨_,_,rfl,rfl,h⟩

theorem Scanned.legacyBind (x : BitVec 8) (c : Instruction_Context)
    (mode : c.is_mode64 = true)
    {k : (Bool × Instruction_Context) → PM (ForInStep Scan)}
    (hk : ∀ b d, d.is_mode64 = true → Scanned (k (b,d))) :
    Scanned (liftTotal (Decode_Legacy_Prefix x c) >>= k) := by
  intro rev s t rel r u run
  have pair : ∃ b d, (Decode_Legacy_Prefix x c : M _).run s = (.ok (b,d),s) ∧
      (Decode_Legacy_Prefix x c : M _).run t = (.ok (b,d),t) ∧ d.is_mode64 = true := by
    cases rev
    · exact legacy x c mode s t rel
    · obtain ⟨b,d,e,f,h⟩ := legacy x c mode t s rel
      exact ⟨b,d,f,e,h⟩
  obtain ⟨b,d,e,f,h⟩ := pair
  rw [X86Proofs.partialSpecM_liftTotal_bind_run _ _ e] at run
  rw [X86Proofs.partialSpecM_liftTotal_bind_run _ _ f]
  exact hk b d h rev s t rel _ _ run

theorem Scanned.rex (x : BitVec 8) (c : Instruction_Context) (mode : c.is_mode64 = true)
    {k : Instruction_Context → PM (ForInStep Scan)}
    (hk : ∀ d, d.is_mode64 = true → Scanned (k d)) :
    Scanned (liftM (Decode_REX_Prefix x c) >>= k) := by
  obtain ⟨d,e,h⟩ : ∃ d, Decode_REX_Prefix x c = .ok d ∧ d.is_mode64 = true := ⟨_,rfl,mode⟩
  rw [e]
  exact hk d h

theorem Scanned.clear (c : Instruction_Context) (mode : c.is_mode64 = true)
    {k : Instruction_Context → PM (ForInStep Scan)}
    (hk : ∀ d, d.is_mode64 = true → Scanned (k d)) :
    Scanned (liftM (Clear_REX_Prefix c) >>= k) := by
  obtain ⟨d,e,h⟩ : ∃ d, Clear_REX_Prefix c = .ok d ∧ d.is_mode64 = true := ⟨_,rfl,mode⟩
  rw [e]
  exact hk d h

theorem start {k : Instruction_Context → PM α}
    (hk : ∀ c, c.is_mode64 = true → PartialStable (k c)) :
    PartialStable (liftTotal Initial_Instruction_Context >>= k) := by
  intro rev s t rel r u run
  cases rev
  · change Aligned s t at rel
    cases rel with
    | same => exact ⟨u,run,Aligned.same _⟩
    | live ok =>
      obtain ⟨cm,cm'⟩ := ok.current
      obtain ⟨mode,mode'⟩ := ok.long
      have left : ∃ c, (Initial_Instruction_Context : M _).run s = (.ok c,s) ∧
          (Initial_Instruction_Context : M _).run (gate s) = (.ok c,gate s) ∧ c.is_mode64 = true := by
        unfold Initial_Instruction_Context
        rw [X86Proofs.specM_bind_run (get : M ICpu) _ rfl,
          X86Proofs.specM_bind_run (get : M ICpu) _ rfl,
          X86Proofs.specM_bind_run _ _ cm, X86Proofs.specM_bind_run _ _ cm',
          X86Proofs.specM_bind_run _ _ mode, X86Proofs.specM_bind_run _ _ mode']
        exact ⟨_,rfl,rfl,rfl⟩
      obtain ⟨c, e, f, h⟩ := left
      rw [X86Proofs.partialSpecM_liftTotal_bind_run _ _ e] at run
      rw [X86Proofs.partialSpecM_liftTotal_bind_run _ _ f]
      exact hk _ h false _ _ (.live s ok) _ _ run
  · change Aligned t s at rel
    cases rel with
    | same => exact ⟨u,run,Aligned.same _⟩
    | live ok =>
      obtain ⟨cm,cm'⟩ := ok.current
      obtain ⟨mode,mode'⟩ := ok.long
      have left : ∃ c, (Initial_Instruction_Context : M _).run t = (.ok c,t) ∧
          (Initial_Instruction_Context : M _).run (gate t) = (.ok c,gate t) ∧ c.is_mode64 = true := by
        unfold Initial_Instruction_Context
        rw [X86Proofs.specM_bind_run (get : M ICpu) _ rfl,
          X86Proofs.specM_bind_run (get : M ICpu) _ rfl,
          X86Proofs.specM_bind_run _ _ cm, X86Proofs.specM_bind_run _ _ cm',
          X86Proofs.specM_bind_run _ _ mode, X86Proofs.specM_bind_run _ _ mode']
        exact ⟨_,rfl,rfl,rfl⟩
      obtain ⟨c, e, f, h⟩ := left
      rw [X86Proofs.partialSpecM_liftTotal_bind_run _ _ f] at run
      rw [X86Proofs.partialSpecM_liftTotal_bind_run _ _ e]
      exact hk _ h true _ _ (.live t ok) _ _ run

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh.Prefix
