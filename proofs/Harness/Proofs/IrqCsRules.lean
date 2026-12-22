import Harness.Proofs.IrqCsReady

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh

open X86 X86.Machine X86.Runtime

variable {ε α β γ : Type}

def Stable (a : SpecM ε ICpu α) : Prop :=
  ∀ s t, Aligned s t → ∃ u, a.run t = ((a.run s).1, u) ∧ Aligned (a.run s).2 u

def orient (rev : Bool) (s t : ICpu) : ICpu := if rev then t else s

def PartialStable (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ rev s t, Aligned (orient rev s t) (orient rev t s) → ∀ r u, a.run s = some (r, u) →
    ∃ v, a.run t = some (r, v) ∧ Aligned (orient rev u v) (orient rev v u)

def SameRead (f : ICpu → α) : Prop :=
  ∀ s a lo hi, f (filled s lo hi) = f (masked s a lo hi)

theorem SameRead.eq {f : ICpu → α} (h : SameRead f) {s t : ICpu}
    (rel : Aligned s t) : f t = f s := by
  cases rel.weak with
  | same => rfl
  | refresh s a lo hi => exact h s a lo hi

theorem SameRead.masks {f : ICpu → α}
    (h0 : ∀ s lo hi, f (filled s lo hi) = f (masked s false lo hi))
    (h1 : ∀ s lo hi, f (filled s lo hi) = f (masked s true lo hi)) :
    SameRead f := by
  intro s a lo hi
  cases a
  · exact h0 s lo hi
  · exact h1 s lo hi

namespace Stable

variable {a : SpecM ε ICpu α}

theorem bind {k : α → SpecM ε ICpu β} (ha : Stable a)
    (hk : ∀ x, Stable (k x)) : Stable (a >>= k) := by
  intro s t rel
  obtain ⟨v, h, h'⟩ := ha s t rel
  rcases run : a.run s with ⟨r,u⟩
  rw [run] at h h'
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont]
    at run h ⊢
  rw [run, h]
  cases r with
  | ok x => exact hk x u v h'
  | error => exact ⟨v, rfl, h'⟩

theorem handle {k : Runtime.Error ε → SpecM ε ICpu α} (ha : Stable a)
    (hk : ∀ e, Stable (k e)) : Stable (tryCatch a k) := by
  intro s t rel
  obtain ⟨v, h, h'⟩ := ha s t rel
  rcases run : a.run s with ⟨r,u⟩
  rw [run] at h h'
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at run h ⊢
  rw [run, h]
  cases r with
  | ok x => exact ⟨v, rfl, h'⟩
  | error e => exact hk e u v h'

theorem inspect {k : ICpu → SpecM ε ICpu α}
    (same : SameRead k) (hk : ∀ s, Stable (k s)) : Stable (get >>= k) := by
  intro s t rel
  change ∃ u, (k t).run t = (((k s).run s).1, u) ∧ Aligned ((k s).run s).2 u
  rw [same.eq rel]
  exact hk s s t rel

theorem update (f : ICpu → ICpu)
    (h : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (kept : ∀ s, (f s).CS = s.CS)
    (mode : ∀ s, ((f s).CR0, (f s).IA32_EFER.LMA) = (s.CR0, s.IA32_EFER.LMA)) :
    Stable (ε := ε) (modify f) :=
  fun _ t rel => ⟨f t, rfl, rel.update f h kept mode⟩

theorem overwrite (f : ICpu → ICpu)
    (h : ∀ s c, f {s with CS := c} = f s) : Stable (ε := ε) (modify f) :=
  fun _ t rel => ⟨f t, rfl, rel.write f h⟩

theorem trace (c m : String) : Stable (ε := ε) (traceEvent c m) :=
  by unfold traceEvent; exact update _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem result (x : Except (Runtime.Error ε) α) : Stable (ε := ε) (liftM x) :=
  fun _ t rel => ⟨t, rfl, rel⟩

theorem resultEmpty (x : Except (Runtime.Error Empty) α) :
    Stable (ε := X86.Exception) (liftM x) := fun _ t rel => ⟨t, rfl, rel⟩

theorem resultSameEmpty (x : Except (Runtime.Error Empty) α) :
    Stable (ε := Empty) (liftM x) := fun _ t rel => ⟨t, rfl, rel⟩

theorem diagnostics (text : String) : Stable (ε := ε) (Runtime.print text) :=
  by unfold Runtime.print; exact update _ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem widen {m : SpecM Empty ICpu α} (h : Stable m) :
    Stable (ε := ε) (liftNoSourceException m) := by
  intro s t rel
  obtain ⟨u,run,pair⟩ := h s t rel
  refine ⟨u, ?_, pair⟩
  change (((m.run t).1.mapError Runtime.Error.widen), (m.run t).2) = _
  rw [run]
  rfl

theorem ret (x : α) : Stable (ε := ε) (pure x) := fun _ t rel => ⟨t, rfl, rel⟩

theorem fail (e : Runtime.Error ε) : Stable (α := α) (ε := ε) (throw e) := fun _ t rel => ⟨t, rfl, rel⟩

theorem check (c : Bool) : Stable (ε := ε) (Runtime.assert c) := by
  cases c <;> exact fun _ t rel => ⟨t, rfl, rel⟩

theorem frame (h : ∀ s c, a.run {s with CS := c} =
    ((a.run s).1, {(a.run s).2 with CS := c}))
    (mode : ∀ s, ((a.run s).2.CR0, (a.run s).2.IA32_EFER.LMA) = (s.CR0, s.IA32_EFER.LMA)) :
    Stable a := by
  intro s t rel
  cases rel with
  | same => exact ⟨_, rfl, .same _⟩
  | live ok =>
    have kept : (a.run s).2.CS = s.CS := congrArg (fun x => x.2.CS) (h s s.CS)
    refine ⟨_, ?_, Aligned.live _ (ok.transfer kept (mode s))⟩
    unfold gate
    rw [h s (initializedCs s.CS), kept]

open X86.Helpers
open scoped X86.Machine.Hardware

theorem longBind {k : Bool → SpecM X86.Exception ICpu α}
    (hk : Stable (k true)) : Stable (In_64Bit_Mode >>= k) := by
  intro s t rel
  cases rel with
  | same => exact ⟨_, rfl, .same _⟩
  | live ok =>
    obtain ⟨left, right⟩ := ok.long
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont]
      at left right ⊢
    rw [left, right]
    exact hk _ _ (.live s ok)

theorem modeBind {k : Execution_Mode → SpecM X86.Exception ICpu α}
    (hk : Stable (k .IA32e_Mode)) : Stable (Current_Mode >>= k) := by
  intro s t rel
  cases rel with
  | same => exact ⟨_, rfl, .same _⟩
  | live ok =>
    obtain ⟨left, right⟩ := ok.current
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont]
      at left right ⊢
    rw [left, right]
    exact hk _ _ (.live s ok)

theorem unspecified (size : Int) :
    Stable (ε := ε) (UNSPECIFIED (size := size)) := by
  unfold UNSPECIFIED
  refine bind ?_ (fun _ => frame (fun _ _ => rfl) (fun _ => rfl))
  cases decide (0 ≤ size) <;> exact fun _ t rel => ⟨t, rfl, rel⟩

theorem branch (c : Prop) [Decidable c] {x y : SpecM ε ICpu α}
    (hx : c → Stable x) (hy : ¬ c → Stable y) : Stable (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem list (xs : List α) (init : β) (body : α → β → SpecM ε ICpu (ForInStep β))
    (h : ∀ i b, Stable (body i b)) : Stable (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact ret _
  | cons i is ih =>
    rw [List.forIn_cons]
    refine bind (h i init) fun r => ?_
    cases r with
    | done => exact ret _
    | yield b => exact ih b

theorem range (r : Std.Legacy.Range) (init : β) (body : Nat → β → SpecM ε ICpu (ForInStep β))
    (h : ∀ i b, Stable (body i b)) : Stable (forIn r init body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list _ _ _ h

end Stable

universe u
theorem Stable.wf {ε α : Type} {ι : Type u} (rank : ι → Nat)
    (body : (x : ι) → ((y : ι) → InvImage (· < ·) rank y x → SpecM ε ICpu α) →
      SpecM ε ICpu α)
    (x : ι)
    (step : ∀ i (f : (j : ι) → InvImage (· < ·) rank j i → SpecM ε ICpu α),
      (∀ j h, Stable (f j h)) → Stable (body i f)) :
    Stable (WellFounded.Nat.fix rank body x) := by
  induction x using (measure rank).wf.induction with
  | h i ih =>
    rw [WellFounded.Nat.fix_eq]
    exact step i _ (fun j h => ih j h)

theorem Stable.dependentIf {ε α : Type} (c : Prop) [Decidable c]
    (x : c → SpecM ε ICpu α) (y : ¬ c → SpecM ε ICpu α)
    (hx : ∀ h, Stable (x h)) (hy : ∀ h, Stable (y h)) :
    Stable (dite c x y) := by
  split
  · apply hx
  · apply hy

theorem SameRead.oriented {f : ICpu → α} (h : SameRead f) (rev : Bool) {s t : ICpu}
    (rel : Aligned (orient rev s t) (orient rev t s)) : f t = f s := by
  cases rev
  · exact h.eq rel
  · exact (h.eq rel).symm

namespace PartialStable

variable {a : PartialSpecM ε ICpu α}

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialStable a)
    (hk : ∀ x, PartialStable (k x)) : PartialStable (a >>= k) := by
  intro rev s t rel r u run
  change (a.run s >>= _) = some (r,u) at run
  change ∃ v, (a.run t >>= _) = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u)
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
      exact ⟨z, rfl, h'⟩

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : PartialStable a)
    (hk : ∀ e, PartialStable (k e)) : PartialStable (tryCatch a k) := by
  intro rev s t rel r u run
  change (a.run s >>= _) = some (r,u) at run
  change ∃ v, (a.run t >>= _) = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u)
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,w⟩ := pair
    obtain ⟨z,h,h'⟩ := ha rev s t rel _ _ eq
    rw [eq] at run
    rw [h]
    cases y with
    | error e => exact hk e rev w z h' _ _ run
    | ok x =>
      change some (.ok x, w) = some (r,u) at run
      cases run
      exact ⟨z, rfl, h'⟩

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : SameRead k) (hk : ∀ s, PartialStable (k s)) :
    PartialStable (get >>= k) := by
  intro rev s t rel r u run
  change ∃ v, (k t).run t = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u)
  rw [same.oriented rev rel]
  exact hk s rev s t rel _ _ run

theorem lift {m : SpecM ε ICpu α} (h : Stable m) :
    PartialStable (liftTotal m) := by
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

theorem result (x : PartialResult ε α) : PartialStable (ε := ε) (liftM x) := by
  intro rev s t rel r u run
  change x.run.map (fun a => (a,s)) = some (r,u) at run
  change ∃ v, x.run.map (fun a => (a,t)) = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u)
  obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  rw [ha]
  exact ⟨t, rfl, rel⟩

theorem widen {m : PartialSpecM Empty ICpu α} (h : PartialStable m) :
    PartialStable (ε := ε) (liftPartialNoSourceException m) := by
  intro rev s t rel r u run
  change (m.run s >>= _) = some (r,u) at run
  change ∃ v, (m.run t >>= _) = some (r,v) ∧ Aligned (orient rev u v) (orient rev v u)
  cases eq : m.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,w⟩ := pair
    rw [eq] at run
    change some (y.mapError Runtime.Error.widen, w) = some (r,u) at run
    cases run
    obtain ⟨v, h', p⟩ := h rev s t rel _ _ eq
    rw [h']
    exact ⟨v, rfl, p⟩

theorem update (f : ICpu → ICpu)
    (h : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (kept : ∀ s, (f s).CS = s.CS)
    (mode : ∀ s, ((f s).CR0, (f s).IA32_EFER.LMA) = (s.CR0, s.IA32_EFER.LMA)) :
    PartialStable (ε := ε) (modify f) :=
  lift (Stable.update f h kept mode)

theorem ret (x : α) : PartialStable (ε := ε) (pure x) :=
  lift (Stable.ret x)

theorem fail (e : Runtime.Error ε) : PartialStable (α := α) (ε := ε) (throw e) :=
  lift (Stable.fail e)

theorem check (c : Bool) : PartialStable (ε := ε) (Runtime.assert c) := by
  cases c <;> first | exact fail _ | exact ret _

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialStable x) (hy : ¬ c → PartialStable y) : PartialStable (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem fromExcept (x : Except (Runtime.Error ε) α) :
    PartialStable (ε := ε) (liftM x) := by
  cases x <;> first | exact fail _ | exact ret _

theorem fromEmpty (x : Except (Runtime.Error Empty) α) :
    PartialStable (ε := X86.Exception) (liftM x) := by
  cases x <;> first | exact fail _ | exact ret _

theorem dependentIf (c : Prop) [Decidable c]
    (x : c → PartialSpecM ε ICpu α) (y : ¬ c → PartialSpecM ε ICpu α)
    (hx : ∀ h, PartialStable (x h)) (hy : ∀ h, PartialStable (y h)) :
    PartialStable (dite c x y) := by
  split
  · apply hx
  · apply hy

end PartialStable

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
