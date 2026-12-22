import Kernel.Spec.Platform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000

namespace JobChannel.HTTPS.Agent.Low.IrqTransport

abbrev ICpu := X86.State Kernel.Spec.Uart.Bus

def IrqBindings (L : Kernel.Spec.Layout.LayoutConfig) (sb : Kernel.Spec.Platform.StaticPlatformBindings) :=
  sb.ValidForLayout L ∧ Kernel.Spec.Platform.NumericalPureTotalFor Kernel.Spec.Uart.Bus sb.numerical

open X86 X86.Machine X86.Runtime

variable {ε α β γ : Type}

abbrev MonitorState := BitVec 64 × Bool × Bool
abbrev Patch := (X86.Helpers.Asynchronous_Event_Type × Int) × Option MonitorState

def monitorState {σ : Type} (s : X86.State σ) : MonitorState :=
  (s.«Monitor::Address»,s.«Monitor::Is_Armed»,s.«Monitor::Is_User_Monitor»)

def putMonitor {σ : Type} (m : MonitorState) (s : X86.State σ) : X86.State σ :=
  {s with
    «Monitor::Address» := m.1
    «Monitor::Is_Armed» := m.2.1
    «Monitor::Is_User_Monitor» := m.2.2}

def putEvent (v : X86.Helpers.Asynchronous_Event_Type × Int) (s : ICpu) : ICpu :=
  { s with Current_Event := v.1, Interrupt_Vector := v.2 }

def putPatch (v : Patch) (s : ICpu) : ICpu :=
  putMonitor (v.2.getD (monitorState s)) (putEvent v.1 s)

def Stable (a : SpecM ε ICpu α) : Prop :=
  ∀ s v, a.run (putPatch v s) = ((a.run s).1, putPatch v (a.run s).2)

def PartialStable (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s v r t, a.run s = some (r, t) → a.run (putPatch v s) = some (r, putPatch v t)

namespace Stable

variable {a : SpecM ε ICpu α}

theorem bind {k : α → SpecM ε ICpu β} (ha : Stable a)
    (hk : ∀ x, Stable (k x)) : Stable (a >>= k) := by
  intro s v
  have h := ha s v
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont] at h ⊢
  rw [h]
  cases a s with
  | mk r t =>
    cases r with
    | error => rfl
    | ok x => exact hk x t v

theorem handle {k : Runtime.Error ε → SpecM ε ICpu α} (ha : Stable a)
    (hk : ∀ e, Stable (k e)) : Stable (tryCatch a k) := by
  intro s v
  have h := ha s v
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at h ⊢
  rw [h]
  cases a s with
  | mk r t =>
    cases r with
    | ok => rfl
    | error e => exact hk e t v

theorem inspect {k : ICpu → SpecM ε ICpu α}
    (same : ∀ s v, k (putPatch v s) = k s) (hk : ∀ s, Stable (k s)) :
    Stable (get >>= k) := by
  intro s v
  change (k (putPatch v s)).run (putPatch v s) =
    (((k s).run s).1, putPatch v ((k s).run s).2)
  rw [same s v]
  exact hk s s v

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putPatch v s) = putPatch v (f s)) :
    Stable (ε := ε) (modify f) := by
  intro s v
  change (Except.ok (), f (putPatch v s)) = (Except.ok (), putPatch v (f s))
  rw [h]

theorem trace (c m : String) : Stable (ε := ε) (traceEvent c m) := fun _ _ => rfl

theorem result (x : Except (Runtime.Error ε) α) : Stable (ε := ε) (liftM x) :=
  fun _ _ => rfl

theorem resultSameEmpty (x : Except (Runtime.Error Empty) α) :
    Stable (ε := Empty) (liftM x) := fun _ _ => rfl

theorem diagnostics (text : String) : Stable (ε := ε) (Runtime.print text) := fun _ _ => rfl

theorem widen {m : SpecM Empty ICpu α} (h : Stable m) :
    Stable (ε := ε) (liftNoSourceException m) := by
  intro s v
  change (((m.run (putPatch v s)).1.mapError Runtime.Error.widen), (m.run (putPatch v s)).2) = _
  rw [h]
  rfl

theorem ret (x : α) : Stable (ε := ε) (pure x) := fun _ _ => rfl

theorem fail (e : Runtime.Error ε) : Stable (α := α) (ε := ε) (throw e) := fun _ _ => rfl

theorem check (c : Bool) : Stable (ε := ε) (Runtime.assert c) := by
  cases c <;> exact fun _ _ => rfl

theorem unspecified (size : Int) :
    Stable (ε := ε) (UNSPECIFIED (size := size)) := by
  unfold UNSPECIFIED
  refine bind ?_ (fun _ _ _ => rfl)
  cases decide (0 ≤ size) <;> exact fun _ _ => rfl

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

theorem Stable.pair {ε α β γ : Type} (x : α × β) (f : α → β → SpecM ε ICpu γ)
    (h : Stable (f x.1 x.2)) : Stable (Prod.casesOn x f) := by
  cases x
  exact h

theorem Stable.subtype {ε α β : Type} {p : α → Prop}
    (x : Subtype p) (f : ∀ y, p y → SpecM ε ICpu β)
    (h : Stable (f x.val x.property)) : Stable (Subtype.casesOn x f) := by
  cases x
  exact h

namespace PartialStable

variable {a : PartialSpecM ε ICpu α}

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialStable a)
    (hk : ∀ x, PartialStable (k x)) : PartialStable (a >>= k) := by
  intro s v r t run
  change (a.run s >>= _) = some (r,t) at run
  change (a.run (putPatch v s) >>= _) = _
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    rw [ha s v _ _ eq]
    cases y with
    | ok x => exact hk x u v _ _ run
    | error e =>
      change some (.error e, u) = some (r,t) at run
      cases run
      rfl

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : PartialStable a)
    (hk : ∀ e, PartialStable (k e)) : PartialStable (tryCatch a k) := by
  intro s v r t run
  change (a.run s >>= _) = some (r,t) at run
  change (a.run (putPatch v s) >>= _) = _
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    rw [ha s v _ _ eq]
    cases y with
    | error e => exact hk e u v _ _ run
    | ok x =>
      change some (.ok x, u) = some (r,t) at run
      cases run
      rfl

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : ∀ s v, k (putPatch v s) = k s) (hk : ∀ s, PartialStable (k s)) :
    PartialStable (get >>= k) := by
  intro s v r t run
  change (k (putPatch v s)).run (putPatch v s) = _
  rw [same s v]
  exact hk s s v _ _ run

theorem lift {m : SpecM ε ICpu α} (h : Stable m) :
    PartialStable (liftTotal m) := by
  intro s v r t run
  have eq : m.run s = (r,t) := Option.some.inj run
  change some (m.run (putPatch v s)) = _
  rw [h, eq]

theorem result (x : PartialResult ε α) : PartialStable (ε := ε) (liftM x) := by
  intro s v r t run
  change x.run.map (fun a => (a,s)) = some (r,t) at run
  change x.run.map (fun a => (a,putPatch v s)) = _
  obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  rw [ha]
  rfl

theorem widen {m : PartialSpecM Empty ICpu α} (h : PartialStable m) :
    PartialStable (ε := ε) (liftPartialNoSourceException m) := by
  intro s v r t run
  change (m.run s >>= _) = some (r,t) at run
  change (m.run (putPatch v s) >>= _) = _
  cases eq : m.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    rw [h s v _ _ eq]
    change some (y.mapError Runtime.Error.widen, u) = some (r,t) at run
    cases run
    rfl

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putPatch v s) = putPatch v (f s)) :
    PartialStable (ε := ε) (modify f) := lift (Stable.update f h)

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

theorem dependentIf (c : Prop) [Decidable c]
    (x : c → PartialSpecM ε ICpu α) (y : ¬ c → PartialSpecM ε ICpu α)
    (hx : ∀ h, PartialStable (x h)) (hy : ∀ h, PartialStable (y h)) :
    PartialStable (dite c x y) := by
  split
  · apply hx
  · apply hy

theorem pair (x : α × β) (f : α → β → PartialSpecM ε ICpu γ)
    (h : PartialStable (f x.1 x.2)) : PartialStable (Prod.casesOn x f) := by
  cases x
  exact h

end PartialStable

end JobChannel.HTTPS.Agent.Low.IrqTransport
