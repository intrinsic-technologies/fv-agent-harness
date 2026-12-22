import Kernel.Spec.Platform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.IrqLatch

abbrev ICpu := X86.State Kernel.Spec.Uart.Bus

def IrqBindings (L : Kernel.Spec.Layout.LayoutConfig) (sb : Kernel.Spec.Platform.StaticPlatformBindings) :=
  sb.ValidForLayout L ∧ Kernel.Spec.Platform.NumericalPureTotalFor Kernel.Spec.Uart.Bus sb.numerical

open X86 X86.Machine X86.Runtime X86.Helpers

def replay (m : Ram) (xs : List (BitVec 64 × UInt8)) : Ram :=
  xs.foldl (fun a p => a.insert p.1 p.2) m

def Effect (s t : ICpu) : Prop :=
  (t.Current_Event = .NMI_Event → s.Current_Event = .NMI_Event) ∧
  (s.Event_Blocked.NMI_BLOCKED = false → t.Event_Blocked.NMI_BLOCKED = true →
    s.Current_Event = .NMI_Event ∧ t.Current_Event ≠ .NMI_Event) ∧
  (∀ a : BitVec 64, (∀ b, (a,b) ∉ t.external.storesRev) →
    (∀ b, (a,b) ∉ s.external.storesRev) ∧ t.external.ram[a]? = s.external.ram[a]?) ∧
  (∀ a : BitVec 64, (s.external.ram[a]?).isSome → (t.external.ram[a]?).isSome) ∧
  ∃ xs, t.external.storesRev = xs ++ s.external.storesRev ∧
    t.external.ram = replay s.external.ram xs.reverse

theorem Effect.same (s : ICpu) : Effect s s :=
  ⟨id,fun a b => Bool.noConfusion (a.symm.trans b),fun _ h => ⟨h,rfl⟩,fun _ h => h,[],rfl,rfl⟩

theorem Effect.trans {s t u : ICpu} (h : Effect s t) (k : Effect t u) : Effect s u := by
  refine ⟨h.1 ∘ k.1,?_,?_,fun a live => k.2.2.2.1 a (h.2.2.2.1 a live),?_⟩
  · intro off on'
    cases he : t.Event_Blocked.NMI_BLOCKED with
    | false =>
      have hk := k.2.1 he on'
      exact ⟨h.1 hk.1,hk.2⟩
    | true =>
      have hh := h.2.1 off he
      exact ⟨hh.1,hh.2 ∘ k.1⟩
  · intro a none
    obtain ⟨hn,hu⟩ := k.2.2.1 a none
    obtain ⟨hs,ht⟩ := h.2.2.1 a hn
    exact ⟨hs,hu.trans ht⟩
  · obtain ⟨xs,hx,ex⟩ := h.2.2.2.2
    obtain ⟨ys,hy,ey⟩ := k.2.2.2.2
    refine ⟨ys ++ xs, by rw [hy,hx,List.append_assoc],?_⟩
    rw [ey,ex,List.reverse_append]
    exact (List.foldl_append).symm

variable {ε α β : Type}

def Keeps (a : SpecM ε ICpu α) : Prop :=
  ∀ s, Effect s (a.run s).2

def PartialKeeps (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s r t, a.run s = some (r, t) → Effect s t

namespace Keeps
variable {a : SpecM ε ICpu α}

theorem bind {k : α → SpecM ε ICpu β} (ha : Keeps a)
    (hk : ∀ x, Keeps (k x)) : Keeps (a >>= k) := by
  intro s
  have h := ha s
  rcases run : a.run s with ⟨r,t⟩
  rw [run] at h
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont] at run ⊢
  rw [run]
  cases r with
  | error => exact h
  | ok x => exact h.trans (hk x t)

theorem handle {k : Runtime.Error ε → SpecM ε ICpu α} (ha : Keeps a)
    (hk : ∀ e, Keeps (k e)) : Keeps (tryCatch a k) := by
  intro s
  have h := ha s
  rcases run : a.run s with ⟨r,t⟩
  rw [run] at h
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at run ⊢
  rw [run]
  cases r with
  | ok => exact h
  | error e => exact h.trans (hk e t)

theorem read : Keeps (ε := ε) (get : SpecM ε ICpu ICpu) :=
  fun s => Effect.same s

theorem update (f : ICpu → ICpu) (h : ∀ s, Effect s (f s)) :
    Keeps (ε := ε) (modify f) := by
  intro s
  exact h s

theorem trace (c m : String) : Keeps (ε := ε) (traceEvent c m) :=
  fun s => Effect.same s

theorem result (x : Except (Runtime.Error ε) α) : Keeps (ε := ε) (liftM x) :=
  fun s => Effect.same s

theorem widen {m : SpecM Empty ICpu α} (h : Keeps m) :
    Keeps (ε := ε) (liftNoSourceException m) := fun s => h s

theorem unspecified (size : Int) :
    Keeps (ε := ε) (UNSPECIFIED (size := size)) := by
  unfold UNSPECIFIED
  refine bind ?_ (fun _ s => Effect.same s)
  cases decide (0 ≤ size) <;> exact fun s => Effect.same s

theorem ret (x : α) : Keeps (ε := ε) (pure x) := fun s => Effect.same s
theorem fail (e : Runtime.Error ε) : Keeps (α := α) (ε := ε) (throw e) :=
  fun s => Effect.same s
theorem check (c : Bool) : Keeps (ε := ε) (Runtime.assert c) := by
  cases c <;> exact fun s => Effect.same s

theorem branch (c : Prop) [Decidable c] {x y : SpecM ε ICpu α}
    (hx : c → Keeps x) (hy : ¬ c → Keeps y) : Keeps (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem list (xs : List α) (init : β) (body : α → β → SpecM ε ICpu (ForInStep β))
    (h : ∀ i b, Keeps (body i b)) : Keeps (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact ret _
  | cons i is ih =>
    rw [List.forIn_cons]
    refine bind (h i init) fun r => ?_
    cases r with
    | done => exact ret _
    | yield b => exact ih b

theorem range (r : Std.Legacy.Range) (init : β) (body : Nat → β → SpecM ε ICpu (ForInStep β))
    (h : ∀ i b, Keeps (body i b)) : Keeps (forIn r init body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list _ _ _ h

end Keeps

namespace PartialKeeps
variable {a : PartialSpecM ε ICpu α}

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialKeeps a)
    (hk : ∀ x, PartialKeeps (k x)) : PartialKeeps (a >>= k) := by
  intro s r t run
  change (a.run s >>= _) = some (r,t) at run
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    have h := ha _ _ _ eq
    cases y with
    | ok x => exact h.trans (hk x u _ _ run)
    | error e =>
      change some (.error e, u) = some (r,t) at run
      cases run
      exact h

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : PartialKeeps a)
    (hk : ∀ e, PartialKeeps (k e)) : PartialKeeps (tryCatch a k) := by
  intro s r t run
  change (a.run s >>= _) = some (r,t) at run
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    have h := ha _ _ _ eq
    cases y with
    | error e => exact h.trans (hk e u _ _ run)
    | ok x =>
      change some (.ok x, u) = some (r,t) at run
      cases run
      exact h

theorem lift {m : SpecM ε ICpu α} (h : Keeps m) :
    PartialKeeps (liftTotal m) := by
  intro s r t run
  have eq : m.run s = (r,t) := Option.some.inj run
  have h' := h s
  rw [eq] at h'
  exact h'

theorem result (x : PartialResult ε α) : PartialKeeps (ε := ε) (liftM x) := by
  intro s r t run
  change x.run.map (fun v => (v,s)) = some (r,t) at run
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  exact Effect.same _

theorem widen {m : PartialSpecM Empty ICpu α} (h : PartialKeeps m) :
    PartialKeeps (ε := ε) (liftPartialNoSourceException m) := by
  intro s r t run
  change (m.run s >>= _) = some (r,t) at run
  cases eq : m.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    change some (y.mapError Runtime.Error.widen, u) = some (r,t) at run
    cases run
    exact h s y _ eq

theorem read : PartialKeeps (get : PartialSpecM ε ICpu ICpu) :=
  lift Keeps.read

theorem update (f : ICpu → ICpu) (h : ∀ s, Effect s (f s)) :
    PartialKeeps (ε := ε) (modify f) := lift (Keeps.update f h)

theorem ret (x : α) : PartialKeeps (ε := ε) (pure x) :=
  lift (Keeps.ret x)

theorem fail (e : Runtime.Error ε) : PartialKeeps (α := α) (ε := ε) (throw e) :=
  lift (Keeps.fail e)

theorem check (c : Bool) : PartialKeeps (ε := ε) (Runtime.assert c) := by
  cases c <;> first | exact fail _ | exact ret _

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialKeeps x) (hy : ¬ c → PartialKeeps y) : PartialKeeps (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

end PartialKeeps

theorem Keeps.getThe {ε : Type} :
    Keeps (ε := ε) (_root_.getThe ICpu : SpecM ε ICpu ICpu) :=
  fun s => Effect.same s

theorem Keeps.diagnostics {ε : Type} (text : String) :
    Keeps (ε := ε) (Runtime.print text) := fun s => Effect.same s

universe u
theorem Keeps.wf {ε α : Type} {ι : Type u} (rank : ι → Nat)
    (body : (x : ι) → ((y : ι) → InvImage (· < ·) rank y x → SpecM ε ICpu α) →
      SpecM ε ICpu α)
    (x : ι)
    (step : ∀ i (f : (j : ι) → InvImage (· < ·) rank j i → SpecM ε ICpu α),
      (∀ j h, Keeps (f j h)) → Keeps (body i f)) :
    Keeps (WellFounded.Nat.fix rank body x) := by
  induction x using (measure rank).wf.induction with
  | h i ih =>
    rw [WellFounded.Nat.fix_eq]
    exact step i _ (fun j h => ih j h)

theorem Keeps.same {ε α : Type} {a : SpecM ε ICpu α}
    (h : ∀ s, Effect s (a.run s).2) : Keeps a := by
  exact h

theorem Keeps.dependentIf {ε α : Type} (c : Prop) [Decidable c]
    (x : c → SpecM ε ICpu α) (y : ¬ c → SpecM ε ICpu α)
    (hx : ∀ h, Keeps (x h)) (hy : ∀ h, Keeps (y h)) :
    Keeps (dite c x y) := by
  split
  · apply hx
  · apply hy

theorem Keeps.pair {ε α β γ : Type} (x : α × β) (f : α → β → SpecM ε ICpu γ)
    (h : Keeps (f x.1 x.2)) : Keeps (Prod.casesOn x f) := by
  cases x
  exact h

theorem Keeps.subtype {ε α β : Type} {p : α → Prop}
    (x : Subtype p) (f : ∀ y, p y → SpecM ε ICpu β)
    (h : Keeps (f x.val x.property)) : Keeps (Subtype.casesOn x f) := by
  cases x
  exact h

open Lean.Order
open PartialKeeps

theorem admissibleEffect :
    admissible (fun m : PartialSpecM ε ICpu α => PartialKeeps m) := by
  let P := fun (s : ICpu) (v : Option (Except (Runtime.Error ε) α × ICpu)) =>
    ∀ r t, v = some (r,t) → Effect s t
  exact admissible_pi_apply P (fun _ => admissible_pi _ (fun _ =>
    admissible_pi _ (fun _ => Option.admissible_eq_some _ _)))

theorem partialLoop (body : Unit → α → PartialSpecM ε ICpu (ForInStep α))
    (h : ∀ i, PartialKeeps (body () i)) :
    ∀ i, PartialKeeps (PartialLoop.forIn i body) := by
  refine PartialLoop.forIn.fixpoint_induct body (fun k => ∀ i, PartialKeeps (k i))
    (admissible_pi_apply (fun _ m => PartialKeeps m) (fun _ => admissibleEffect)) ?_
  intro k ih i
  refine PartialKeeps.bind (h i) fun r => ?_
  cases r with
  | done x => exact ret x
  | yield x => exact ih x

set_option maxHeartbeats 900000 in
theorem handleException
    [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] [Handle_Vectored_Event.Semantics Kernel.Spec.Uart.Bus]
    [Accelerate (Is_64Bit_Code_Segment.source (σ := Kernel.Spec.Uart.Bus))]
    (cpu : Keeps CPUID_LAM)
    (mode : Keeps In_64Bit_Mode)
    (canon : ∀ x, Keeps (Set_Canonical_Wrt_Paging_Mode x))
    (multiple : ∀ x y, Keeps (Handle_Multiple_Exceptions x y))
    (event : ∀ v e ip, Keeps
      (Handle_Vectored_Event.interpreted .Hardware_Exception v e ip)) :
    ∀ v la e, PartialKeeps (Handle_Exception v la e) := by
  refine Handle_Exception.fixpoint_induct
    (fun k => ∀ v la e, PartialKeeps (k v la e))
    (admissible_pi_apply _ (fun _ => admissible_pi_apply _ (fun _ =>
      admissible_pi_apply _ (fun _ => admissibleEffect)))) ?_
  intro k ih v la e
  dsimp only
  repeat' first
    | with_reducible apply PartialKeeps.bind <;> intros
    | with_reducible apply PartialKeeps.handle <;> intros
    | with_reducible apply PartialKeeps.branch <;> intros
    | with_reducible apply PartialKeeps.lift
    | with_reducible exact PartialKeeps.read
    | with_reducible exact PartialKeeps.check _
    | with_reducible exact PartialKeeps.ret _
    | with_reducible exact PartialKeeps.fail _
    | with_reducible exact ih _ _ _
    | with_reducible exact cpu
    | with_reducible exact mode
    | with_reducible exact canon _
    | with_reducible exact multiple _ _
    | with_reducible exact event _ _ _
    | exact fun s => Effect.same s
    | split

namespace PartialKeeps

variable {γ : Type}

theorem loop (i : α) (body : Unit → α → PartialSpecM ε ICpu (ForInStep α))
    (h : ∀ b, PartialKeeps (body () b)) :
    PartialKeeps (forIn PartialLoop.mk i body) :=
  partialLoop body h i

theorem fromExcept (x : Except (Runtime.Error ε) α) :
    PartialKeeps (ε := ε) (liftM x) := by
  cases x <;> first | exact fail _ | exact ret _

theorem dependentIf (c : Prop) [Decidable c]
    (x : c → PartialSpecM ε ICpu α) (y : ¬ c → PartialSpecM ε ICpu α)
    (hx : ∀ h, PartialKeeps (x h)) (hy : ∀ h, PartialKeeps (y h)) :
    PartialKeeps (dite c x y) := by
  split
  · apply hx
  · apply hy

theorem pair (x : α × β) (f : α → β → PartialSpecM ε ICpu γ)
    (h : PartialKeeps (f x.1 x.2)) : PartialKeeps (Prod.casesOn x f) := by
  cases x
  exact h

end PartialKeeps
theorem unblock : Keeps (Event_Blocked.setNMI_BLOCKED (σ := Kernel.Spec.Uart.Bus) false) :=
  fun _ => ⟨id,fun _ b => Bool.noConfusion b,fun _ h => ⟨h,rfl⟩,fun _ h => h,[],rfl,rfl⟩

end JobChannel.HTTPS.Agent.Low.IrqLatch
