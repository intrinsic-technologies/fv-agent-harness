import Kernel.Spec.Platform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000

namespace JobChannel.HTTPS.Agent.Low.IrqOracle

abbrev ICpu := X86.State Kernel.Spec.Uart.Bus

def IrqBindings (L : Kernel.Spec.Layout.LayoutConfig) (sb : Kernel.Spec.Platform.StaticPlatformBindings) :=
  sb.ValidForLayout L ∧ Kernel.Spec.Platform.NumericalPureTotalFor Kernel.Spec.Uart.Bus sb.numerical

open X86 X86.Machine X86.Runtime

variable {ε α β γ : Type}

def advance (a : Oracle) (n : Nat) := {a with position := a.position + n}

def SameBits (a b : Oracle) :=
  ∀ i n : Nat, ((advance a i).take n).1 = ((advance b i).take n).1

namespace SameBits
variable {a b c : Oracle}

theorem refl (a : Oracle) : SameBits a a := fun _ _ => rfl

theorem symm (h : SameBits a b) : SameBits b a := fun i n => (h i n).symm

theorem trans (h : SameBits a b) (g : SameBits b c) : SameBits a c :=
  fun i n => (h i n).trans (g i n)

theorem take (h : SameBits a b) (n : Nat) : (a.take n).1 = (b.take n).1 := h 0 n

theorem tail (h : SameBits a b) (n : Nat) : SameBits (a.take n).2 (b.take n).2 := by
  intro i m
  change ((advance (advance a n) i).take m).1 = ((advance (advance b n) i).take m).1
  simpa only [advance,Nat.add_assoc] using h (n+i) m

private theorem clear (h : ∀ i ≥ a.position, a.bits i = false) (n : Nat) :
    (a.take n).1 = 0 := by
  have aux (m i : Nat) : Oracle.take.go a m i 0 = 0 := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [Oracle.take.go, h _ (Nat.le_add_right _ _)]
      exact ih _
  simp only [Oracle.take, aux]
  rfl

theorem zero (ha : ∀ i ≥ a.position, a.bits i = false)
    (hb : ∀ i ≥ b.position, b.bits i = false) : SameBits a b := by
  intro i n
  exact (clear (a := advance a i) (fun j hj => ha j (Nat.le_trans (Nat.le_add_right _ _) hj)) n).trans
    (clear (a := advance b i) (fun j hj => hb j (Nat.le_trans (Nat.le_add_right _ _) hj)) n).symm

theorem exhausted {x y : Nat} (la : a.limit = some x) (lb : b.limit = some y)
    (ha : x ≤ a.position) (hb : y ≤ b.position) : SameBits a b := by
  intro i n
  simp only [Oracle.take, advance, la, lb]
  rw [Nat.sub_eq_zero_of_le (show x ≤ a.position+i by omega),
    Nat.sub_eq_zero_of_le (show y ≤ b.position+i by omega)]
  simp [Oracle.take.go]

end SameBits

structure History where
  oracle : Oracle
  events : List (String × String)

def history (s : ICpu) : History := ⟨s.oracle,s.traceEventsRev⟩

def putHistory (v : History) (s : ICpu) : ICpu :=
  {s with oracle := v.oracle, traceEventsRev := v.events}

def Progress (s v t w : History) : Prop :=
  ∃ (n : Nat) (xs : List (String × String)),
    t = ⟨advance s.oracle n,xs ++ s.events⟩ ∧ w = ⟨advance v.oracle n,xs ++ v.events⟩

namespace Progress
variable {s v t w r z : History}

theorem refl (s v : History) : Progress s v s v := ⟨0,[],rfl,rfl⟩

theorem trans (a : Progress s v t w) (b : Progress t w r z) : Progress s v r z := by
  obtain ⟨n,xs,rfl,rfl⟩ := a
  obtain ⟨m,ys,rfl,rfl⟩ := b
  exact ⟨n+m,ys++xs,by simp [advance,Nat.add_assoc],by simp [advance,Nat.add_assoc]⟩

theorem same (a : Progress s v t w) (h : SameBits s.oracle v.oracle) :
    SameBits t.oracle w.oracle := by
  obtain ⟨n,_,rfl,rfl⟩ := a
  exact h.tail n

end Progress

def Stable (a : SpecM ε ICpu α) : Prop :=
  ∀ s v, SameBits s.oracle v.oracle → ∃ w,
    a.run (putHistory v s) = ((a.run s).1, putHistory w (a.run s).2) ∧
    Progress (history s) v (history (a.run s).2) w

def PartialStable (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s v, SameBits s.oracle v.oracle → ∀ r t, a.run s = some (r,t) → ∃ w,
    a.run (putHistory v s) = some (r,putHistory w t) ∧ Progress (history s) v (history t) w

namespace Stable
variable {a : SpecM ε ICpu α}

theorem commutes (same : ∀ s v, a.run (putHistory v s) =
    ((a.run s).1,putHistory v (a.run s).2)) : Stable a := by
  intro s v _
  have f : history (a.run s).2 = history s :=
    congrArg (fun z => history z.2) (same s (history s))
  exact ⟨v,same s v,by rw [f]; exact Progress.refl _ _⟩

theorem bind {k : α → SpecM ε ICpu β} (ha : Stable a)
    (hk : ∀ x, Stable (k x)) : Stable (a >>= k) := by
  intro s v same
  obtain ⟨w,h,eq⟩ := ha s v same
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ExceptT.bindCont] at h eq ⊢
  rw [h]
  cases run : a s with
  | mk r t =>
    rw [run] at eq
    cases r with
    | error => exact ⟨w,rfl,eq⟩
    | ok x =>
      obtain ⟨z,run',bits⟩ := hk x t w (eq.same same)
      exact ⟨z,run',eq.trans bits⟩

theorem handle {k : Runtime.Error ε → SpecM ε ICpu α} (ha : Stable a)
    (hk : ∀ e, Stable (k e)) : Stable (tryCatch a k) := by
  intro s v same
  obtain ⟨w,h,eq⟩ := ha s v same
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at h eq ⊢
  rw [h]
  cases run : a s with
  | mk r t =>
    rw [run] at eq
    cases r with
    | ok => exact ⟨w,rfl,eq⟩
    | error e =>
      obtain ⟨z,run',bits⟩ := hk e t w (eq.same same)
      exact ⟨z,run',eq.trans bits⟩

theorem inspect {k : ICpu → SpecM ε ICpu α}
    (same : ∀ s v, k (putHistory v s) = k s) (hk : ∀ s, Stable (k s)) :
    Stable (get >>= k) := by
  intro s v rel
  change ∃ w, (k (putHistory v s)).run (putHistory v s) = _ ∧ _
  rw [same s v]
  exact hk s s v rel

theorem ret (x : α) : Stable (ε := ε) (pure x) := commutes fun _ _ => rfl

theorem project (f : ICpu → α) (same : ∀ s v, f (putHistory v s) = f s) :
    Stable (ε := ε) (f <$> get) := by
  rw [← bind_pure_comp]
  exact inspect (fun s v => congrArg pure (same s v)) (fun _ => ret _)

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putHistory v s) = putHistory v (f s)) :
    Stable (ε := ε) (modify f) := by
  apply commutes
  intro s v
  change (Except.ok (), f (putHistory v s)) = (Except.ok (), putHistory v (f s))
  rw [h]

theorem trace (c m : String) : Stable (ε := ε) (traceEvent c m) :=
  fun _ v _ => ⟨⟨v.oracle,(c,m)::v.events⟩,rfl,0,[(c,m)],rfl,rfl⟩

theorem result (x : Except (Runtime.Error ε) α) : Stable (ε := ε) (liftM x) :=
  commutes fun _ _ => rfl

theorem resultEmpty (x : Except (Runtime.Error Empty) α) :
    Stable (ε := X86.Exception) (liftM x) := commutes fun _ _ => rfl

theorem resultSameEmpty (x : Except (Runtime.Error Empty) α) :
    Stable (ε := Empty) (liftM x) := commutes fun _ _ => rfl

theorem diagnostics (text : String) : Stable (ε := ε) (Runtime.print text) :=
  commutes fun _ _ => rfl

theorem widen {m : SpecM Empty ICpu α} (h : Stable m) :
    Stable (ε := ε) (liftNoSourceException m) := by
  intro s v rel
  obtain ⟨w,e,b⟩ := h s v rel
  refine ⟨w,?_,b⟩
  change (((m.run (putHistory v s)).1.mapError Runtime.Error.widen), (m.run (putHistory v s)).2) = _
  rw [e]
  rfl

theorem fail (e : Runtime.Error ε) : Stable (α := α) (ε := ε) (throw e) :=
  commutes fun _ _ => rfl

theorem check (c : Bool) : Stable (ε := ε) (Runtime.assert c) := by
  cases c <;> exact commutes fun _ _ => rfl

theorem unspecified (size : Int) :
    Stable (ε := ε) (UNSPECIFIED (size := size)) := by
  unfold UNSPECIFIED
  apply bind (check _)
  intro _ s v rel
  refine ⟨⟨(v.oracle.take size.toNat).2,v.events⟩,?_,size.toNat,[],rfl,rfl⟩
  change (Except.ok (v.oracle.take size.toNat).1, _) =
    (Except.ok (s.oracle.take size.toNat).1, _)
  rw [rel.take]
  rfl

theorem map (f : α → β) (ha : Stable a) : Stable (f <$> a) := by
  rw [← bind_pure_comp]
  exact ha.bind fun x => ret (f x)

theorem seq {f : SpecM ε ICpu (α → β)} {x : Unit → SpecM ε ICpu α}
    (h : Stable f) (k : Stable (x ())) : Stable (Seq.seq f x) := by
  change Stable (f <*> x ())
  rw [← bind_map]
  exact h.bind fun g => k.map g

theorem branch (c : Prop) [Decidable c] {x y : SpecM ε ICpu α}
    (hx : c → Stable x) (hy : ¬ c → Stable y) : Stable (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem matchOption (o : Option α) {x : SpecM ε ICpu β} {f : α → SpecM ε ICpu β}
    (hn : Stable x) (hs : ∀ a, Stable (f a)) :
    Stable (match o with | none => x | some a => f a) := by
  cases o <;> first | exact hn | apply hs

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
  intro s v rel r t run
  change (a.run s >>= _) = some (r,t) at run
  change ∃ w, (a.run (putHistory v s) >>= _) = _ ∧ _
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    obtain ⟨w,z,okBits⟩ := ha s v rel _ _ eq
    rw [z]
    cases y with
    | ok x =>
      obtain ⟨z,run',bits⟩ := hk x u w (okBits.same rel) _ _ run
      exact ⟨z,run',okBits.trans bits⟩
    | error e =>
      change some (.error e, u) = some (r,t) at run
      cases run
      exact ⟨w,rfl,okBits⟩

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : PartialStable a)
    (hk : ∀ e, PartialStable (k e)) : PartialStable (tryCatch a k) := by
  intro s v rel r t run
  change (a.run s >>= _) = some (r,t) at run
  change ∃ w, (a.run (putHistory v s) >>= _) = _ ∧ _
  cases eq : a.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    obtain ⟨w,z,okBits⟩ := ha s v rel _ _ eq
    rw [z]
    cases y with
    | error e =>
      obtain ⟨z,run',bits⟩ := hk e u w (okBits.same rel) _ _ run
      exact ⟨z,run',okBits.trans bits⟩
    | ok x =>
      change some (.ok x, u) = some (r,t) at run
      cases run
      exact ⟨w,rfl,okBits⟩

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : ∀ s v, k (putHistory v s) = k s) (hk : ∀ s, PartialStable (k s)) :
    PartialStable (get >>= k) := by
  intro s v rel r t run
  change ∃ w, (k (putHistory v s)).run (putHistory v s) = _ ∧ _
  rw [same s v]
  exact hk s s v rel _ _ run

theorem lift {m : SpecM ε ICpu α} (h : Stable m) :
    PartialStable (liftTotal m) := by
  intro s v rel r t run
  have eq : m.run s = (r,t) := Option.some.inj run
  obtain ⟨w,p,ok⟩ := h s v rel
  rw [eq] at p ok
  exact ⟨w,congrArg some p,ok⟩

theorem project (f : ICpu → α) (same : ∀ s v, f (putHistory v s) = f s) :
    PartialStable (ε := ε) (f <$> get) := by
  rw [← bind_pure_comp]
  exact inspect (fun s v => congrArg pure (same s v)) (fun _ => lift (Stable.ret _))

theorem result (x : PartialResult ε α) : PartialStable (ε := ε) (liftM x) := by
  intro s v rel r t run
  change x.run.map (fun a => (a,s)) = some (r,t) at run
  obtain ⟨a, ha, eq⟩ := Option.map_eq_some_iff.mp run
  cases eq
  refine ⟨v,?_,Progress.refl _ _⟩
  change x.run.map (fun a => (a,putHistory v s)) = _
  rw [ha]
  rfl

theorem widen {m : PartialSpecM Empty ICpu α} (h : PartialStable m) :
    PartialStable (ε := ε) (liftPartialNoSourceException m) := by
  intro s v rel r t run
  change (m.run s >>= _) = some (r,t) at run
  change ∃ w, (m.run (putHistory v s) >>= _) = _ ∧ _
  cases eq : m.run s with
  | none => rw [eq] at run; contradiction
  | some pair =>
    obtain ⟨y,u⟩ := pair
    rw [eq] at run
    obtain ⟨w,z,okBits⟩ := h s v rel _ _ eq
    rw [z]
    change some (y.mapError Runtime.Error.widen, u) = some (r,t) at run
    cases run
    exact ⟨w,rfl,okBits⟩

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putHistory v s) = putHistory v (f s)) :
    PartialStable (ε := ε) (modify f) := lift (Stable.update f h)

theorem ret (x : α) : PartialStable (ε := ε) (pure x) :=
  lift (Stable.ret x)

theorem fail (e : Runtime.Error ε) : PartialStable (α := α) (ε := ε) (throw e) :=
  lift (Stable.fail e)

theorem check (c : Bool) : PartialStable (ε := ε) (Runtime.assert c) := by
  cases c <;> first | exact fail _ | exact ret _

theorem map (f : α → β) (ha : PartialStable a) : PartialStable (f <$> a) := by
  rw [← bind_pure_comp]
  exact ha.bind fun x => ret (f x)

theorem seq {f : PartialSpecM ε ICpu (α → β)} {x : Unit → PartialSpecM ε ICpu α}
    (h : PartialStable f) (k : PartialStable (x ())) : PartialStable (Seq.seq f x) := by
  change PartialStable (f <*> x ())
  rw [← bind_map]
  exact h.bind fun g => k.map g

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialStable x) (hy : ¬ c → PartialStable y) : PartialStable (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem matchOption (o : Option α) {x : PartialSpecM ε ICpu β} {f : α → PartialSpecM ε ICpu β}
    (hn : PartialStable x) (hs : ∀ a, PartialStable (f a)) :
    PartialStable (match o with | none => x | some a => f a) := by
  cases o <;> first | exact hn | apply hs

theorem list (xs : List α) (init : β) (body : α → β → PartialSpecM ε ICpu (ForInStep β))
    (h : ∀ i b, PartialStable (body i b)) : PartialStable (forIn xs init body) := by
  induction xs generalizing init with
  | nil => exact ret _
  | cons i is ih =>
    rw [List.forIn_cons]
    refine bind (h i init) fun r => ?_
    cases r with
    | done => exact ret _
    | yield b => exact ih b

theorem range (r : Std.Legacy.Range) (init : β) (body : Nat → β → PartialSpecM ε ICpu (ForInStep β))
    (h : ∀ i b, PartialStable (body i b)) : PartialStable (forIn r init body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list _ _ _ h

theorem fromTotal (a : SpecM ε ICpu α) (h : Stable a) :
    PartialStable (ε := ε) (liftM a) := lift h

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

theorem pair (x : α × β) (f : α → β → PartialSpecM ε ICpu γ)
    (h : PartialStable (f x.1 x.2)) : PartialStable (Prod.casesOn x f) := by
  cases x
  exact h

theorem subtype {p : α → Prop}
    (x : Subtype p) (f : ∀ y, p y → PartialSpecM ε ICpu β)
    (h : PartialStable (f x.val x.property)) :
    PartialStable (Subtype.casesOn x f) := by
  cases x
  exact h

end PartialStable

end JobChannel.HTTPS.Agent.Low.IrqOracle
