import Kernel.Spec.Platform

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000

namespace JobChannel.HTTPS.Agent.Low.NextIP

abbrev ICpu := X86.State Kernel.Spec.Uart.Bus

abbrev IrqBindings (L : Kernel.Spec.Layout.LayoutConfig) (sb : Kernel.Spec.Platform.StaticPlatformBindings) :=
  sb.ValidForLayout L

open X86 X86.Machine X86.Runtime

variable {ε α β γ : Type}

def putIP (v : BitVec 64) (s : ICpu) : ICpu :=
  { s with Next_IP := v }

def Stable (a : SpecM ε ICpu α) : Prop :=
  ∀ s v, a.run (putIP v s) = ((a.run s).1, putIP v (a.run s).2)

def PartialStable (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ s v r t, a.run s = some (r, t) → a.run (putIP v s) = some (r, putIP v t)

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
    (same : ∀ s v, k (putIP v s) = k s) (hk : ∀ s, Stable (k s)) :
    Stable (get >>= k) := by
  intro s v
  change (k (putIP v s)).run (putIP v s) =
    (((k s).run s).1, putIP v ((k s).run s).2)
  rw [same s v]
  exact hk s s v

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putIP v s) = putIP v (f s)) :
    Stable (ε := ε) (modify f) := by
  intro s v
  change (Except.ok (), f (putIP v s)) = (Except.ok (), putIP v (f s))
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
  change (((m.run (putIP v s)).1.mapError Runtime.Error.widen), (m.run (putIP v s)).2) = _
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
  change (a.run (putIP v s) >>= _) = _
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
  change (a.run (putIP v s) >>= _) = _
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
    (same : ∀ s v, k (putIP v s) = k s) (hk : ∀ s, PartialStable (k s)) :
    PartialStable (get >>= k) := by
  intro s v r t run
  change (k (putIP v s)).run (putIP v s) = _
  rw [same s v]
  exact hk s s v _ _ run

theorem lift {m : SpecM ε ICpu α} (h : Stable m) :
    PartialStable (liftTotal m) := by
  intro s v r t run
  have eq : m.run s = (r,t) := Option.some.inj run
  change some (m.run (putIP v s)) = _
  rw [h, eq]

theorem update (f : ICpu → ICpu) (h : ∀ s v, f (putIP v s) = putIP v (f s)) :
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

theorem pair (x : α × β) (f : α → β → PartialSpecM ε ICpu γ)
    (h : PartialStable (f x.1 x.2)) : PartialStable (Prod.casesOn x f) := by
  cases x
  exact h

end PartialStable

end JobChannel.HTTPS.Agent.Low.NextIP

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low.NextIP
open Lean.Order X86 X86.Machine X86.Runtime X86.Helpers
open PartialStable

variable {ε α : Type}

private theorem flatSome {x : α} {y : Option α} (h : some x ⊑ y) : y = some x := by
  cases h
  rfl

theorem admissibleStable :
    admissible (fun m : PartialSpecM ε ICpu α => PartialStable m) := by
  intro c hc good s v r t src
  let goal := (CCPO.csup hc).run (putIP v s) = some (r, putIP v t)
  let R := Option (Except (Runtime.Error ε) α × ICpu)
  have adm : admissible (fun m : ICpu → R => m s = some (r,t) → goal) :=
    admissible_apply (fun (_ : ICpu) (x : R) => x = some (r,t) → goal) s
      (Option.admissible_eq_some _ _)
  refine adm c hc ?_ src
  intro m hm eq
  have out := good m hm s v r t eq
  have le : m (putIP v s) ⊑ (CCPO.csup hc).run (putIP v s) := le_csup hc hm _
  change m (putIP v s) = _ at out
  rw [out] at le
  exact flatSome le

theorem partialLoop (body : Unit → α → PartialSpecM ε ICpu (ForInStep α))
    (h : ∀ i, PartialStable (body () i)) :
    ∀ i, PartialStable (PartialLoop.forIn i body) := by
  refine PartialLoop.forIn.fixpoint_induct body (fun k => ∀ i, PartialStable (k i))
    (admissible_pi_apply (fun _ m => PartialStable m) (fun _ => admissibleStable)) ?_
  intro k ih i
  refine PartialStable.bind (h i) fun r => ?_
  cases r with
  | done x => exact ret x
  | yield x => exact ih x

set_option maxHeartbeats 1000000 in

theorem handleException
    [Get_CPUID_Value.Binding Kernel.Spec.Uart.Bus] [Handle_Vectored_Event.Semantics Kernel.Spec.Uart.Bus]
    [Accelerate (Is_64Bit_Code_Segment.source (σ := Kernel.Spec.Uart.Bus))]
    (cpu : Stable CPUID_LAM)
    (mode : Stable In_64Bit_Mode)
    (canon : ∀ x, Stable (Set_Canonical_Wrt_Paging_Mode x))
    (multiple : ∀ x y, Stable (Handle_Multiple_Exceptions x y))
    (event : ∀ v e ip, Stable
      (Handle_Vectored_Event.interpreted .Hardware_Exception v e ip)) :
    ∀ v la e, PartialStable (Handle_Exception v la e) := by
  refine Handle_Exception.fixpoint_induct
    (fun k => ∀ v la e, PartialStable (k v la e))
    (admissible_pi_apply _ (fun _ => admissible_pi_apply _ (fun _ =>
      admissible_pi_apply _ (fun _ => admissibleStable)))) ?_
  intro k ih v la e
  dsimp only
  repeat' first
    | (with_reducible apply PartialStable.inspect) <;> first | (intros; rfl) | intros
    | with_reducible apply PartialStable.bind <;> intros
    | with_reducible apply PartialStable.handle <;> intros
    | with_reducible apply PartialStable.branch <;> intros
    | with_reducible apply PartialStable.lift
    | with_reducible exact PartialStable.check _
    | with_reducible exact PartialStable.ret _
    | with_reducible exact PartialStable.fail _
    | with_reducible exact ih _ _ _
    | with_reducible exact cpu
    | with_reducible exact mode
    | with_reducible exact canon _
    | with_reducible exact multiple _ _
    | with_reducible exact event _ _ _
    | exact fun _ _ => rfl
    | split

namespace PartialStable

theorem loop (i : α) (body : Unit → α → PartialSpecM ε ICpu (ForInStep α))
    (h : ∀ b, PartialStable (body () b)) :
    PartialStable (forIn PartialLoop.mk i body) :=
  partialLoop body h i

end PartialStable

end JobChannel.HTTPS.Agent.Low.NextIP

namespace JobChannel.HTTPS.Agent.Low.NextIP
open X86 X86.Machine X86.Runtime X86.Helpers Kernel.Spec.Platform Kernel.Spec.Layout
open scoped X86.Machine.Hardware

theorem writeStable [MemoryType.Config] {ε : Type} (x : BitVec 64) (value : UInt8) :
    Stable (Bindings.PhysicalAccess.writePhysicalByte (exception := ε) x value) := by
  intro s v
  have same : Bindings.MemoryType.smrrBlocked (putIP v s) x =
      Bindings.MemoryType.smrrBlocked s x := rfl
  have ext : (putIP v s).external = s.external := rfl
  unfold Bindings.PhysicalAccess.writePhysicalByte
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, StateT.bind, get, getThe,
    MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, ExceptT.lift, Functor.map,
    StateT.map, StateT.get, pure, ExceptT.bindCont, StateT.pure, Except.mapError, set, same, ext]
  repeat' (first | rfl | split | dsimp only)

theorem pageStable [MemoryType.Config] (x : BitVec 64) (kind : Memory_Type)
    (level : Paging_Level_Type) (value : BitVec 8) :
    Stable (Physical_Mem_Write_PTW.Binding.call x kind level value) :=
  writeStable x (UInt8.ofNat value.toNat)

variable (L : LayoutConfig) (sb : StaticPlatformBindings) (tsc : BitVec 64)

theorem Checked.X86.Helpers.Get_Cache_Disabled_Memory_Type
    (valid : IrqBindings L sb) (inputs : Memory_Type_Inputs) (address : Bits 64) (pat_pcd_pwt : Bits 3) :
    letI := mkStepBindings sb tsc
    Stable (Get_Cache_Disabled_Memory_Type inputs address pat_pcd_pwt) := by
  letI := mkStepBindings sb tsc
  have fixed := valid.2.2.2.2.2.2.1
  cases sb
  dsimp only at fixed
  subst fixed
  unfold Get_Cache_Disabled_Memory_Type
  exact Stable.inspect (fun _ _ => rfl) (fun _ => Stable.resultSameEmpty _)

end JobChannel.HTTPS.Agent.Low.NextIP
