import Harness.Proofs.IrqCsCommit
import Harness.Proofs.IrqCsReads

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

namespace JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
open X86 X86.Machine X86.Runtime X86.Helpers
open scoped X86.Machine.Hardware

variable {ε α β : Type}

def PartialQuiet (a : PartialSpecM ε ICpu α) : Prop :=
  ∀ rev s t, Related (orient rev s t) (orient rev t s) → ∀ r u, a.run s = some (r,u) →
    ∃ v, a.run t = some (r,v) ∧ Outcome r (orient rev u v) (orient rev v u)

theorem SameRead.weak {f : ICpu → α} (h : SameRead f) {s t : ICpu}
    (rel : Related s t) : f t = f s := by
  cases rel with
  | same => rfl
  | refresh s a lo hi => exact h s a lo hi

namespace PartialQuiet

variable {a : PartialSpecM ε ICpu α}

theorem bind {k : α → PartialSpecM ε ICpu β} (ha : PartialQuiet a)
    (hk : ∀ x, PartialQuiet (k x)) : PartialQuiet (a >>= k) := by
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
      exact ⟨z, rfl, h'.error⟩

theorem inspect {k : ICpu → PartialSpecM ε ICpu α}
    (same : SameRead k) (hk : ∀ s, PartialQuiet (k s)) :
    PartialQuiet (get >>= k) := by
  intro rev s t rel r u run
  change ∃ v, (k t).run t = some (r,v) ∧ Outcome r (orient rev u v) (orient rev v u)
  have eq : k t = k s := by
    cases rev
    · exact same.weak rel
    · exact (same.weak rel).symm
  rw [eq]
  exact hk s rev s t rel _ _ run

theorem ret (x : α) : PartialQuiet (ε := ε) (pure x) := by
  intro rev s t rel r u run
  change some (.ok x, s) = some (r,u) at run
  cases run
  exact ⟨t, rfl, rel⟩

theorem update (f : ICpu → ICpu)
    (kept : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (cs : ∀ s, (f s).CS = s.CS) : PartialQuiet (ε := ε) (modify f) := by
  intro rev s t rel r u run
  change some (.ok (), f s) = some (r,u) at run
  cases run
  refine ⟨f t,rfl,?_⟩
  cases rev <;> exact rel.update f kept cs

theorem branch (c : Prop) [Decidable c] {x y : PartialSpecM ε ICpu α}
    (hx : c → PartialQuiet x) (hy : ¬ c → PartialQuiet y) : PartialQuiet (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem movss (b : Bool) :
    PartialQuiet (liftTotal (Event_Blocked.setMOVSS_BLOCKING b)) :=
  update (fun s => {s with Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := b}})
    (by intros; rfl) (by intros; rfl)

theorem rip (ip : BitVec 64) : PartialQuiet (liftTotal (RIP.assign ip)) :=
  update (fun s => {s with RIP := ip}) (by intros; rfl) (by intros; rfl)

theorem cycle : PartialQuiet (liftTotal __Trace_Next_Cycle) := ret ()

theorem zero : PartialQuiet (ε := X86.Exception) (Std.Bits.Zero 32) :=
  ret (0#32)

theorem mode : PartialQuiet (liftTotal In_64Bit_Mode) := by
  intro rev s t rel r u run
  have both (s : ICpu) (a : Bool) (lo hi : BitVec 64) : ∃ b, In_64Bit_Mode.run (masked s a lo hi) = (.ok b, masked s a lo hi) ∧
        In_64Bit_Mode.run (filled s lo hi) = (.ok b, filled s lo hi) := by
      have raw (u : ICpu) : In_64Bit_Mode.run u =
          (Is_64Bit_Code_Segment u.CS).run u := rfl
      refine ⟨(In_64Bit_Mode.run (filled s lo hi)).1.toOption.getD false, ?_, ?_⟩ <;>
        simp only [raw, modeRead] <;>
        simp only [Is_64Bit_Code_Segment, X86Proofs.accelerated_eq_self,
          Is_64Bit_Code_Segment.source, Is_Code_Segment, Segment_Descriptor.S.partial,
          Segment_Descriptor.Code.partial, Segment_Descriptor.L.partial, Segment_Descriptor.D.partial,
          filled, initializedCs, initialized64, cached, X86Proofs.readSlice_ofValue, pure_bind] <;>
        rfl
  have common : ∃ b, (In_64Bit_Mode.run (orient rev s t) = (.ok b, orient rev s t) ∧
      In_64Bit_Mode.run (orient rev t s) = (.ok b, orient rev t s)) ∨ orient rev s t = orient rev t s := by
    generalize orient rev s t = x, orient rev t s = y at rel ⊢
    cases rel with
    | same => exact ⟨false,.inr rfl⟩
    | refresh z a lo hi =>
      obtain ⟨b,h⟩ := both z a lo hi
      exact ⟨b,.inl h⟩
  obtain ⟨b,⟨left,right⟩|eq⟩ := common
  · have h := Option.some.inj run
    change In_64Bit_Mode.run s = _ at h
    cases rev
    · change In_64Bit_Mode.run s = _ at left
      rw [left] at h
      cases h
      exact ⟨_,congrArg some right,rel⟩
    · change In_64Bit_Mode.run s = _ at right
      rw [right] at h
      cases h
      exact ⟨_,congrArg some left,rel⟩
  · have same : s = t := by cases rev <;> simp [orient] at eq <;> exact (by first | exact eq | exact eq.symm)
    subst t
    exact ⟨u,run,(Aligned.same _).outcome _⟩

end PartialQuiet

theorem PartialTerminal.update {ε : Type} (f : ICpu → ICpu)
    (kept : ∀ s c, f {s with CS := c} = {f s with CS := c})
    (cs : ∀ s, (f s).CS = s.CS) : PartialTerminal (ε := ε) (modify f) :=
  fun rev s t live => PartialQuiet.update (ε := ε) f kept cs rev s t live.weak

namespace PartialTerminal

variable {a : PartialSpecM ε ICpu α}

theorem tail {k : α → PartialSpecM ε ICpu β} (ha : PartialTerminal a)
    (hk : ∀ x, PartialQuiet (k x)) : PartialTerminal (a >>= k) := by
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
      exact ⟨z, rfl, h'.error⟩

theorem handle {k : Runtime.Error ε → PartialSpecM ε ICpu α} (ha : PartialTerminal a)
    (hk : ∀ e, PartialTerminal (k (.raised e)))
    (assertFail : k .assertionFailed = throw .assertionFailed)
    (unmatched : k .unmatchedCase = throw .unmatchedCase)
    (ended : ∀ b, k (.executionEnded b) = throw (.executionEnded b))
    (uninit : k .uninitializedRead = throw .uninitializedRead)
    (operand : k .operandTypeMismatch = throw .operandTypeMismatch)
    (ext : ∀ m, k (.externalFailure m) = throw (.externalFailure m)) :
    PartialTerminal (tryCatch a k) := by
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
    | ok x =>
      change some (.ok x, w) = some (r,u) at run
      cases run
      exact ⟨z, rfl, h'⟩
    | error e =>
      change (k e).run w = some (r,u) at run
      change ∃ v, (k e).run z = some (r,v) ∧ Outcome r (orient rev u v) (orient rev v u)
      cases e with
      | raised e => exact hk e rev w z h' _ _ run
      | _ =>
        first | rw [assertFail] at run ⊢ | rw [unmatched] at run ⊢ | rw [ended] at run ⊢
              | rw [uninit] at run ⊢ | rw [operand] at run ⊢ | rw [ext] at run ⊢
        cases run
        exact ⟨z, rfl, h'⟩

end PartialTerminal

end JobChannel.HTTPS.Agent.Low.Irq.CsRefresh
