import Kernel.Proofs.FxStatePlan
import Kernel.Proofs.FxStateUserInstrPure
import Kernel.Proofs.UserAccessRequest

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable [inst : Bindings] {m : Ram} {i : Fin 16} {α β : Type}

omit inst in
theorem svNoErr {ε γ : Type} {y : γ} {e : ε} (h : (Except.ok y : Except ε γ) = .error e) : False := by
  cases h

def Uni (m : Ram) (i : Fin 16) (a : Fx.Action α) : Prop :=
  ∃ r : Except UserAccess.Fault α, (∀ e, r = .error e → UserAccess.DataFault e) ∧
    ∀ X : BusCpu, UserAccess.Attempt inst m i X → FlatCode64 X.CS → a.run X = (r,X)

theorem Uni.value {a : Fx.Action α} (y : α)
    (run : ∀ X : BusCpu, UserAccess.Attempt inst m i X → FlatCode64 X.CS → a.run X = (.ok y,X)) :
    Uni m i a :=
  ⟨.ok y,⟨(fun _ h => (svNoErr h).elim),run⟩⟩

theorem Uni.bind {a : Fx.Action α} {f : α → Fx.Action β} (ha : Uni m i a)
    (hf : ∀ y, Uni m i (f y)) : Uni m i (a >>= f) := by
  obtain ⟨r,bad,run⟩ := ha
  cases r with
  | error e => exact ⟨.error e,⟨fun e' h => by cases h; exact bad e rfl,
      fun X h fl => specM_bind_run_error _ _ (run X h fl)⟩⟩
  | ok y =>
    obtain ⟨r',bad',run'⟩ := hf y
    exact ⟨r',bad',fun X h fl => (specM_bind_run _ _ (run X h fl)).trans (run' X h fl)⟩

theorem Uni.bindv {a : Fx.Action α} {f : α → Fx.Action β} (y : α)
    (run : ∀ X : BusCpu, UserAccess.Attempt inst m i X → FlatCode64 X.CS → a.run X = (.ok y,X))
    (hf : Uni m i (f y)) : Uni m i (a >>= f) := by
  obtain ⟨r',bad',run'⟩ := hf
  exact ⟨r',bad',fun X h fl => (specM_bind_run _ _ (run X h fl)).trans (run' X h fl)⟩

theorem Uni.pure (y : α) : Uni m i (pure y : Fx.Action α) :=
  Uni.value y fun _ _ _ => rfl

theorem Uni.ite (p : Prop) [Decidable p] {x y : Fx.Action α} (hx : p → Uni m i x)
    (hy : ¬p → Uni m i y) : Uni m i (if p then x else y) := by
  split
  · exact hx (by assumption)
  · exact hy (by assumption)

theorem svTranslate (tabs : UserAccess.Tables m i) {l : Address_Translation}
    (hu : UserAccess.User l) {n : Nat} (size : l.num_bytes = n) (pos : 0 < n) (max : n ≤ 4096)
    (cpl : l.translation_cpl = 3) (access : Memory_Access_Type) :
    Uni m i (Translate_Linear_To_Physical.interpreted l access) := by
  rcases tabs.access hu access size pos max cpl with ⟨v,reason,fail⟩ | ⟨p,_,_,run⟩
  · refine ⟨_,fun e h => ?_,fun X h _ => fail X h⟩
    cases h
    exact UserAccess.pfFault v access reason
  · exact ⟨_,⟨(fun _ h => (svNoErr h).elim),fun X h _ => run X h⟩⟩

theorem svCanon {X : BusCpu} (h : Walk.Machine inst X) (v : Addr) (q : Int) (hq : 0 < q) :
    (Is_Canonical_Wrt_Paging_Mode v (q*8) false).run X =
      (.ok (UserAccess.endpoints v q.toNat),X) := by
  have he := UserAccess.canonical h v q.toNat (by omega) false
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ q)] at he
  exact he

theorem svPaging (tabs : UserAccess.Tables m i) (L : Address_Translation)
    (hu : UserAccess.User L) (cpl : L.translation_cpl = 3) {n : Nat} (size : L.num_bytes = n)
    (pos : 0 < n) (max : n ≤ 4096) :
    Uni m i (Emulate_FXSAVE_Canonical_Paging_Check L) := by
  have r0 : 0 ≤ (L.linear_address.toNat : Int) % 4096 := Int.emod_nonneg _ (by decide)
  have r1 : (L.linear_address.toNat : Int) % 4096 < 4096 := Int.emod_lt_of_pos _ (by decide)
  have second (a2 : Addr) (hp : 0 < L.num_bytes - (4096 - (L.linear_address.toNat : Int) % 4096)) :
      Uni m i (do
        let c ← Is_Canonical_Wrt_Paging_Mode a2
          ((L.num_bytes - (4096 - (L.linear_address.toNat : Int) % 4096)) * 8) false
        if c = true then
          let _ ← Translate_Linear_To_Physical.interpreted
            { L with num_bytes := L.num_bytes - (4096 - (L.linear_address.toNat : Int) % 4096),
                     linear_address := a2 } .Memory_Write
          pure ()
        else pure ()) := by
    refine Uni.bind (Uni.value (UserAccess.endpoints a2
      (L.num_bytes - (4096 - (L.linear_address.toNat : Int) % 4096)).toNat) fun X h _ =>
        svCanon h.machine _ _ hp) fun _ => ?_
    refine Uni.ite _ (fun _ => ?_) (fun _ => Uni.pure _)
    exact Uni.bind (svTranslate tabs (by exact ⟨hu.priv,hu.shadow⟩)
      (n := (L.num_bytes - (4096 - (L.linear_address.toNat : Int) % 4096)).toNat)
      (by exact (Int.toNat_of_nonneg (by dsimp only; omega)).symm) (by omega) (by omega) (by exact cpl) _)
      fun _ => Uni.pure _
  unfold Emulate_FXSAVE_Canonical_Paging_Check
  refine Uni.bind (Uni.value (UserAccess.endpoints L.linear_address n) fun X h _ => ?_) fun c => ?_
  · rw [size]
    exact UserAccess.canonical h.machine _ n pos false
  refine Uni.ite _ (fun _ => ?_) (fun _ => ?_)
  · refine Uni.bindv ((),true) (fun X h _ =>
      specM_tryCatch_run _ _ ((specM_bind_run _ _ (h.machine.lass _)).trans rfl)) ?_
    refine Uni.ite _ (fun _ => ?_) (fun _ => Uni.pure _)
    exact Uni.bind (svTranslate tabs hu size pos max cpl _) fun _ => Uni.pure _
  · refine Uni.bindv (decide (4096 < (L.linear_address.toNat : Int) % 4096 + L.num_bytes))
      (fun X h _ => isLinearAccessSplitAcross4KBPages_run X _ _
        (Walk.supported (h.machine.cr0.trans (by decide))) (by omega)) ?_
    refine Uni.ite _ (fun hsp => ?_) (fun _ => Uni.pure _)
    have cross : 4096 < (L.linear_address.toNat : Int) % 4096 + L.num_bytes := of_decide_eq_true hsp
    refine Uni.bindv ((L.linear_address.toNat : Int) % 4096) (fun X _ _ => ?_) ?_
    · rw [stdPositiveRemainder_eq_pure (by unfold Runtime.Unsigned; omega) (by decide)]
      rfl
    refine Uni.bind (Uni.value _ fun X _ _ => rfl) fun a2 => ?_
    refine Uni.bind (Uni.value (UserAccess.endpoints L.linear_address
      (4096 - (L.linear_address.toNat : Int) % 4096).toNat) fun X h _ =>
        svCanon h.machine _ _ (by dsimp only; omega)) fun _ => ?_
    refine Uni.ite _ (fun _ => ?_) (fun _ => second a2 (by omega))
    refine Uni.bind (svTranslate tabs (by exact ⟨hu.priv,hu.shadow⟩)
      (n := (4096 - (L.linear_address.toNat : Int) % 4096).toNat)
      (by exact (Int.toNat_of_nonneg (by dsimp only; omega)).symm) (by omega) (by omega) (by exact cpl) _)
      fun _ => second a2 (by omega)

def svPend (seg : Segment) (a : Addr) (n : Nat) : Int :=
  if UserAccess.endpoints a n then 0
  else if seg.is_stack == some true then SS_Exception else GP_Exception

theorem svLinear {X : BusCpu} (h : Walk.Machine inst X) (flat : FlatCode64 X.CS)
    (l : Address_Translation) {a : Addr} (hs : UserAccess.SegmentOK l.segment l.offset a)
    (hp : 0 < l.num_bytes) :
    (Emulate_FXSAVE_Linear_Address l).run X =
      (.ok (UserAccess.linearize l a,svPend l.segment a l.num_bytes.toNat),X) := by
  have hc := svCanon h a l.num_bytes hp
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hs.stack
  unfold Emulate_FXSAVE_Linear_Address svPend
  spec_bind_rfl
  refine (specM_bind_run _ _ (hs.linear X X.CS flat h.lma)).trans ?_
  refine (specM_bind_run _ _ (liftM_run_of_ok hs.system X)).trans ?_
  refine (specM_bind_run _ _ hc).trans ?_
  cases he : UserAccess.endpoints a l.num_bytes.toNat
  · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte]
    rw [hb]
    refine (specM_bind_run _ _
      (show (Runtime.readInitialized (some b) : Fx.Action Bool).run X = (.ok b,X) from rfl)).trans ?_
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte]
      refine (specM_bind_run _ _ (liftM_run_of_ok hs.task X)).trans ?_
      rfl
    · rfl
  · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    refine (specM_bind_run _ _ (specM_tryCatch_run _ _ (t := X) (value := ((),(0 : Int)))
      ((specM_bind_run _ _ (h.lass _)).trans rfl))).trans ?_
    rfl

variable {σ : Type}

theorem svReserved (env : FxState.Save.Canonical inst σ) (wide : Bool) (a : Addr)
    (X : X86.State σ) :
    (Select_FXSAVE_Reserved_Header wide a).run X = (.ok FxState.Save.reserved,X) := by
  change (@Select_FXSAVE_Reserved_Header σ (inst.fxsave (σ := σ)).reservedHeader wide a).run X = _
  unfold FxState.Save.Canonical at env
  rw [env]
  rfl

theorem svSlot (env : FxState.Save.Canonical inst σ) (wide : Bool) (a : Addr) (r : BitVec 3)
    (X : X86.State σ) : (Select_FXSAVE_Reserved_Slot wide a r).run X = (.ok 0#49,X) := by
  change (@Select_FXSAVE_Reserved_Slot σ (inst.fxsave (σ := σ)).reservedSlot wide a r).run X = _
  unfold FxState.Save.Canonical at env
  rw [env]
  rfl

theorem svSchedule (env : FxState.Save.Canonical inst σ) (wide : Bool) (a : Addr)
    (X : X86.State σ) : (Select_FXSAVE_Schedule_Domain wide a).run X = (.ok false,X) := by
  change (@Select_FXSAVE_Schedule_Domain σ (inst.fxsave (σ := σ)).scheduleDomain wide a).run X = _
  unfold FxState.Save.Canonical at env
  rw [env]
  rfl

theorem svPriority (env : FxState.Save.Canonical inst σ) (wide : Bool) (a : Addr) (v : Int)
    (X : X86.State σ) : (Select_FXSAVE_Page_Fault_Priority wide a v).run X = (.ok true,X) := by
  change (@Select_FXSAVE_Page_Fault_Priority σ (inst.fxsave (σ := σ)).pageFaultPriority wide a v).run
    X = _
  unfold FxState.Save.Canonical at env
  rw [env]
  rfl

theorem svOrder (env : FxState.Save.Canonical inst σ) (wide : Bool) (a base : Addr) (asz : Int)
    (hasz : asz = 32 ∨ asz = 64) (X : X86.State σ) :
    (Emulate_FXSAVE_Write_Order wide a base asz FxState.Save.reserved 0).run X =
      (.ok FxState.Save.order,X) := by
  have hc : (asz == 16 || asz == 32 || asz == 64) = true := by
    rcases hasz with h | h <;> rw [h] <;> rfl
  unfold Emulate_FXSAVE_Write_Order
  rw [assert_of_true hc,pure_bind]
  refine (specM_bind_run _ _ (liftM_run_of_ok FxState.Save.source_order _)).trans ?_
  refine (specM_bind_run _ _ (svSchedule env wide a X)).trans ?_
  rfl

theorem svCanonical
    (hp : ∃ e a, Kernel.Spec.Statement.EnvValid Kernel.Spec.Layout.c6iMetalLayout e ∧ inst = bindAt e a) :
    FxState.Save.Canonical inst σ := by
  obtain ⟨e,a,hv,rfl⟩ := hp
  exact hv.1.2.2.2.2.2.2.2.1

end Kernel.Proofs.Direct.UserInstr.FxMove
