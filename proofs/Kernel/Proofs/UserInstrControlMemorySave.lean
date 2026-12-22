import Kernel.Proofs.UserInstrControlMemorySaveInit

namespace Kernel.Proofs.Direct.UserInstr.FxMove
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false
set_option exponentiation.threshold 512

variable [inst : Bindings] {i : Fin 16} {s z : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j k : Nat} {x b : BitVec 8} {keep : Bool} {α : Type}

omit inst in
theorem svXmm (X : BusCpu) (j : Int) (hj : 0 ≤ j ∧ j < 16) :
    (do Runtime.assert (j < 32); Runtime.assert (0 ≤ j); X86.ZMM.get j : Fx.Action _).run X =
      (.ok X.ZMM[FxState.xmReg j],X) := by
  have lt : j < 32 := by omega
  have hh : j.toNat < 32 := by omega
  simp [ZMM.get,x86_runtime,hj.1,lt,FxState.xmReg,Nat.mod_eq_of_lt hh]
  try rfl

omit inst in
theorem svAssert8 {x : BitVec 3} :
    (Runtime.assert (decide (Runtime.Unsigned x < 8)) : Fx.Action Unit) = pure () :=
  assert_of_true (decide_eq_true (by simp only [Runtime.Unsigned]; have := x.isLt; omega))

omit inst in
theorem svAssert0 {x : BitVec 3} :
    (Runtime.assert (decide (0 ≤ Runtime.Unsigned x)) : Fx.Action Unit) = pure () :=
  assert_of_true (decide_eq_true (by simp only [Runtime.Unsigned]; omega))

theorem svFcs (env : Walk.PlatformControls inst) : Fx.Uniform CPUID_FCS_FDS_DEPRECATION := by
  intro s _
  obtain ⟨v,report⟩ := env.features s CPUID_FCS_FDS_DEPRECATION_Encoding
  refine ⟨_,_,.done v (.refl s),?_⟩
  intro z
  have r := reportsCPUFeature_of_sameControls (s := s) (t := Fx.overlay s z)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ report
  unfold CPUID_FCS_FDS_DEPRECATION
  first
  | exact readCPUIDFeature_run r
  | exact (specM_bind_run _ _ (readCPUIDFeature_run r)).trans rfl

section stage
variable {op : Opcode i s true c ip x n j keep} {t : BusCpu} {e : MemEffect}

theorem svAttempt (d : DecoderState inst i s) (good : X87Odd.Good i s t e)
    (v : Prefix.Variant i s z) :
    UserAccess.Attempt inst (Fx.assign (e.apply s) t).external.ram i (Fx.assign (e.apply z) t) :=
  ⟨(rsHardware d good v).machine,(rsHardware d good v).root,
    (UserAccess.variantAttempt (X87Odd.accessAt d good).hardware (X87Odd.variantAt good v) 0).frame⟩

theorem svTables (d : DecoderState inst i s) (good : X87Odd.Good i s t e) :
    UserAccess.Tables (Fx.assign (e.apply s) t).external.ram i :=
  ⟨(X87Odd.accessAt d good).hardware.focus.tree,(X87Odd.accessAt d good).hardware.focus.boot,
    (X87Odd.accessAt d good).hardware.focus.devices,(X87Odd.accessAt d good).holes,
    (X87Odd.accessAt d good).backed⟩

theorem svRunU {a : Fx.Action α} {g : α → Fx.Action Unit} (d : DecoderState inst i s)
    (good : X87Odd.Good i s t e) (stage : X87Odd.Stage op t e (a >>= g))
    (u : Uni (Fx.assign (e.apply s) t).external.ram i a)
    (cont : ∀ y, X87Odd.Stage op t e (g y) → PathReplay i s) : PathReplay i s := by
  obtain ⟨r,bad,run⟩ := u
  cases r with
  | error err =>
    exact X87Odd.Stage.fault op d good (X87Odd.stops (bad err rfl)) fun z v =>
      (stage z v).trans (congrArg some (specM_bind_run_error _ _
        (run _ (svAttempt d good v) (rsHardware d good v).flat)))
  | ok y =>
    exact cont y fun z v => (stage z v).trans (congrArg some (specM_bind_run _ _
      (run _ (svAttempt d good v) (rsHardware d good v).flat)))

theorem svRunS {P : α → Prop} {a : Fx.Action α} {g : α → Fx.Action Unit}
    (d : DecoderState inst i s) (good : X87Odd.Good i s t e)
    (stage : X87Odd.Stage op t e (a >>= g))
    (u : UniS (Fx.assign (e.apply s) t).external.ram i t.oracle P a)
    (cont : ∀ y o', P y → X87Odd.Good i s {t with oracle := o'} e →
      X87Odd.Stage op {t with oracle := o'} e (g y) → PathReplay i s) : PathReplay i s := by
  obtain ⟨r,o',bad,ok,run⟩ := u
  have pre (z : BusCpu) (v : Prefix.Variant i s z) :
      Pre (Fx.assign (e.apply s) t).external.ram i t.oracle (Fx.assign (e.apply z) t) :=
    ⟨svAttempt d good v,(rsHardware d good v).flat,(rsHardware d good v).cpl,rfl⟩
  have g' : X87Odd.Good i s {t with oracle := o'} e := ⟨good.safe,good.mx,good.confined⟩
  cases r with
  | error err =>
    exact X87Odd.Stage.fault op d g' (X87Odd.stops (bad err rfl)) fun z v =>
      (stage z v).trans (congrArg some (specM_bind_run_error _ _ (run _ (pre z v))))
  | ok y =>
    exact cont y o' (ok y rfl) g' fun z v =>
      (stage z v).trans (congrArg some (specM_bind_run _ _ (run _ (pre z v))))

theorem svGet {g : BusCpu → Fx.Action Unit} (stage : X87Odd.Stage op t e (get >>= g))
    (same : ∀ z, Prefix.Variant i s z → g (Fx.assign (e.apply z) t) = g (Fx.assign (e.apply s) t)) :
    X87Odd.Stage op t e (g (Fx.assign (e.apply s) t)) := by
  intro z v
  rw [stage z v]
  apply congrArg some
  refine (specM_bind_run _ _ (show (get : Fx.Action BusCpu).run (Fx.assign (e.apply z) t) =
    (.ok (Fx.assign (e.apply z) t),Fx.assign (e.apply z) t) from rfl)).trans ?_
  rw [same z v]

theorem rsThenB {β : Type} {p : Prop} [Decidable p] {A B : Fx.Action β} {h : β → Fx.Action Unit}
    (stage : X87Odd.Stage op t e ((if p then A else B) >>= h)) (hp : p) :
    X87Odd.Stage op t e (A >>= h) := by
  intro z v
  rw [stage z v]
  split
  · rfl
  · contradiction

theorem rsElseB {β : Type} {p : Prop} [Decidable p] {A B : Fx.Action β} {h : β → Fx.Action Unit}
    (stage : X87Odd.Stage op t e ((if p then A else B) >>= h)) (hp : ¬p) :
    X87Odd.Stage op t e (B >>= h) := by
  intro z v
  rw [stage z v]
  split
  · contradiction
  · rfl

theorem svLeafT {L : Address_Translation} {h : ForInStep PUnit → Fx.Action Unit}
    (d : DecoderState inst i s) (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (u : Uni (Fx.assign (e.apply s) t).external.ram i
      (Translate_Linear_To_Physical.interpreted L .Memory_Write))
    (stage : X87Odd.Stage op t e ((do
      let _ ← Translate_Linear_To_Physical.interpreted L .Memory_Write
      pure (ForInStep.yield PUnit.unit)) >>= h))
    (cont : ∀ t' e', X87Odd.Good i s t' e' → Canonical t'.Next_IP →
      X87Odd.Stage op t' e' (h (.yield PUnit.unit)) → PathReplay i s) : PathReplay i s :=
  svRunU d good (rsAssoc stage) u fun _ st => cont t e good can (X87Odd.Stage.step st _ (fun _ => rfl))

theorem svLeafW {N : Nat} {seg : Segment} {off : Addr} (v : BitVec N)
    {h : ForInStep PUnit → Fx.Action Unit} (d : DecoderState inst i s)
    (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) (w : UserAccess.Width N)
    (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e ((do
      Logical_Mem_Write (size := N) seg off v .Normal_Alignment false false .Memory_Type_Unknown false
      pure (ForInStep.yield PUnit.unit)) >>= h))
    (cont : ∀ t' e', X87Odd.Good i s t' e' → Canonical t'.Next_IP →
      X87Odd.Stage op t' e' (h (.yield PUnit.unit)) → PathReplay i s) : PathReplay i s := by
  obtain ⟨a,hs⟩ := segOK off
  exact X87Odd.Stage.write d (rsAssoc stage) good hs w fun _ g st =>
    cont _ _ g can (X87Odd.Stage.step st _ (fun _ => rfl))

theorem svLeafG {N : Nat} {seg : Segment} {off : Addr} (F : BusCpu → BitVec N)
    {h : ForInStep PUnit → Fx.Action Unit} (d : DecoderState inst i s)
    (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p) (w : UserAccess.Width N)
    (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e ((do
      Logical_Mem_Write (size := N) seg off (F (← get)) .Normal_Alignment false false
        .Memory_Type_Unknown false
      pure (ForInStep.yield PUnit.unit)) >>= h))
    (same : ∀ z, Prefix.Variant i s z → F (Fx.assign (e.apply z) t) = F (Fx.assign (e.apply s) t))
    (cont : ∀ t' e', X87Odd.Good i s t' e' → Canonical t'.Next_IP →
      X87Odd.Stage op t' e' (h (.yield PUnit.unit)) → PathReplay i s) : PathReplay i s := by
  have st := svGet (rsAssoc stage) (fun z v => by rw [same z v])
  exact svLeafW _ d segOK w good can st cont

set_option maxHeartbeats 20000000 in
theorem svTransfer (d : DecoderState inst i s) (wide : Bool) {seg : Segment} {ea : Addr}
    {asz : Int} (hasz : asz = 32 ∨ asz = 64) (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p)
    {first last : Address_Translation} (hf : Ends (first,last))
    (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e (Emulate_FXSAVE_Write_Transfer wide seg ea asz first last
      FxState.Save.reserved 0 3 FxState.Save.order)) : PathReplay i s := by
  have hc : (asz == 16 || asz == 32 || asz == 64) = true := by
    rcases hasz with h | h <;> rw [h] <;> rfl
  unfold Emulate_FXSAVE_Write_Transfer at stage
  have st := X87Odd.Stage.step stage () (fun X => by rw [assert_of_true hc]; try rfl)
  refine rsLoop _ ?_ ?_ t e good can st
  · intro y hy t e h good can st cont
    have hb := FxState.in_loop hy
    obtain ⟨k,rfl⟩ : ∃ k : Nat, y = (k : Int) := ⟨y.toNat,by omega⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        exact svLeafT d good can (svTranslate (svTables d good) hf.1 (n := 16) hf.2.2.1
          (by decide) (by decide) hf.2.1 _) st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        exact svLeafT d good can (svTranslate (svTables d good) hf.2.2.2.1 (n := 1) hf.2.2.2.2.2
          (by decide) (by decide) hf.2.2.2.2.1 _) st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => FxState.pack_run X) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        have st := rsThenB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        cases wide
        · have st := rsElseB st (by decide)
          exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont
        · have st := rsThenB st rfl
          exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        cases wide
        · have st := rsElseB st (by decide)
          exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont
        · have st := rsThenB st rfl
          exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        cases wide
        · have st := rsThenB st (by decide)
          have st := rsAssoc st
          have st := X87Odd.Stage.step st _ (fun X => rfl)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsThenB st (by decide)
          have st := rsAssoc st
          refine rsU d st good can (svFcs d.hardware.machine.env) fun f t1 g1 c1 st => ?_
          by_cases hf : f = true
          · have st := rsThenB st hf
            have st := rsAssoc st
            have st := X87Odd.Stage.step st _ (fun X => rfl)
            have st := rsElseB st (by decide)
            exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont
          · have st := rsElseB st hf
            have st := rsAssoc st
            have st := svGet st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl)
            have st := rsAssoc st
            have st := X87Odd.Stage.step st _ (fun X => rfl)
            have st := rsElseB st (by decide)
            exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont
        · have st := rsElseB st (by decide)
          exact cont _ _ good can (X87Odd.Stage.step st _ (fun X => rfl)))
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        cases wide
        · have st := rsThenB st (by decide)
          have st := rsAssoc st
          have st := X87Odd.Stage.step st _ (fun X => rfl)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsElseB st (by decide)
          have st := rsThenB st (by decide)
          have st := rsAssoc st
          refine rsU d st good can (svFcs d.hardware.machine.env) fun f t1 g1 c1 st => ?_
          by_cases hf : f = true
          · have st := rsThenB st hf
            have st := rsAssoc st
            have st := X87Odd.Stage.step st _ (fun X => rfl)
            have st := rsElseB st (by decide)
            exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont
          · have st := rsElseB st hf
            have st := rsAssoc st
            have st := svGet st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl)
            have st := rsAssoc st
            have st := X87Odd.Stage.step st _ (fun X => rfl)
            have st := rsElseB st (by decide)
            exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont
        · have st := rsElseB st (by decide)
          exact cont _ _ good can (X87Odd.Stage.step st _ (fun X => rfl)))
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can Fx.Uniform.top fun _ t1 g1 c1 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert8]; try rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => by rw [svAssert0]; try rfl)
        have st := rsAssoc st
        refine rsU d st g1 c1 (Fx.Uniform.getFP _) fun _ t2 g2 c2 st => ?_
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g2 c2 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsThenB st (by decide)
        exact svLeafG _ d segOK (by unfold UserAccess.Width; omega) good can st (fun z v => by obtain ⟨_,_,_,_,rfl⟩ := v; rfl) cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
    ·
      rcases hasz with rfl | rfl <;> (
        have st := rsAssoc st
        have st := X87Odd.Stage.step st () (fun X => rfl)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsThenB st (by decide)
        have st := rsAssoc st
        have st := X87Odd.Stage.step st _ (fun X => rfl)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsElseB st (by decide)
        have st := rsAssoc st
        refine rsU d st good can (Fx.Uniform.read (fun X => svXmm X _ (by decide)) (fun _ _ => rfl))
          fun _ t1 g1 c1 st => ?_
        exact svLeafW _ d segOK (by unfold UserAccess.Width; omega) g1 c1 st cont)
  · intro t e good can st
    exact X87Odd.Stage.finish d st good (Fx.Uniform.pure ()) can

theorem svOperation (d : DecoderState inst i s) (wide : Bool) {seg : Segment} {ea : Addr}
    {asz : Int} (hasz : asz = 32 ∨ asz = 64) (segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p)
    (good : X87Odd.Good i s t e) (can : Canonical t.Next_IP)
    (stage : X87Odd.Stage op t e (Instructions.Operations.FXSAVE wide seg ea asz)) :
    PathReplay i s := by
  have hc : (asz == 16 || asz == 32 || asz == 64) = true := by
    rcases hasz with h | h <;> rw [h] <;> rfl
  unfold Instructions.Operations.FXSAVE at stage
  have st := X87Odd.Stage.step stage () (fun X => by rw [assert_of_true hc]; try rfl)
  refine svRunS d good st (svPlan (svCanonical d.platform) (svTables d good)
    wide hasz segOK t.oracle) fun v o' hv g' st => ?_
  obtain ⟨first,last,rest⟩ := v
  have hr : rest = (FxState.Save.reserved,0,3,FxState.Save.order) := hv.2
  subst hr
  exact svTransfer d wide hasz segOK hv.1 g' can st

end stage

section form
variable {op : Opcode i s true c ip x n j keep}

theorem svFxsr (d : DecoderState inst i s) (l : Nat) :
    ∃ f : Bool, ∀ z, Prefix.Variant i s z →
      CPUID_FXSR.run (afterFetches z l) = (.ok f,afterFetches z l) := by
  obtain ⟨f,r⟩ := d.hardware.machine.env.features s CPUID_FXSR_Encoding
  refine ⟨f,fun z v => ?_⟩
  have r' := reportsCPUFeature_of_sameControls (v.same l) r
  unfold CPUID_FXSR
  first
  | exact readCPUIDFeature_run r'
  | exact (specM_bind_run _ _ (readCPUIDFeature_run r')).trans rfl

theorem svSelElse {p : Prop} [Decidable p] {A B : Fx.Action Unit} (h : ¬p)
    (cont : Selected op k B) : Selected op k (if p then A else B) := by
  split
  · contradiction
  · exact cont

theorem svCr0 (d : DecoderState inst i s) (l : Nat) (z : BusCpu) (v : Prefix.Variant i s z) :
    Prelude.CR0.SSEEnabled (afterFetches z l).CR0 := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  change Prelude.CR0.SSEEnabled s.CR0
  rw [d.hardware.machine.cr0]
  exact ⟨rfl,rfl⟩

theorem svSaveForm (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.FXSAVE_MEMmfpxenv (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.FXSAVE_MEMmfpxenv
  refine Selected.address d hm (fun _ seg next _ _ l canon which => ?_)
  have segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p := fun q => extra.segment d op.legacy which q
  refine Selected.relative d extra which (fun ea _ _ => ?_)
  obtain ⟨f,hf⟩ := svFxsr d l
  refine Selected.step f hf ?_
  apply Selected.branch d
  refine Selected.step _ (fun z v => cr0TS_run_of_cr0 (svCr0 d l z v)) ?_
  refine Selected.step _ (fun z v => cr0EM_run_of_cr0 (svCr0 d l z v)) ?_
  refine svSelElse (by decide) ?_
  intro decode
  exact svOperation (op := op) d false op.legacy.address segOK
    ((X87Odd.Good.start i s l).next next) canon
    (X87Odd.Stage.next (X87Odd.Stage.start (op := op) decode))

theorem svSave64Form (op : Opcode i s true c ip x n j keep) (d : DecoderState inst i s)
    (extra : OperandState s) (m : BitVec 2) (rm : BitVec 3) (hm : m ≠ 3) :
    Selected op k (Instructions.FXSAVE64_MEMmfpxenv (BitVec.add ip 2#64) c m rm) := by
  unfold Instructions.FXSAVE64_MEMmfpxenv
  refine Selected.address d hm (fun _ seg next _ _ l canon which => ?_)
  have segOK : ∀ q, ∃ p, UserAccess.SegmentOK seg q p := fun q => extra.segment d op.legacy which q
  refine Selected.relative d extra which (fun ea _ _ => ?_)
  obtain ⟨f,hf⟩ := svFxsr d l
  refine Selected.step f hf ?_
  apply Selected.branch d
  refine Selected.step _ (fun z v => cr0TS_run_of_cr0 (svCr0 d l z v)) ?_
  refine Selected.step _ (fun z v => cr0EM_run_of_cr0 (svCr0 d l z v)) ?_
  refine svSelElse (by decide) ?_
  intro decode
  exact svOperation (op := op) d true op.legacy.address segOK
    ((X87Odd.Good.start i s l).next next) canon
    (X87Odd.Stage.next (X87Odd.Stage.start (op := op) decode))

end form

end Kernel.Proofs.Direct.UserInstr.FxMove
