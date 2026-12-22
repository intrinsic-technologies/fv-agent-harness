import Kernel.Proofs.UserInstrFloatArithmeticOps
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.FloatTotal Kernel.Spec X86.Runtime
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option linter.unusedSimpArgs false

open X86.Instructions.Operations

variable {α β : Type}

theorem Uniform.known {m : Action α} {k : α → Action β} {v : α}
    (run : ∀ s : BusCpu, m.run s = (.ok v,s)) (rest : Uniform (k v)) : Uniform (m >>= k) := by
  intro s h
  obtain ⟨r,t,p,run'⟩ := rest s h
  exact ⟨r,t,p,fun z => (specM_bind_run _ _ (run _)).trans (run' z)⟩

theorem Uniform.liftKnown {a : Except (Runtime.Error Empty) α} {k : α → Action β} {v : α}
    (h : a = .ok v) (rest : Uniform (k v)) : Uniform (liftM a >>= k) :=
  Uniform.known (fun s => liftM_run_of_ok h s) rest

theorem Uniform.readSome (a : α) : Uniform (readInitialized (some a) : Action α) :=
  Uniform.value (fun _ => rfl)

theorem unpack32_run (x : Bits 32) (daz : Bool) (s : BusCpu) :
    (FP.Unpack (size := 32) x 8 daz : Action _).run s =
      (.ok (if (daz && FloatTotal.subnormal (raw 8 32 x)) then FloatTotal.cleared (raw 8 32 x) else raw 8 32 x), s) := by
  have hr : (FP.Unpack (size := 32) x 8 daz : Action _).run s =
      ((if (daz && FloatTotal.subnormal (raw 8 32 x)) then pure (FloatTotal.cleared (raw 8 32 x))
        else pure (raw 8 32 x)) : Action _).run s := rfl
  rw [hr]
  split <;> rfl

theorem Uniform.rounding32 (rm : Rounding_Mode) (ftz : Bool) :
    Uniform (FP.Rounding_Context 8 32 rm ftz : Action _) :=
  Uniform.read (v := fun s => context 8 32 rm ftz (s.MXCSR.extractLsb' 10 1 == 1)
    (s.MXCSR.extractLsb' 11 1 == 1)) (fun _ => rfl) (fun _ _ => rfl)

def ctxInfinity (sign : Bool) : UFloat 8 32 :=
  (ContextInfinity (E := 8) (N := 32) default sign).toOption.getD default

theorem contextInfinity_ok (ctx : RoundingContext 8 32) (sign : Bool) :
    ContextInfinity ctx sign = .ok (ctxInfinity sign) := by
  cases sign <;> rfl

def ctxZero (sign : Bool) : UFloat 8 32 :=
  (ContextZero (E := 8) (N := 32) default sign).toOption.getD default

theorem contextZero_ok (ctx : RoundingContext 8 32) (sign : Bool) :
    ContextZero ctx sign = .ok (ctxZero sign) := by
  cases sign <;> rfl

def rounded (u : UFloat 8 32) (ctx : RoundingContext 8 32) : UFloat 8 32 :=
  (UFloatRound u ctx).toOption.getD default

theorem round_ok (u : UFloat 8 32) (ctx : RoundingContext 8 32) (h : nan u = true) :
    UFloatRound u ctx = .ok (rounded u ctx) := by
  obtain ⟨v,hv,_⟩ := round_nan .single u ctx h
  unfold rounded
  rw [hv]
  rfl

theorem snan_nan (u : UFloat 8 32) (h : snan u = true) : nan u = true := by
  cases hn : nan u
  · have e : UFloatIsSNaN u = .ok false := by
      unfold UFloatIsSNaN
      simp (disch := decide) only [assert_of_true,nan_eq .single u,hn,ok_bind,pure_bind,
        Bool.false_and] <;> rfl
    unfold snan at h
    rw [e] at h
    exact absurd h (by decide)
  · rfl

theorem class_ok (u : UFloat 8 32) :
    ∃ c, UFloatClass u = .ok c ∧ (c = .UFLOAT_CLASS_SIGNALING_NAN → nan u = true) := by
  unfold UFloatClass
  simp (disch := decide) only [assert_of_true,snan_eq .single u,nan_eq .single u,
    infinite_eq .single u,zero_eq .single u,subnormal_eq .single u,ok_bind,pure_bind,pure_ite]
  by_cases hs : snan u = true
  · simp only [hs,↓reduceIte]
    exact ⟨_,rfl,fun _ => snan_nan u hs⟩
  · simp only [hs,Bool.false_eq_true,↓reduceIte]
    refine ⟨_,rfl,fun h => ?_⟩
    exfalso
    revert h
    repeat' split
    all_goals intro h; cases h

variable [inst : Bindings]

def RcpTotal (inst : Bindings) : Prop :=
  ∀ x : BitVec 32, ∃ v, ∀ s : BusCpu, (Emulate_RCPSS.Binding.call (σ := Uart.Bus) x).run s = .ok v

def RsqrtTotal (inst : Bindings) : Prop :=
  ∀ x : BitVec 32, ∃ v, ∀ s : BusCpu,
    (Emulate_RSQRTSS.Binding.call (σ := Uart.Bus) x).run s = .ok v

theorem rcpTotal {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : RcpTotal inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.1

theorem rsqrtTotal {i : Fin 16} {s : BusCpu} (d : DecoderState inst i s) : RsqrtTotal inst := by
  obtain ⟨e,a,env,rfl⟩ := d.platform
  exact env.2.2.1.2.1

theorem Uniform.rcpCall (hb : RcpTotal inst) (x : Bits 32) : Uniform (Emulate_RCPSS x : Action _) := by
  obtain ⟨v,hv⟩ := hb x
  have hv' : ∀ st : BusCpu, Emulate_RCPSS.Binding.call (σ := Uart.Bus) x st = .ok v := hv
  unfold Emulate_RCPSS
  refine Uniform.getBind _ (fun s z => ?_) (fun s _ => ?_)
  · try dsimp only
    rw [hv',hv']
  · refine ⟨_,_,.done v (.refl s),fun z => ?_⟩
    try dsimp only
    rw [hv']
    rfl

theorem Uniform.rsqrtCall (hb : RsqrtTotal inst) (x : Bits 32) :
    Uniform (Emulate_RSQRTSS x : Action _) := by
  obtain ⟨v,hv⟩ := hb x
  have hv' : ∀ st : BusCpu, Emulate_RSQRTSS.Binding.call (σ := Uart.Bus) x st = .ok v := hv
  unfold Emulate_RSQRTSS
  refine Uniform.getBind _ (fun s z => ?_) (fun s _ => ?_)
  · try dsimp only
    rw [hv',hv']
  · refine ⟨_,_,.done v (.refl s),fun z => ?_⟩
    try dsimp only
    rw [hv']
    rfl

omit inst in
theorem Uniform.qnanIndefinite : Uniform (FP.QNaN_Indefinite 8 32 : Action (Bits 32)) :=
  Uniform.read (v := fun _ => 0xffc00000#32) (fun _ => rfl) (fun _ _ => rfl)

local macro "fr_steps" hb:term:max : tactic => `(tactic| (
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.readSome _
  | with_reducible exact Uniform.lift (pack_eq .single _)
  | with_reducible exact Uniform.lift (contextInfinity_ok _ _)
  | with_reducible exact Uniform.lift (contextZero_ok _ _)
  | with_reducible exact Uniform.lift (round_ok _ _ (by assumption))
  | with_reducible exact Uniform.rcpCall $hb _
  | with_reducible exact Uniform.rsqrtCall $hb _
  | with_reducible exact Uniform.qnanIndefinite
  ))

theorem Uniform.rcpLane (hb : RcpTotal inst) (x : Bits 32) :
    Uniform (FP.Reciprocal (N := 32) x : Action _) := by
  unfold FP.Reciprocal
  simp (disch := first | decide | omega) only [assert_of_true,pure_bind,Int.reduceBEq,
    Bool.or_true,Bool.true_or,Bool.false_eq_true,↓reduceIte,requireSliceLow_bitVec_eq_pure]
  refine Uniform.bind (Uniform.rounding32 _ _) (fun ctx => ?_)
  refine Uniform.known (unpack32_run x true) ?_
  obtain ⟨c,hc,hsn⟩ := class_ok (if (true && FloatTotal.subnormal (raw 8 32 x)) then FloatTotal.cleared (raw 8 32 x)
    else raw 8 32 x)
  refine Uniform.liftKnown hc ?_
  cases c
  all_goals
    try specialize hsn rfl
    try dsimp only
    fr_steps hb

theorem Uniform.rsqrtLane (hb : RsqrtTotal inst) (x : Bits 32) :
    Uniform (FP.Reciprocal_Sqrt (N := 32) x : Action _) := by
  unfold FP.Reciprocal_Sqrt
  simp (disch := first | decide | omega) only [assert_of_true,pure_bind,Int.reduceBEq,
    Bool.or_true,Bool.true_or,Bool.false_eq_true,↓reduceIte,requireSliceLow_bitVec_eq_pure]
  refine Uniform.bind (Uniform.rounding32 _ _) (fun ctx => ?_)
  refine Uniform.known (unpack32_run x false) ?_
  obtain ⟨c,hc,hsn⟩ := class_ok (if (false && FloatTotal.subnormal (raw 8 32 x)) then FloatTotal.cleared (raw 8 32 x)
    else raw 8 32 x)
  refine Uniform.liftKnown hc ?_
  cases c
  all_goals
    try specialize hsn rfl
    try dsimp only
    fr_steps hb

end Kernel.Proofs.Direct.UserInstr.Fx
