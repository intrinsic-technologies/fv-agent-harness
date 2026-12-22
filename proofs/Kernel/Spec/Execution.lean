import Kernel.Spec.Platform

namespace Kernel.Spec.Execution

open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform

inductive AsyncSignal where
  /-- Vector 2. -/
  | nmi
  | interrupt (vector : Fin 256)
  deriving DecidableEq, Repr

/-- The signal raised before step `k`. -/
abbrev SignalSchedule := Nat → Option AsyncSignal

def noSignals : SignalSchedule := fun _ => none

def shiftSchedule (offset : Nat) (sig : SignalSchedule) : SignalSchedule :=
  fun k => sig (offset + k)

theorem shiftSchedule_noSignals (offset : Nat) : shiftSchedule offset noSignals = noSignals := by
  funext k; rfl

def raiseCpuSignal (s : Option AsyncSignal) (cpu : X86.State Ram) : X86.State Ram :=
  match s with
  | none => cpu
  | some .nmi =>
    { cpu with Current_Event := .NMI_Event }
  | some (.interrupt v) =>
    { cpu with
        Current_Event := .Interrupt_Event
        Interrupt_Vector := Int.ofNat v.val }

def raiseSignal (s : Option AsyncSignal) (b : PlatformState) : PlatformState :=
  match s with
  | none => b
  | some _ => { b with cpu := raiseCpuSignal s b.cpu }

structure RunInput where
  env     : PlatformEnv
  signals : SignalSchedule := noSignals

def transition (r : RunInput) (k : Nat) (b : PlatformState) : PlatformStepResult :=
  Platform.step r.env (raiseSignal (r.signals k) b)

def runCore (r : RunInput) (b₀ : PlatformState) : Nat → PlatformState × List StepObs
  | 0 => (b₀, [])
  | k + 1 =>
    let (bk, obsPrev) := runCore r b₀ k
    match transition r k bk with
    | .next b' obs => (b', obsPrev ++ [obs])
    | .halted b'   => (b', obsPrev)
    | .failed _ b' => (b', obsPrev)

def stateAt (r : RunInput) (b₀ : PlatformState) (k : Nat) : PlatformState :=
  (runCore r b₀ k).1

def stepInput (r : RunInput) (b₀ : PlatformState) (k : Nat) : PlatformState :=
  raiseSignal (r.signals k) (stateAt r b₀ k)

def obsAtRun (r : RunInput) (b₀ : PlatformState) (k : Nat) : StepObs :=
  match transition r k (stateAt r b₀ k) with
  | .next _ obs => obs
  | _           => {}

def obsPrefixRun (r : RunInput) (b₀ : PlatformState) (n : Nat) : List StepObs :=
  (runCore r b₀ n).2

def runWith (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (n : Nat) :
    PlatformState × List StepObs :=
  runCore ⟨env, sig⟩ b₀ n

def traceWith (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) :
    PlatformState :=
  stateAt ⟨env, sig⟩ b₀ k

def steppedWith (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) :
    PlatformState :=
  stepInput ⟨env, sig⟩ b₀ k

def obsWith (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) : StepObs :=
  obsAtRun ⟨env, sig⟩ b₀ k

def obsPrefixWith (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (n : Nat) :
    List StepObs :=
  obsPrefixRun ⟨env, sig⟩ b₀ n

def traceState (env : PlatformEnv) (b₀ : PlatformState) (k : Nat) : PlatformState :=
  traceWith env noSignals b₀ k

theorem runWith_succ (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) (k : Nat) :
    runWith env sig b₀ (k + 1) =
      let (bk, obsPrev) := runWith env sig b₀ k
      match Platform.step env (raiseSignal (sig k) bk) with
      | .next b' obs => (b', obsPrev ++ [obs])
      | .halted b'   => (b', obsPrev)
      | .failed _ b' => (b', obsPrev) := rfl

/-- No slot or opcode filter. -/
def UserGap (env : PlatformEnv) (b : PlatformState) : Prop :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  isUnmodeledUserStep b.cpu (cpuStep env b).1 = true

/-- Boundary `n` itself may face the first gap. Other machine failures do not truncate the domain
or discharge any safety obligation. -/
def CoveredPrefix (env : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (n : Nat) : Prop :=
  ∀ k < n, ¬ UserGap env (steppedWith env sig b₀ k)

def RetiresAt (env : PlatformEnv) (b : PlatformState) : Prop :=
  ∃ b' obs, Platform.step env b = .next b' obs

def BoundarySafety (env : PlatformEnv) (sig : SignalSchedule) (b₀ : PlatformState) : Prop :=
  ∀ k, CoveredPrefix env sig b₀ k →
    RetiresAt env (steppedWith env sig b₀ k) ∨ UserGap env (steppedWith env sig b₀ k)

def MatchedBoundary (env : PlatformEnv) (b : PlatformState) (env' : PlatformEnv)
    (b' : PlatformState) (sig : SignalSchedule) (k : Nat) : Prop :=
  CoveredPrefix env' sig b' k ∧
    (UserGap env (steppedWith env sig b k) ↔ UserGap env' (steppedWith env' sig b' k))

theorem covered_zero {env : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} :
    CoveredPrefix env sig b 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem CoveredPrefix.mono {env : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {n m : Nat} (h : CoveredPrefix env sig b n) (hle : m ≤ n) : CoveredPrefix env sig b m :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hle)

theorem covered_succ_iff {env : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat} :
    CoveredPrefix env sig b (k + 1) ↔
      CoveredPrefix env sig b k ∧ ¬ UserGap env (steppedWith env sig b k) := by
  refine ⟨fun h => ⟨h.mono (Nat.le_succ k), h k (Nat.lt_succ_self k)⟩, ?_⟩
  rintro ⟨h, he⟩ j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
  · exact h j hlt
  · exact he

theorem matched_coverage_iff {env env' : PlatformEnv} {sig : SignalSchedule} {b b' : PlatformState}
    (h : ∀ k, CoveredPrefix env sig b k → MatchedBoundary env b env' b' sig k) (k : Nat) :
    CoveredPrefix env sig b k ↔ CoveredPrefix env' sig b' k := by
  induction k with
  | zero => exact ⟨fun _ => covered_zero, fun _ => covered_zero⟩
  | succ k ih =>
    refine ⟨fun hc => (h _ hc).1, fun hc => ?_⟩
    obtain ⟨hp, hn⟩ := covered_succ_iff.mp hc
    exact covered_succ_iff.mpr ⟨ih.mpr hp, fun hg => hn ((h k (ih.mpr hp)).2.mp hg)⟩

theorem userGap_iff_raw (env : PlatformEnv) (b : PlatformState) :
    UserGap env b ↔
      (letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
       b.cpu.CPL = 3 ∧ BitVec.extractLsb' 0 2 b.cpu.CS.selector = 3#2 ∧
       ∃ msg t, Kernel.Spec.Uart.instruction b.cpu (env.uartStatus b.stepNum) =
         some (.failed (.externalFailure msg) t) ∧ msg.startsWith "unimplemented feature: " = true) := by
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  cases h : Kernel.Spec.Uart.instruction b.cpu (env.uartStatus b.stepNum) with
  | none => simp [UserGap, cpuStep, Kernel.Spec.Uart.runCpu, h, isUnmodeledUserStep]
  | some r =>
    cases r with
    | next t | ended _ t => simp [UserGap, cpuStep, Kernel.Spec.Uart.runCpu, h, isUnmodeledUserStep]
    | failed e t =>
      cases e <;> simp [UserGap, cpuStep, Kernel.Spec.Uart.runCpu, h, isUnmodeledUserStep, and_assoc]

theorem gap_at_user {env : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}
    (h : UserGap env (steppedWith env sig b k)) : (traceWith env sig b k).cpu.CPL = 3 := by
  have hc := ((userGap_iff_raw _ _).mp h).1
  change (raiseSignal (sig k) (traceWith env sig b k)).cpu.CPL = 3 at hc
  rcases e : sig k with _ | (_ | v) <;> rw [e] at hc <;> exact hc

theorem next_iff_raw (env : PlatformEnv) (b : PlatformState) :
    RetiresAt env b ↔
      (letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
       ∃ t, Kernel.Spec.Uart.instruction b.cpu (env.uartStatus b.stepNum) =
         some (.next t)) := by
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  cases h : Kernel.Spec.Uart.instruction b.cpu (env.uartStatus b.stepNum) with
  | none => simp [RetiresAt, Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h]
  | some r =>
    cases r with
    | next t => simp [RetiresAt, Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h, retire]
    | failed e t => simp [RetiresAt, Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h]
    | ended ok t => cases ok <;> simp [RetiresAt, Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h]

theorem next_of_coverage {env : PlatformEnv} {sig : SignalSchedule} {b₀ : PlatformState}
    (boundary : BoundarySafety env sig b₀)
    (k : Nat) (h : CoveredPrefix env sig b₀ (k + 1)) :
    RetiresAt env (steppedWith env sig b₀ k) :=
  (boundary k (fun j hj => h j (Nat.lt_succ_of_lt hj))).resolve_right
    (h k (Nat.lt_succ_self k))

theorem gap_fails {env : PlatformEnv} {b : PlatformState} (h : UserGap env b) :
    retiredMemory env b = none ∧ ∃ reason u, Platform.step env b = .failed reason u := by
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  obtain ⟨res, uart, hr⟩ : ∃ res uart, cpuStep env b = (res, uart) :=
    ⟨_, _, rfl⟩
  cases res with
  | none => simp [UserGap, hr, isUnmodeledUserStep] at h
  | some r =>
    cases r with
    | next t => simp [UserGap, hr, isUnmodeledUserStep] at h
    | ended ok t => simp [UserGap, hr, isUnmodeledUserStep] at h
    | failed e t => simp [retiredMemory, Platform.step, hr]

theorem UserGap.not_retires {env : PlatformEnv} {b : PlatformState} (h : UserGap env b) :
    ¬ RetiresAt env b := by
  obtain ⟨_, _, hf⟩ := (gap_fails h).2
  rintro ⟨_, _, hn⟩
  rw [hf] at hn
  contradiction

def VectorFpRegsEq (s₁ s₂ : X86.State Ram) : Prop :=
  s₁.ZMM = s₂.ZMM ∧
  s₁.K = s₂.K ∧
  s₁.MXCSR = s₂.MXCSR ∧
  s₁.FP87 = s₂.FP87 ∧
  s₁.FP87_Control = s₂.FP87_Control ∧
  s₁.FP87_Status = s₂.FP87_Status ∧
  s₁.FP87_Tag_Word = s₂.FP87_Tag_Word ∧
  s₁.FP87_FCS = s₂.FP87_FCS ∧
  s₁.FP87_FDS = s₂.FP87_FDS ∧
  s₁.FP87_FIP = s₂.FP87_FIP ∧
  s₁.FP87_FDP = s₂.FP87_FDP ∧
  s₁.FP87_FOP = s₂.FP87_FOP

end Kernel.Spec.Execution
