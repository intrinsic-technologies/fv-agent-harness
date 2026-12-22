import Kernel.Proofs.CheckedEna
import Kernel.Spec.Execution

namespace Kernel.Spec.Platform
open X86 X86.Machine

def NicState.checkedAfterInstruction (nic : NicState) (ram : Ram) (input : Ena.Input := {}) : NicReaction :=
  let s := Kernel.Proofs.Checked.Ena.applyBar0Writes nic.cfg nic.dev ram input
  { nic := ⟨nic.cfg, s.nic⟩, ram := s.ram, mmioWrites := s.mmioWrites, txFrames := s.txFrames }

def NicState.checkedDeliverAsyncRx (nic : NicState) (ram : Ram) (rxFrame : Option ByteArray)
    (rxCursor : Nat) (input : Ena.Input := {}) : NicState × Ram × Nat × List ByteArray :=
  let s := Kernel.Proofs.Checked.Ena.deliverAsyncRx nic.cfg nic.dev ram rxFrame input
  (⟨nic.cfg, s.nic⟩, s.ram, rxCursor + s.rxFrames.length, s.rxFrames)

end Kernel.Spec.Platform

namespace Kernel.Proofs.Checked.Platform
open X86 X86.Machine Kernel.Spec.Platform
open Kernel.Spec

def deviceJournal (env : PlatformEnv) (b : PlatformState) (m : Ram) : List Ena.DmaWrite :=
  Kernel.Proofs.Checked.Ena.deviceJournal b.nic.cfg b.nic.dev m (env.rxFrames b.stepNum) (env.nicInput b.stepNum)

def scheduledWrites (env : PlatformEnv) (b : PlatformState) : List Ena.DmaWrite :=
  deviceJournal env b b.cpu.external

def retire (env : PlatformEnv) (b : PlatformState) (cpu : X86.State Ram)
    (reads : List PortReadEvent) (writes : List PortWriteEvent) (uart : List Kernel.Spec.Uart.Write) :
    PlatformStepResult :=
  let input := env.nicInput b.stepNum
  let io : NicReaction := b.nic.checkedAfterInstruction cpu.external input
  let (nic, ram, cursor, rx) := io.nic.checkedDeliverAsyncRx io.ram (env.rxFrames b.stepNum) b.rxCursor input
  .next
    { cpu := { cpu with external := ram }, nic, stepNum := b.stepNum + 1,
      tsc := tscAfter env b 1, rxCursor := cursor }
    { portReads := reads, portWrites := writes, mmioWrites := io.mmioWrites,
      txFrames := io.txFrames, rxFrames := rx, uartWrites := uart,
      deviceJournal := deviceJournal env b cpu.external }

def step (env : PlatformEnv) (b : PlatformState) : PlatformStepResult :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  let prevTraceLen := b.cpu.traceEventsRev.length
  let (res, uart) := cpuStep env b
  match res with
  | some (.next cpu') =>
    let portReads := extractNewPortReads prevTraceLen cpu'.traceEventsRev
    let portWrites := extractNewPortWrites prevTraceLen cpu'.traceEventsRev
    retire env b cpu' portReads portWrites uart
  | some (.ended true cpu') =>
    .halted { b with cpu := cpu' }
  | some (.ended false cpu') =>
    .failed "executionEnded(false)" { b with cpu := cpu' }
  | some (.failed err cpu') =>
    .failed s!"x86 step failed: {reprStr err}" { b with cpu := cpu' }
  | none =>
    .failed "x86 step returned none (non-termination)" b

end Kernel.Proofs.Checked.Platform

namespace Kernel.Proofs.Checked.Execution
open X86 X86.Machine Kernel.Spec.Layout Kernel.Spec.Platform
export Kernel.Spec.Execution (AsyncSignal SignalSchedule noSignals shiftSchedule
  shiftSchedule_noSignals raiseCpuSignal raiseSignal RunInput VectorFpRegsEq)

def transition (r : RunInput) (k : Nat) (b : PlatformState) : PlatformStepResult :=
  Kernel.Proofs.Checked.Platform.step r.env (raiseSignal (r.signals k) b)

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
      match Kernel.Proofs.Checked.Platform.step env (raiseSignal (sig k) bk) with
      | .next b' obs => (b', obsPrev ++ [obs])
      | .halted b'   => (b', obsPrev)
      | .failed _ b' => (b', obsPrev) := rfl

def ObsEqWith (env : PlatformEnv) (sig : SignalSchedule) (b₁ b₂ : PlatformState) (n : Nat) : Prop :=
  ∀ k < n, obsWith env sig b₁ k = obsWith env sig b₂ k

def UserGap (env : PlatformEnv) (b : PlatformState) : Prop :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  isUnmodeledUserStep b.cpu (cpuStep env b).1 = true

def CoveredPrefix (env : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (n : Nat) : Prop :=
  ∀ k < n, ¬ UserGap env (steppedWith env sig b₀ k)

def RetiresAt (env : PlatformEnv) (b : PlatformState) : Prop :=
  ∃ b' obs, Kernel.Proofs.Checked.Platform.step env b = .next b' obs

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
  | none => simp [RetiresAt, Kernel.Proofs.Checked.Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h]
  | some r =>
    cases r with
    | next t => simp [RetiresAt, Kernel.Proofs.Checked.Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h, Kernel.Proofs.Checked.Platform.retire]
    | failed e t => simp [RetiresAt, Kernel.Proofs.Checked.Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h]
    | ended ok t => cases ok <;> simp [RetiresAt, Kernel.Proofs.Checked.Platform.step, cpuStep, Kernel.Spec.Uart.runCpu, h]

theorem next_of_coverage {env : PlatformEnv} {sig : SignalSchedule} {b₀ : PlatformState}
    (boundary : BoundarySafety env sig b₀)
    (k : Nat) (h : CoveredPrefix env sig b₀ (k + 1)) :
    RetiresAt env (steppedWith env sig b₀ k) :=
  (boundary k (fun j hj => h j (Nat.lt_succ_of_lt hj))).resolve_right
    (h k (Nat.lt_succ_self k))

theorem gap_fails {env : PlatformEnv} {b : PlatformState} (h : UserGap env b) :
    retiredMemory env b = none ∧ ∃ reason u, Kernel.Proofs.Checked.Platform.step env b = .failed reason u := by
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  obtain ⟨res, uart, hr⟩ : ∃ res uart, cpuStep env b = (res, uart) :=
    ⟨_, _, rfl⟩
  cases res with
  | none => simp [UserGap, hr, isUnmodeledUserStep] at h
  | some r =>
    cases r with
    | next t => simp [UserGap, hr, isUnmodeledUserStep] at h
    | ended ok t => simp [UserGap, hr, isUnmodeledUserStep] at h
    | failed e t => simp [retiredMemory, Kernel.Proofs.Checked.Platform.step, hr]

theorem UserGap.not_retires {env : PlatformEnv} {b : PlatformState} (h : UserGap env b) :
    ¬ RetiresAt env b := by
  obtain ⟨_, _, hf⟩ := (gap_fails h).2
  rintro ⟨_, _, hn⟩
  rw [hf] at hn
  contradiction

end Kernel.Proofs.Checked.Execution
