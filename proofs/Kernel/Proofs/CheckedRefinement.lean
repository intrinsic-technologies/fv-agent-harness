import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.DmaRunReplay
import Kernel.Proofs.CheckedExecution
import Kernel.Spec.Guarantees.Common
import Kernel.Spec.PinnedKernel

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel
open Kernel.Proofs.Direct.DmaRun

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Refinement

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}

structure Match (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) : Prop where
  covered : ∀ {k}, CoveredPrefix e sig b k ↔ Checked.Execution.CoveredPrefix e sig b k
  state : ∀ {k}, CoveredPrefix e sig b k → traceWith e sig b k = Checked.Execution.traceWith e sig b k
  obs : ∀ {k}, CoveredPrefix e sig b (k+1) → obsWith e sig b k = Checked.Execution.obsWith e sig b k
  obsPrefix : ∀ {k}, CoveredPrefix e sig b k → obsPrefixWith e sig b k = Checked.Execution.obsPrefixWith e sig b k

omit [Kernel.Proofs.NetworkConfig] in
theorem Match.stepped (h : Match e sig b) (cov : CoveredPrefix e sig b k) :
    steppedWith e sig b k = Checked.Execution.steppedWith e sig b k :=
  congrArg (raiseSignal (sig k)) (h.state cov)

def Replays : Prop :=
  ∀ {w e sig b k m other}, Booted Kernel.Proofs.selectedKernel w e b →
    Checked.Execution.CoveredPrefix e sig b (k+1) →
    let x := Checked.Execution.steppedWith e sig b k
    retiredMemory e x = some m → AgreeOn (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) other m →
    Replay x.nic.cfg x.nic.dev other (e.rxFrames x.stepNum) (e.nicInput x.stepNum)

end Refinement

omit [Kernel.Proofs.NetworkConfig] in
theorem Direct.DmaRun.Replay.step_eq {e : PlatformEnv} {x : PlatformState} {m : Ram}
    (h : Replay x.nic.cfg x.nic.dev m (e.rxFrames x.stepNum) (e.nicInput x.stepNum))
    (ret : retiredMemory e x = some m) :
    Platform.step e x = Checked.Platform.step e x := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  unfold Platform.step Checked.Platform.step
  unfold retiredMemory at ret
  cases eq : cpuStep e x with
  | mk res uart =>
    rw [eq] at ret
    cases res with
    | none => contradiction
    | some r =>
      cases r with
      | ended _ _ | failed _ _ => contradiction
      | next t =>
        have hm : t.external = m := Option.some.inj ret
        subst m
        simp only [Platform.retire, Checked.Platform.retire, NicState.afterInstruction,
          NicState.checkedAfterInstruction, NicState.deliverAsyncRx, NicState.checkedDeliverAsyncRx,
          Platform.deviceJournal, Checked.Platform.deviceJournal,
          h.io.mmio, h.io.tx, h.rx.ram, h.rx.nic, h.rx.rx, h.journal]

namespace Refinement

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}
  {w : InitialWorld}

omit [Kernel.Proofs.NetworkConfig] in
theorem Match.of_steps
    (steps : ∀ k, Checked.Execution.CoveredPrefix e sig b (k+1) →
      Platform.step e (Checked.Execution.steppedWith e sig b k) =
        Checked.Platform.step e (Checked.Execution.steppedWith e sig b k)) :
    Match e sig b := by
  have runs : ∀ n, Checked.Execution.CoveredPrefix e sig b n →
      runWith e sig b n = Checked.Execution.runWith e sig b n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have eq := steps n hn
      change Platform.step e (raiseSignal (sig n) (Checked.Execution.runWith e sig b n).1) =
        Checked.Platform.step e (raiseSignal (sig n) (Checked.Execution.runWith e sig b n).1) at eq
      rw [runWith_succ, Checked.Execution.runWith_succ, ih (hn.mono (Nat.le_succ n))]
      generalize Checked.Execution.runWith e sig b n = r at eq ⊢
      rcases r with ⟨a,os⟩
      dsimp only at eq ⊢
      rw [eq]
      cases Checked.Platform.step e (raiseSignal (sig n) a) <;> rfl
  have states : ∀ n, Checked.Execution.CoveredPrefix e sig b n →
      traceWith e sig b n = Checked.Execution.traceWith e sig b n :=
    fun n h => congrArg Prod.fst (runs n h)
  have cover : ∀ n, CoveredPrefix e sig b n ↔ Checked.Execution.CoveredPrefix e sig b n := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => Checked.Execution.covered_zero, fun _ => covered_zero⟩
    | succ n ih =>
      rw [covered_succ_iff, Checked.Execution.covered_succ_iff, ih]
      apply and_congr_right
      intro hn
      change (¬ UserGap e (raiseSignal (sig n) (traceWith e sig b n))) ↔
        ¬ UserGap e (raiseSignal (sig n) (Checked.Execution.traceWith e sig b n))
      rw [states n hn]
  refine ⟨cover _, fun h => states _ ((cover _).mp h), ?_,
    fun h => congrArg Prod.snd (runs _ ((cover _).mp h))⟩
  intro n h
  have hc := (cover _).mp h
  have stepEq : Platform.step e (steppedWith e sig b n) =
      Checked.Platform.step e (Checked.Execution.steppedWith e sig b n) :=
    (congrArg (fun a => Platform.step e (raiseSignal (sig n) a))
      (states n (hc.mono (Nat.le_succ n)))).trans (steps n hc)
  exact congrArg (fun r : PlatformStepResult => match r with
    | .next _ o => o
    | _ => {}) stepEq

theorem Replays.step_eq (p : Replays) (hb : Booted Kernel.Proofs.selectedKernel w e b)
    (cov : Checked.Execution.CoveredPrefix e sig b (k+1)) :
    Platform.step e (Checked.Execution.steppedWith e sig b k) =
      Checked.Platform.step e (Checked.Execution.steppedWith e sig b k) := by
  let x := Checked.Execution.steppedWith e sig b k
  cases hr : retiredMemory e x with
  | some m => exact (p hb cov hr (fun _ _ => rfl)).step_eq hr
  | none =>
    letI : Bindings := mkStepBindings e.staticBindings x.tsc
    change Platform.step e x = Checked.Platform.step e x
    unfold Platform.step Checked.Platform.step
    unfold retiredMemory at hr
    cases eq : cpuStep e x with
    | mk r uart =>
      rw [eq] at hr
      cases r with
      | none => rfl
      | some t =>
        cases t with
        | ended success _ => cases success <;> rfl
        | next _ => contradiction
        | failed _ _ => rfl

theorem Replays.matchRun (p : Replays) (hb : Booted Kernel.Proofs.selectedKernel w e b) :
    Match e sig b :=
  Match.of_steps fun _ cov => p.step_eq hb cov

end Refinement
end Kernel.Proofs
