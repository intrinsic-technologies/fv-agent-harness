import Kernel.Proofs.ScheduleRunParkFrame
import Kernel.Proofs.ScheduleRunWaitingPrefix
import Kernel.Proofs.ScheduleRunWakeFrame
import Kernel.Proofs.RunGuardAnswerDescent

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open SlotModel.Schedule (roundSlot stateWord retrySp RetryOutside retryWrite wakeRam wake_outside
  WakeOutside ParkedBytes HeldBytes Tried retryIndex)
open SlotModel.FaultDispatch (RetryAway)
open SlotModel.ProcessRun.Orphan (frame_live)
open ProcessRun (lm)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {x a y z c : PlatformState} {idle : Bool} {first n : Nat} {ret nr : Addr}

theorem countAlive.mono (old : ∀ v, Transport.live lm y v → Transport.live lm x v)
    (slots : List (Fin 16)) : countAlive y slots ≤ countAlive x slots := by
  induction slots with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have step (s : PlatformState) : countAlive s (v :: vs) =
        if Transport.live lm s v then countAlive s vs + 1 else countAlive s vs := rfl
    rw [step,step]
    by_cases now : Transport.live lm y v
    · rw [ite_eq_left now,ite_eq_left (old v now)]
      exact Nat.succ_le_succ ih
    rw [ite_eq_right now]
    split <;> omega

theorem aliveOfWords (old : ∀ v, stateWord y.cpu.external v = 1 ∨ stateWord y.cpu.external v = 2 →
    stateWord x.cpu.external v = 1 ∨ stateWord x.cpu.external v = 2) :
    alive y ≤ alive x := by
  apply countAlive.mono
  intro v live
  exact (frame_live (c := x) (.refl _) v).mpr (old v ((frame_live (c := y) (.refl _) v).mp live))

theorem ParkOutside.alive (fr : Frame ParkOutside x.cpu.external y.cpu.external) :
    alive y ≤ alive x := by
  apply aliveOfWords
  intro v live
  rw [ParkOutside.state fr] at live
  exact live

theorem parkAfterBody (prev : NoRunBefore first n x.cpu.external)
    (wait : stateWord x.cpu.external (roundSlot first n) = 2)
    (dispatch : Frame (RetryAway (retrySp idle)) x.cpu.external a.cpu.external)
    (effect : ∀ v, stateWord y.cpu.external v = stateWord a.cpu.external v ∨
      (nr = 24 ∧ stateWord a.cpu.external v = 3 ∧ stateWord y.cpu.external v = 0))
    (back : Frame (RetryOutside idle) y.cpu.external z.cpu.external) :
    alive z ≤ alive x ∧ NoRunBefore first n z.cpu.external ∧
      stateWord z.cpu.external (roundSlot first n) = 2 := by
  have entry := ParkOutside.state (dispatch.mono fun _ hp => ParkOutside.dispatch idle hp)
  have exit := ParkOutside.state (back.mono fun _ hp => ParkOutside.retry idle hp)
  have states (v : Fin 16) : stateWord z.cpu.external v = stateWord x.cpu.external v ∨
      (stateWord x.cpu.external v = 3 ∧ stateWord z.cpu.external v = 0) := by
    rw [exit,← entry]
    exact (effect v).imp_right And.right
  refine ⟨aliveOfWords ?_,?_,?_⟩
  · intro v live
    rcases states v with same | ⟨_,free⟩
    · rw [same] at live
      exact live
    rw [free] at live
    exact absurd live (by decide)
  · intro j lt
    rcases states (roundSlot first j) with same | ⟨_,free⟩
    · rw [same]
      exact prev j lt
    rw [free]
    decide
  rcases states (roundSlot first n) with same | ⟨zombie,_⟩
  · exact same.trans wait
  exact absurd (wait.symm.trans zombie) (by decide)

theorem parkAfterWake (lt : n < 16) (prev : NoRunBefore first n z.cpu.external)
    (wait : stateWord z.cpu.external (roundSlot first n) = 2)
    (fr : Frame Inputs
      (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
        wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
      c.cpu.external)
    (out : Tried idle first (retryIndex first n c.cpu.external) ret (view c)) :
    alive c ≤ alive z ∧ ((∃ d, n < d ∧ WaitingRetry idle first d ret (view c)) ∨
      WaitingEnd idle first ret (view c)) := by
  have other (v : Fin 16) (ne : v ≠ roundSlot first n) :
      stateWord c.cpu.external v = stateWord z.cpu.external v := by
    split at fr
    · exact (wake_outside fr).load (n := 32) ((ParkedBytes.state v).mono fun _ hp =>
        WakeOutside.held ne (HeldBytes.ofParked hp))
    exact stateWord.frame fr v
  refine ⟨aliveOfWords ?_,waitingRetryEnd out ?_⟩
  · intro v live
    by_cases same : v = roundSlot first n
    · exact .inr (same.symm ▸ wait)
    rw [other v same] at live
    exact live
  intro j earlier
  exact fun run => prev j earlier ((other _ (roundSlot.distinct earlier lt first)).symm.trans run)

end Kernel.Proofs.Direct.RunGuardCold
