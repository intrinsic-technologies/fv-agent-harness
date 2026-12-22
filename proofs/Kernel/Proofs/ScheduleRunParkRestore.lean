import Kernel.Proofs.ScheduleRunParkIdle
import Kernel.Proofs.UserFaultCheckedSwitchRichMx

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedRest)
open SlotModel.Schedule (roundSlot retrySp RetryFrame scanTop stateWord)
open SlotModel.SysTransition (procWord RetryReturned)
open SlotModel.FaultDispatch (protectedRetryDispatchMxPlan retryRestoreRichMxPlan RetryRich
  RetryRestoredAt)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 370000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {k j m l first n : Nat} {idle flag : Bool}

theorem ParkHandler.restore (p : ParkHandler w e sig b u ret idle first n flag k x j a)
    (prev : ParkPrefix first n x.cpu.external)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y) :
    Resume.PlanCost e sig (RetryRich w e sig u) (if flag then 15 else 2) l y (fun t z =>
      Span e sig (RetryRich w e sig u) l y t z ∧ l + (if flag then 15 else 2) ≤ t ∧
      RetryRestoredAt w e idle first n ret flag u y z ∧
      ParkFacts w e sig b u ret false t z ∧ alive z ≤ alive x ∧
      NoRunBefore first n z.cpu.external ∧ stateWord z.cpu.external (roundSlot first n) = 2) := by
  have rr := out.returned
  have returned : RetryReturned (retrySp idle) (view x) (view y) :=
    p.atHandler.returned rr.pc rr.rsp rr.saves rr.stack
  have cursor : RetryFrame idle first n ret (view y) := by
    apply p.entry.cursor.after returned.stack
    intro r hr mem
    exact returned.keep r hr (by simp at mem ⊢; omega)
  have sp : y.cpu.GPR[4] = scanTop idle :=
    returned.rsp.trans (SlotModel.Schedule.retrySp.top idle).symm
  have r15 : y.cpu.GPR[15] = x.cpu.GPR[15] := returned.keep 15 (by decide) (by decide)
  have bit : y.cpu.GPR[15].setWidth 8 = setccSpec flag := by rw [r15]; exact p.entry.bit
  have h := out.facts
  have plan := retryRestoreRichMxPlan (k := l) (sig := sig) h.boot.2.1 rr.ready rr.back
    rr.segments cursor returned.pc sp bit (fun _ => h.root)
  apply plan.history.weaken
  rintro t z ⟨path,len,restored,mx⟩
  refine ⟨path,len,restored,?_,parkAfterBody prev p.entry.blocked p.outside out.state restored.frame⟩
  have log := path.map (Q := RootRich w e sig u) fun _ _ _ _ _ hit => parkRetryRoot hit
  refine h.rootSpan log restored.ready restored.back restored.segments restored.data restored.caches
    (restored.system h.system) ?_ (restored.frame.mono fun _ hp => ParkOutside.retry idle hp)
    (by rw [mx]; exact id)
  rw [restored.cr3,h.cr3]
  cases flag <;> rfl

end Kernel.Proofs.Direct.RunGuardCold
